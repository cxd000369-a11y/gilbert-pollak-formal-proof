import Lean

/-!
# Structural readback of the actual Nanoda input

An audit executable separate from the formal project. Read the pinned NDJSON
format with Lean's JSON parser, resolve the indexed DAG, and compare the result
with the GPEven environment. The comparison uses alpha equivalence, as does
the exporter's expression interning. Elaboration metadata is erased. No
definitional reduction, theorem application or proof irrelevance is used.
-/

open Lean
namespace Readback

abbrev Check := Except String

def insist (ok : Bool) (msg : String) : Check Unit := do
  unless ok do throw msg

def item {α} (a : Array α) (i : Nat) : Check α :=
  match a[i]? with
  | some x => .ok x
  | none => .error s!"invalid index {i} in table of size {a.size}"

def idx (j : Json) (k : String) : Check Nat := j.getObjValAs? Nat k

def atKey {α} (a : Array α) (j : Json) (k : String) : Check α := do
  item a (← idx j k)

def many {α} (a : Array α) (j : Json) (k : String) : Check (List α) := do
  (← j.getObjValAs? (List Nat) k).mapM (item a)

def readName (a : Array Name) (j : Json) : Check Name := do
  insist ((← idx j "in") == a.size) "name id"
  if let .ok v := j.getObjVal? "str" then
    return .str (← atKey a v "pre") (← v.getObjValAs? String "str")
  let v ← j.getObjVal? "num"
  return .num (← atKey a v "pre") (← idx v "i")

def readLevel (ns : Array Name) (ls : Array Level) (j : Json) : Check Level := do
  insist ((← idx j "il") == ls.size) "level id"
  if let .ok v := j.getObjVal? "param" then return .param (← item ns (← v.getNat?))
  if let .ok v := j.getObjVal? "succ" then return .succ (← item ls (← v.getNat?))
  let isMax := !(j.getObjValD "max").isNull
  let [a,b] ← j.getObjValAs? (List Nat) (if isMax then "max" else "imax") | throw "level arity"
  return (if isMax then Level.max else Level.imax) (← item ls a) (← item ls b)

def binder (v : Json) : Check BinderInfo := do
  match ← v.getObjValAs? String "binderInfo" with
  | "default" => return .default
  | "implicit" => return .implicit
  | "strictImplicit" => return .strictImplicit
  | "instImplicit" => return .instImplicit
  | _ => throw "unknown binder"

def readExpr (ns : Array Name) (ls : Array Level) (es : Array Expr) (j : Json) : Check Expr := do
  insist ((← idx j "ie") == es.size) "expression id"
  if let .ok v := j.getObjVal? "app" then
    return .app (← atKey es v "fn") (← atKey es v "arg")
  if let .ok v := j.getObjVal? "const" then
    return .const (← atKey ns v "name") (← many ls v "us")
  if let .ok v := j.getObjVal? "bvar" then return .bvar (← v.getNat?)
  if let .ok v := j.getObjVal? "forallE" then
    return .forallE (← atKey ns v "name") (← atKey es v "type") (← atKey es v "body") (← binder v)
  if let .ok v := j.getObjVal? "lam" then
    return .lam (← atKey ns v "name") (← atKey es v "type") (← atKey es v "body") (← binder v)
  if let .ok v := j.getObjVal? "letE" then
    return .letE (← atKey ns v "name") (← atKey es v "type") (← atKey es v "value")
      (← atKey es v "body") (← v.getObjValAs? Bool "nondep")
  if let .ok v := j.getObjVal? "sort" then return .sort (← item ls (← v.getNat?))
  if let .ok v := j.getObjVal? "proj" then
    return .proj (← atKey ns v "typeName") (← idx v "idx") (← atKey es v "struct")
  if let .ok v := j.getObjVal? "natVal" then
    let some i := (← v.getStr?).toNat? | throw "bad Nat literal"
    return .lit (.natVal i)
  if let .ok v := j.getObjVal? "strVal" then return .lit (.strVal (← v.getStr?))
  throw "unknown expression form"

/-- Remove metadata recursively, keeping a per-expression sharing table. -/
partial def strip (e : Expr) : StateM (Std.HashMap Expr Expr) Expr := do
  if let some r := (← get)[e]? then return r
  let r ← match e with
    | .mdata _ b => strip b
    | .app f a => pure (Expr.app (← strip f) (← strip a))
    | .lam n t b i => pure (Expr.lam n (← strip t) (← strip b) i)
    | .forallE n t b i => pure (Expr.forallE n (← strip t) (← strip b) i)
    | .letE n t v b c => pure (Expr.letE n (← strip t) (← strip v) (← strip b) c)
    | .proj n i b => pure (Expr.proj n i (← strip b))
    | _ => pure e
  modify (·.insert e r)
  return r

def same (src target : Expr) : Bool :=
  Expr.eqv src target || Expr.eqv ((strip src).run' {}) target

structure Counts where
  names : Std.HashSet Name := {}
  values : Nat := 0
  rules : Nat := 0

def checkRecord (env : Environment) (ns : Array Name) (es : Array Expr)
    (total : Counts) (tag : String) (v : Json) : Check Counts := do
  let n ← atKey ns v "name"
  let some ci := env.find? n | throw s!"not in Lean: {n}"
  insist (!ci.isUnsafe && !ci.isPartial && !total.names.contains n) s!"unsafe, partial or duplicate {n}"
  insist ((← many ns v "levelParams") == ci.levelParams) s!"universe parameters {n}"
  insist (same ci.type (← atKey es v "type")) s!"type mismatch {n}"
  let mut count := {total with names := total.names.insert n}
  if let some body := ci.value? true then
    insist (same body (← atKey es v "value")) s!"body mismatch {n}"
    count := {count with values := count.values + 1}
  else
    insist ((v.getObjValD "value").isNull) s!"spurious value {n}"
  let checkNat := fun k i => do insist ((← idx v k) == i) s!"{n} {k}"
  let checkBool := fun k b => do insist ((← v.getObjValAs? Bool k) == b) s!"{n} {k}"
  let checkNames := fun k names => do insist ((← many ns v k) == names) s!"{n} {k}"
  match tag, ci with
  | "axiom", .axiomInfo _ => checkBool "isUnsafe" false
  | "def", .defnInfo d =>
    checkNames "all" d.all
    insist ((← v.getObjValAs? String "safety") == "safe") s!"safety {n}"
    let hints := match d.hints with
      | .regular i => Json.mkObj [("regular", toJson i.toNat)]
      | .abbrev => Json.str "abbrev"
      | .opaque => Json.str "opaque"
    insist (hints == (← v.getObjVal? "hints")) s!"hints {n}"
  | "opaque", .opaqueInfo o =>
    checkNames "all" o.all
    checkBool "isUnsafe" false
  | "thm", .thmInfo t => checkNames "all" t.all
  | "quot", .quotInfo q =>
    let kind := match q.kind with
      | .type => "type"
      | .ctor => "ctor"
      | .lift => "lift"
      | .ind => "ind"
    insist ((← v.getObjValAs? String "kind") == kind) s!"quotient {n}"
  | "types", .inductInfo i =>
    checkNames "all" i.all
    checkNames "ctors" i.ctors
    checkNat "numParams" i.numParams
    checkNat "numIndices" i.numIndices
    checkNat "numNested" i.numNested
    checkBool "isRec" i.isRec
    checkBool "isReflexive" i.isReflexive
    checkBool "isUnsafe" false
  | "ctors", .ctorInfo c =>
    insist ((← atKey ns v "induct") == c.induct) s!"inductive parent {n}"
    checkNat "cidx" c.cidx
    checkNat "numParams" c.numParams
    checkNat "numFields" c.numFields
    checkBool "isUnsafe" false
  | "recs", .recInfo r =>
    checkNames "all" r.all
    checkNat "numParams" r.numParams
    checkNat "numIndices" r.numIndices
    checkNat "numMotives" r.numMotives
    checkNat "numMinors" r.numMinors
    checkBool "k" r.k
    checkBool "isUnsafe" false
    let rules ← v.getObjValAs? (List Json) "rules"
    insist (rules.length == r.rules.length) s!"rule count {n}"
    for w in rules, a in r.rules do
      insist ((← atKey ns w "ctor") == a.ctor && (← idx w "nfields") == a.nfields &&
        same a.rhs (← atKey es w "rhs")) s!"recursor rule {n}"
    count := {count with rules := count.rules + r.rules.length}
  | _, _ => throw s!"kind mismatch {tag} {n}"
  return count

def readDecl (env : Environment) (ns : Array Name) (es : Array Expr)
    (total : Counts) (j : Json) : Check Counts := do
  if let .ok v := j.getObjVal? "inductive" then
    let mut count := total
    for tag in ["types", "ctors", "recs"] do
      for record in (← v.getObjValAs? (List Json) tag) do
        count ← checkRecord env ns es count tag record
    return count
  for tag in ["thm", "def", "opaque", "axiom", "quot"] do
    if let .ok v := j.getObjVal? tag then return ← checkRecord env ns es total tag v
  throw "unknown declaration"

def checkFile (env : Environment) (h : IO.FS.Handle) : IO Unit := do
  let header ← IO.ofExcept (Json.parse (← h.getLine))
  let meta ← IO.ofExcept (header.getObjVal? "meta")
  let lean ← IO.ofExcept (meta.getObjVal? "lean")
  unless (← IO.ofExcept (lean.getObjValAs? String "githash")) == Lean.githash do
    throw (IO.userError "wrong Lean revision")
  let mut ns : Array Name := #[.anonymous]
  let mut ls : Array Level := #[.zero]
  let mut es : Array Expr := #[]
  let mut count : Counts := {}
  let mut rows := 1
  repeat
    let line ← h.getLine
    if line.isEmpty then break
    let j ← IO.ofExcept (Json.parse line)
    rows := rows + 1
    if !(j.getObjValD "ie").isNull then
      let e ← IO.ofExcept (readExpr ns ls es j)
      es := es.push e
    else if !(j.getObjValD "in").isNull then
      let n ← IO.ofExcept (readName ns j)
      ns := ns.push n
    else if !(j.getObjValD "il").isNull then
      let l ← IO.ofExcept (readLevel ns ls j)
      ls := ls.push l
    else
      count ← IO.ofExcept (readDecl env ns es count j)
  let roots := ((include_str "roots.txt").splitOn "\n").filter (!·.isEmpty)
  for root in roots do
    unless count.names.contains root.toName do throw (IO.userError s!"missing root {root}")
  IO.println s!"Read {rows} records, {es.size} expressions"
  IO.println s!"Matched {count.names.size} declarations, {count.values} bodies, {count.rules} recursor rules"
  IO.println s!"OK all {roots.length} targets included, alpha-equivalent types and values"

end Readback

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected the export file")
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `GPEven}] {} 0
  IO.FS.withFile path .read (Readback.checkFile env)
