import Lean


/-!
Derived from the v1 audit/Replay.lean. Run separately after building. This script is not imported by the proof.
It checks the constants using the Lean 4.19.0 kernel's declaration API.
-/
open Lean

def localModule (m : Name) : Bool :=
  (`GPEven).isPrefixOf m || (`GP).isPrefixOf m || (`GP135).isPrefixOf m

def targetNames : Array Name :=
  (((include_str "roots.txt").splitOn "\n").filter (fun x => !x.isEmpty)).toArray.map String.toName

def require (p : Bool) (msg : String) : IO Unit := do
  unless p do throw (IO.userError msg)

def checkConstant (c : ConstantInfo) : IO Unit := do
  require (!c.isUnsafe && !c.isPartial) s!"unsafe/partial declaration: {c.name}"
  if let .axiomInfo a := c then
    require (#[`propext, `Classical.choice, `Quot.sound].contains a.name)
      s!"unexpected axiom: {a.name}"
    IO.println s!"allowed axiom {a.name}"

/- Avoid the elaborator's per-file index for private names. All declarations
are passed to Kernel.Environment.addDeclCore. The dependency order follows
Lean.Replay, with cross-module checks for constructors and recursors. -/
structure Run where
  env : Kernel.Environment
  visited : NameSet := {}
  submitted : Nat := 0

abbrev CheckM := StateRefT Run IO
abbrev Table := Std.HashMap Name ConstantInfo

def submit (entry : Declaration) : CheckM Unit := do
  match (← get).env.addDeclCore 0 entry none with
  | .error ex => throw (IO.userError (← ex.toMessageData {} |>.toString))
  | .ok env => modify fun r => {r with env, submitted := r.submitted + 1}

partial def verifyName (src : Table) (n : Name) : CheckM Unit := do
  if (← get).visited.contains n then return
  let some c := src[n]? | return
  modify fun r => {r with visited := r.visited.insert n}
  match c with
  | .inductInfo i =>
    for u in i.all do modify fun r => {r with visited := r.visited.insert u}
    let mut block := []
    for u in i.all do
      let some (.inductInfo v) := src[u]? | throw (IO.userError s!"missing mutual type {u}")
      for d in v.type.getUsedConstants do verifyName src d
      let mut cs := []
      for k in v.ctors do
        let some (.ctorInfo con) := src[k]? | throw (IO.userError s!"missing constructor {k}")
        for d in con.type.getUsedConstants do verifyName src d
        cs := ({name := k, type := con.type} : Constructor) :: cs
      block := ({name := u, type := v.type, ctors := cs.reverse} : InductiveType) :: block
    submit (.inductDecl i.levelParams i.numParams block.reverse false)
  | .ctorInfo v => verifyName src v.induct
  | .recInfo v => for u in v.all do verifyName src u
  | .quotInfo _ =>
    unless (← get).env.quotInit do
      verifyName src `Eq
      submit .quotDecl
  | _ =>
    for d in c.getUsedConstantsAsSet do verifyName src d
    match c with
    | .defnInfo v => submit (.defnDecl v)
    | .axiomInfo v => submit (.axiomDecl v)
    | .thmInfo v => submit (.thmDecl v)
    | .opaqueInfo v => submit (.opaqueDecl v)
    | _ => throw (IO.userError "unexpected declaration form")

def recheck (src : Table) (base : Environment) : IO Environment := do
  let act : CheckM Unit := do
    for (n, _) in src do verifyName src n
  let (_, run) ← act.run {env := base.toKernelEnv}
  IO.println s!"checked kernel submissions {run.submitted}"
  for (n, c) in src do
    let some d := run.env.find? n | throw (IO.userError s!"missing checked constant {n}")
    require (c.type == d.type && c.value? true == d.value? true)
      s!"type or value mismatch: {n}"
    match c, d with
    | .ctorInfo c, .ctorInfo d => require (c == d) s!"constructor mismatch: {n}"
    | .recInfo c, .recInfo d => require (c == d) s!"recursor mismatch: {n}"
    | .ctorInfo _, _ | .recInfo _, _ => throw (IO.userError s!"bad kind: {n}")
    | _, _ => pure ()
  return Environment.ofKernelEnv run.env

def replayCheck (env : Environment) (constants : Std.HashMap Name ConstantInfo)
    (out : System.FilePath) : IO Unit := do
  IO.println s!"replaying {constants.size} declarations, base imports = {env.header.moduleNames.size}, trustLevel = {env.header.trustLevel}"
  require (env.header.trustLevel == 0) "trust level must be zero"
  for n in targetNames do require ((env.toKernelEnv.find? n).isNone) s!"already in base environment: {n}"
  for (_, c) in constants do checkConstant c
  let checked ← recheck constants env
  for (n, _) in constants do
    require ((checked.toKernelEnv.find? n).isSome) s!"kernel failed to reconstruct {n}"
  for n in targetNames do
    let some (.thmInfo t) := checked.toKernelEnv.find? n | throw (IO.userError s!"not a theorem: {n}")
    let some (.thmInfo t') := constants[n]? | throw (IO.userError s!"missing {n}")
    require (t.type == t'.type && t.value == t'.value) s!"proof or type changed: {n}"
    let (_, ax) := ((CollectAxioms.collect n).run checked).run {}
    IO.println s!"{n}: {ax.visited.toList.length} dependencies (inclusive), axioms {ax.axioms}"
    for a in ax.axioms do
      require (#[`propext,`Classical.choice,`Quot.sound].contains a) s!"forbidden axiom: {a}"
  let lines := (constants.toList.map (fun nc => nc.1.toString)).mergeSort
  IO.FS.writeFile out (String.intercalate "\n" lines ++ "\n")
  IO.println "kernel replay complete"

/-- Load only the upstream libraries as the base and replay every project
declaration, including declarations outside the main theorem. -/
def projectCheck (env : Environment) (out : System.FilePath) : IO Unit := do
  let mut imps : NameSet := {}
  let mut constants := {}
  let mut count := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    if localModule m then
      count := count + 1
      for imp in data.imports do
        unless localModule imp.module do imps := imps.insert imp.module
      for ci in data.constants do
        if ci.isUnsafe || ci.isPartial then
          IO.println s!"nonlogical compiler entry excluded: {ci.name}"
          continue
        constants := Std.HashMap.insert constants ci.name ci
  IO.println s!"selected {count} local modules"
  let base ← importModules (imps.toList.toArray.map fun m => { module := m }) {} 0
  for m in base.header.moduleNames do require (!localModule m) s!"local module in base: {m}"
  replayCheck base constants out

def writeRow (env : Environment) (constants : Table) (tbl : IO.FS.Handle) (n : Name)
    (ci : ConstantInfo) : IO Unit := do
  let some idx := env.getModuleIdxFor? n | throw (IO.userError s!"no module for {n}")
  let mod := env.header.moduleNames[idx.toNat]!
  let mut edges := ci.getUsedConstantsAsSet
  if let .inductInfo i := ci then
    for d in i.all do edges := edges.insert d
  for d in edges do require (constants.contains d) s!"missing dependency {n} -> {d}"
  let deps := (edges.toList.map Name.toString).mergeSort
  let row := [n.toString, mod.toString] ++ deps
  for key in row do
    require (!key.contains '\t' && !key.contains '\n' && !key.contains '\r') "invalid TSV key"
  tbl.putStrLn (String.intercalate "\t" row)

/-- Replay just the kernel dependency closure into an initially empty
environment, including any mutual inductive declarations. -/
def closureCheck (env : Environment) (out : System.FilePath) (everything : Bool) : IO Unit := do
  let mut names : NameSet := {}
  for n in targetNames do
    let (_, ax) := ((CollectAxioms.collect n).run env).run {}
    names := names ++ ax.visited
  if everything then
    let mut locals := 0
    let mut excluded := 0
    for m in env.header.moduleNames, data in env.header.moduleData do
      if localModule m then
        locals := locals + 1
        for ci in data.constants do
          if ci.isUnsafe || ci.isPartial then
            IO.println s!"nonlogical compiler entry excluded: {ci.name}"
            excluded := excluded + 1
          else names := names.insert ci.name
    IO.println s!"selected {locals} local modules, {excluded} nonlogical exclusions"
  let mut constants : Std.HashMap Name ConstantInfo := {}
  let mut todo := names.toList
  repeat
    let n :: ns := todo | break
    todo := ns
    if constants.contains n then continue
    let some ci := env.checked.get.find? n | throw (IO.userError s!"unknown {n}")
    constants := constants.insert n ci
    for d in ci.getUsedConstantsAsSet do
      unless names.contains d do
        names := names.insert d
        todo := d :: todo
    if let .inductInfo i := ci then
      for d in i.all do
        unless names.contains d do
          names := names.insert d
          todo := d :: todo
  if !everything then
    let tbl ← IO.FS.Handle.mk (out.withExtension "tsv") .write
    let sorted := (constants.toList.toArray.map fun pair => (pair.1.toString, pair)).qsort (fun a b => a.1 < b.1)
    for item in sorted do
      writeRow env constants tbl item.2.1 item.2.2
    tbl.flush
  let base ← mkEmptyEnvironment 0
  require base.header.moduleNames.isEmpty "base environment contains imports"
  require base.constants.toList.isEmpty "base environment contains declarations"
  replayCheck base constants out

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  require (targetNames.size > 0) "no roots"
  require (targetNames.toList.eraseDups.length == targetNames.size) "duplicate roots"
  let imports : Array Import := if args.head? == some "everything" then
    #[{module := `GPEven}, {module := `GP}, {module := `GP135}]
  else #[{module := `GPEven}]
  let env ← importModules imports {} 0
  IO.println s!"inspecting {env.header.moduleNames.size} imported modules"
  match args with
  | ["project", file] => projectCheck env file
  | ["closure", file] => closureCheck env file false
  | ["everything", file] => closureCheck env file true
  | _ => throw (IO.userError "usage: --run audit199/Replay.lean (project|closure|everything) output-file")
