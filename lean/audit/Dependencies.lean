import Lean

/-! Read-only extraction of the checked declarations. Run with --run.
Rows use Lean's exact Name.toString keys, sorted independently of import order.
An additional Python program reconstructs the transitive graph from the edges. -/
open Lean

def localModule (m : Name) : Bool :=
  (`GP).isPrefixOf m || (`GP135).isPrefixOf m

def targets : Array Name := #[
  `GP.gilbert_pollak, `GP.gilbert_pollak_standard, `GP.gilbert_pollak_library,
  `OrdinaryGilbertPollak, `GP.geometric_contact, `GP.S_eq_geometric_inf,
  `GP.Ultra.H_eq_integral, `GP.Ultra.p_eq_integral, `GP.Standard.M_isLeast,
  `GP.geoUltra_H_eq_M, `GP.tight_iff_standard, `GP.network, `GP135.Tree.section5_boundary]

def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

def row (h : IO.FS.Handle) (v : List String) : IO Unit := do
  for s in v do
    if s.contains '\t' || s.contains '\n' || s.contains '\r' then
      throw (IO.userError s!"unsupported character in {s}")
  h.putStrLn (String.intercalate "\t" v)

def exportPart (env : Environment) (whole : CollectAxioms.State)
    (logical : NameSet) (groups : Array NameSet) (cons edges : IO.FS.Handle)
    (ordered : Array (String × Name)) : IO (Nat × Nat) := do
  let mut edgeCount := 0
  let mut subset := 0
  for (key,c) in ordered do
    let some idx := env.getModuleIdxFor? c | throw (IO.userError s!"no source for {c}")
    let m := env.header.moduleNames[idx.toNat]!
    let some ci := env.toKernelEnv.find? c | throw (IO.userError s!"missing {c}")
    if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"not logical: {c}")
    if logical.contains c && groups[0]!.contains c then subset := subset + 1
    row cons ([m.toString, key, kind ci, if logical.contains c then "1" else "0"] ++
      groups.toList.map (fun s => if s.contains c then "1" else "0"))
    -- Same recursion as Lean.CollectAxioms, including constructor types.
    let used := match ci with
      | .quotInfo _ | .axiomInfo _ => ({} : NameSet)
      | .ctorInfo _ | .recInfo _ => ci.type.getUsedConstantsAsSet
      | _ => ci.getUsedConstantsAsSet
    let deps := (used.toList.toArray.map (fun d => (d.toString,d))).qsort (fun a b => a.1 < b.1)
    for (k,d) in deps do
      unless whole.visited.contains d do throw (IO.userError s!"edge leaves graph: {c} -> {d}")
      row edges [key,k]
      edgeCount := edgeCount + 1
  return (edgeCount, subset)

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "usage: --run audit/Dependencies.lean directory")
  let dir : System.FilePath := path
  IO.FS.createDirAll dir
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `GP}, {module := `GP135}] {} 0
  let mut groups := #[]
  let mut logical : NameSet := {}
  let mut mods : Array String := #[]
  let mut imports : Array String := #[]
  let mut other : Array String := #[]
  let mut localCount := 0
  let mut whole : CollectAxioms.State := {}
  for m in env.header.moduleNames, data in env.header.moduleData do
    mods := mods.push m.toString
    for imp in data.imports do
      imports := imports.push s!"{m}\t{imp.module}"
    if localModule m then
      localCount := localCount + 1
      for ci in data.constants do
        if ci.isUnsafe || ci.isPartial then
          other := other.push s!"{m}\t{ci.name}\t{ci.isUnsafe}\t{ci.isPartial}"
          continue
        logical := logical.insert ci.name
        let (_, ax) := ((CollectAxioms.collect ci.name).run env).run whole
        whole := ax
  for a in whole.axioms do
    unless #[`propext,`Classical.choice,`Quot.sound].contains a do
      throw (IO.userError s!"unexpected axiom: {a}")
  for n in targets do
    unless logical.contains n do throw (IO.userError s!"unknown root: {n}")
    let (_, ax) := ((CollectAxioms.collect n).run env).run {}
    if n == `OrdinaryGilbertPollak then
      for d in ax.visited do
        if logical.contains d then
          let some idx := env.getModuleIdxFor? d | throw (IO.userError "unknown module")
          unless env.header.moduleNames[idx.toNat]! == `GP.Problem && n.isPrefixOf d do
            throw (IO.userError s!"statement unexpectedly depends on: {d}")
          IO.println s!"mathlib-only statement component {d}"
    groups := groups.push ax.visited
    IO.println s!"{n}\t{ax.visited.toList.length}\t{ax.axioms}"
  let save (name : String) (header : String) (lines : Array String) : IO Unit :=
    IO.FS.writeFile (dir / name) (header ++ String.intercalate "\n" (lines.qsort (· < ·)).toList ++ "\n")
  save "modules.txt" "" mods
  save "imports.tsv" "module\timports\n" imports
  save "compiler.tsv" "module\tdeclaration\tunsafe\tpartial\n" other
  let cons ← IO.FS.Handle.mk (dir / "constants.tsv") .write
  let edges ← IO.FS.Handle.mk (dir / "direct.tsv") .write
  row cons (["module","declaration","kind","local"] ++ targets.toList.map toString)
  row edges ["declaration", "uses"]
  let mut edgeCount := 0
  let mut subset := 0
  let ordered := (whole.visited.toList.toArray.map (fun c => (c.toString,c))).qsort (fun a b => a.1 < b.1)
  -- Keep the interpreter call stack bounded independently of the graph size.
  for i in [0 : ((ordered.size + 127) / 128)] do
    let (a,b) ← exportPart env whole logical groups cons edges (ordered.extract (128*i) (128*i+128))
    edgeCount := edgeCount + a
    subset := subset + b
  cons.flush
  edges.flush
  IO.println s!"modules={mods.size}, local modules={localCount}, local logical={logical.toList.length}"
  IO.println s!"main local={subset}, union={whole.visited.toList.length}, direct edges={edgeCount}"
  IO.println s!"compiler entries outside logical closure={other.size}, axioms={whole.axioms}"
