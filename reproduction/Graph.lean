/- Dependency graph and axiom audit.  Run in lean/:  lake env lean --run ../reproduction/Graph.lean <root module> <output folder>
Writes  names.tsv  (index, name, kind, flags, module)  and  edges.txt  (index: indices of the constants that occur in the type and the value)
for all constants of the project modules and everything below them, and  axioms.tsv  (constant of the modules SP01*, axioms by Lean's own `collectAxioms`). -/
import Lean
open Lean

def isProject (m : Name) : Bool := let s := m.toString; s.startsWith "SR0" || s.startsWith "SP01"

def used (c : ConstantInfo) : Array Name := Id.run do
  let mut r := c.type.getUsedConstants
  if let some v := c.value? (allowOpaque := true) then r := r ++ v.getUsedConstants
  match c with
  | .inductInfo i => r := r ++ i.ctors.toArray ++ i.all.toArray
  | .ctorInfo i => r := r.push i.induct
  | .recInfo i => do
      r := r ++ i.all.toArray
      for k in i.rules do r := r ++ k.rhs.getUsedConstants
  | _ => pure ()
  return r

def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem" | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot" | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor" | .recInfo _ => "recursor"

def main (args : List String) : IO UInt32 := do
  let [root, out] := args | throw <| IO.userError "usage: Graph.lean ROOT OUT"
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := root.toName }] {} (trustLevel := 0)
  let modOf (n : Name) : Name := match env.getModuleIdxFor? n with
    | some i => env.header.moduleNames[i.toNat]!
    | none => .anonymous
  let mut proj : Array Name := #[]
  for i in [0:env.header.moduleNames.size] do
    if isProject env.header.moduleNames[i]! then
      proj := proj ++ env.header.moduleData[i]!.constNames
  let idx ← IO.mkRef ({} : Std.HashMap Name Nat)
  let order ← IO.mkRef (#[] : Array Name)
  let number (n : Name) : IO Nat := do
    if let some j := (← idx.get)[n]? then return j
    let j ← order.modifyGet fun o => (o.size, o.push n)
    idx.modify (·.insert n j)
    return j
  let missing ← IO.mkRef 0
  let edges ← IO.FS.Handle.mk s!"{out}/edges.txt" .write
  for n in proj do discard <| number n
  let mut k := 0
  while k < (← order.get).size do
    let n := (← order.get)[k]!
    match env.find? n with
    | none => missing.modify (· + 1); edges.putStrLn s!"{k}: ?"
    | some c =>
      let mut out : Array String := #[]
      for u in used c do out := out.push (toString (← number u))
      edges.putStrLn s!"{k}: {" ".intercalate out.toList}"
    k := k + 1
  let order ← order.get
  let missing ← missing.get
  let names ← IO.FS.Handle.mk s!"{out}/names.tsv" .write
  let mut count := 0
  for i in [0:order.size] do
    let n := order[i]!
    match env.find? n with
    | none => names.putStrLn s!"{i}\t{n}\tMISSING\t\t"
    | some c =>
      let fl := (if c.isUnsafe then "unsafe " else "") ++ (if c.isPartial then "partial" else "")
      names.putStrLn s!"{i}\t{n}\t{kind c}\t{fl}\t{modOf n}"
      if isProject (modOf n) then count := count + 1
  -- Lean's own answer (`collectAxioms`, the function behind `#print axioms`); in this version it reads tables stored in the compiled
  -- modules, so it is compared with the graph above, which is read from the constants themselves
  let ax ← IO.FS.Handle.mk s!"{out}/axioms.tsv" .write
  let ctx : Core.Context := { fileName := "", fileMap := default }
  let mut all : NameSet := {}
  for n in proj do
    unless (modOf n).toString.startsWith "SP01" do continue
    let (axs, _) ← (collectAxioms n : CoreM (Array Name)).toIO ctx { env }
    for a in axs do all := all.insert a
    ax.putStrLn s!"{n}\t{" ".intercalate (axs.toList.map toString)}"
  IO.println s!"modules {env.header.moduleNames.size}, project modules {(env.header.moduleNames.filter isProject).size}"
  IO.println s!"project constants {proj.size} (found in the environment {count}), constants reached {order.size}, not found {missing}"
  IO.println s!"axioms of the constants in SP01* by collectAxioms: {all.toList}"
  return 0
