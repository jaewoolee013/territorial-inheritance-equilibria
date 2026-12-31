/- Compares two compiled versions of the package.  Every non-auxiliary constant of the modules `SR0*` of version B must occur in version A in a module of
the same name with the same kind, type and value (lemmas that Lean generates on demand, such as `foo.eq_1`, may stand in another module; they
are listed).  Names that Lean makes up for parts of a declaration (`_proof_1`, `match_1`, ...) may be
numbered differently. Only those reached during normalization are processed by content.  Annotations without logical meaning are left out.
Run:  lean --run Compare.lean MODULES_A MODULES_B LEAN_PATH_A LEAN_PATH_B     (MODULES: comma separated root modules) -/
import Lean
open Lean

def load (path roots : String) : IO Environment := do
  searchPathRef.set (System.SearchPath.parse path ++ [(← findSysroot) / "lib" / "lean"])
  importModules ((roots.splitOn ",").toArray.map fun m => { module := m.toName }) {} (trustLevel := 0)

def isProject (m : Name) : Bool := m.toString.startsWith "SR0"

def modOf (env : Environment) (n : Name) : Name := match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

/-- Names that are made up by Lean inside a declaration. -/
def isAux (n : Name) : Bool := n.components.any fun c => match c with
  | .str _ s => s.startsWith "_proof_" || s.startsWith "match_" || s.startsWith "_simp_" || s.startsWith "_aux" || s.startsWith "_f" || s.startsWith "_sunfold" || s.startsWith "_unary"
  | _ => false

structure S where
  ids : Std.HashMap (Expr × Expr) Nat := {}
  a : Std.HashMap Name Expr := {}
  b : Std.HashMap Name Expr := {}

abbrev M := StateT S IO

/-- Without annotations (`mdata`).  The kernel ignores them; some hold a source position, and two of these never count as equal. -/
partial def bare (e : Expr) : Expr := e.replace fun
  | .mdata _ b => some (bare b)
  | _ => none

/-- The expression with every made-up name replaced by a number that depends only on its content. -/
partial def norm (env : Environment) (second : Bool) (e : Expr) : M Expr := do
  let e := bare e
  let mut map : Std.HashMap Name Name := {}
  for n in e.getUsedConstants do
    if isAux n && isProject (modOf env n) then
      let s ← get
      let new ← match (if second then s.b else s.a)[n]? with
        | some x => pure x
        | none => do
          let some c := env.find? n | throw <| IO.userError s!"{n}?"
          let t ← norm env second c.type
          let v ← norm env second ((c.value? (allowOpaque := true)).getD (.const n []))
          let s ← get
          let i := s.ids[(t, v)]?.getD s.ids.size
          let x := Expr.const (.num `made_up i) []
          set { s with ids := s.ids.insert (t, v) i, a := if second then s.a else s.a.insert n x, b := if second then s.b.insert n x else s.b }
          pure x
      map := map.insert n new.constName!
  if map.isEmpty then return e
  return e.replace fun
    | .const n us => map[n]?.map fun m => .const m us
    | _ => none

def main (args : List String) : IO UInt32 := do
  let [ra, rb, pa, pb] := args | throw <| IO.userError "usage: Compare.lean ROOTS_A ROOTS_B PATH_A PATH_B"
  let A ← load pa ra
  let B ← load pb rb
  let mut st : S := {}
  let mut same := 0; let mut moved := 0; let mut aux := 0; let mut bad := 0; let mut thms := 0
  for i in [0:B.header.moduleNames.size] do
    let m := B.header.moduleNames[i]!
    unless isProject m do continue
    for n in B.header.moduleData[i]!.constNames do
      if isAux n then aux := aux + 1; continue
      let some c := B.find? n | IO.println s!"not in B's environment: {n}"; bad := bad + 1; continue
      match A.find? n with
      | none => IO.println s!"MISSING IN A: {m} {n}"; bad := bad + 1
      | some d =>
        let f : M Bool := do
          let k := c.isTheorem == d.isTheorem && c.isAxiom == d.isAxiom && c.isInductive == d.isInductive && c.isDefinition == d.isDefinition && c.levelParams == d.levelParams
          let t := (← norm A false d.type) == (← norm B true c.type)
          let v := match d.value? (allowOpaque := true), c.value? (allowOpaque := true) with
            | none, none => pure true
            | some x, some y => return k && t && (← norm A false x) == (← norm B true y)
            | _, _ => pure false
          return k && t && (← v)
        let (ok, st') ← f.run st
        st := st'
        if ok then
          same := same + 1
          if c.isTheorem then thms := thms + 1
          if modOf A n != m then moved := moved + 1; IO.println s!"identical, but in A in the module {modOf A n}: {m} {n}"
        else bad := bad + 1; IO.println s!"DIFFERENT: {m} {n}"
  IO.println s!"constants of B compared {same + bad}: identical in A {same} (theorems {thms}), not identical {bad}; in another module {moved}; auxiliary entries skipped as roots {aux}, visited in normalization A {st.a.size}, B {st.b.size}"
  return if bad == 0 then 0 else 1
