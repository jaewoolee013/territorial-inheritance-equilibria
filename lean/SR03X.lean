/- SR03X: maps on which the land rule after a total defeat does not matter for who borders whom. -/
import SR03W

open Finset

namespace SR03

open SR01

variable {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c c' c₀ : Config V} {i j : V} {P W : Finset V}
  {a a' : Attack V}

/-- `b` is absorbed by `a`. -/
def Mg (R : V → V → Prop) (a b : V) (u v : V) : Prop :=
  u ≠ v ∧ ∃ u' v', (if u' = b then a else u') = u ∧ (if v' = b then a else v') = v ∧ R u' v'

/-- All of `W` is absorbed by `i`. -/
def MgS (R : V → V → Prop) (i : V) (W : Finset V) (u v : V) : Prop :=
  u ≠ v ∧ ∃ u' v', (if u' ∈ W then i else u') = u ∧ (if v' ∈ W then i else v') = v ∧ R u' v'

/-! ### Borders after a war -/

theorem nbr_win {G : SimpleGraph V} (hW : W.Nonempty) (u v : V) :
    Nbr G (after M c i a W) u v ↔ MgS (Nbr G c) i W u v := by
  have h0 : W ≠ ∅ := hW.ne_empty
  constructor
  · rintro ⟨h1, x, y, h2, h3, h4⟩
    simp only [after, h0, false_and, ite_false] at h2 h3
    refine ⟨h1, c.owner x, c.owner y, h2, h3, ?_, x, y, rfl, rfl, h4⟩
    intro e; apply h1; rw [← h2, ← h3, e]
  · rintro ⟨h1, u', v', h2, h3, -, x, y, rfl, rfl, h4⟩
    refine ⟨h1, x, y, ?_, ?_, h4⟩
    · simp only [after, h0, false_and, ite_false]; exact h2
    · simp only [after, h0, false_and, ite_false]; exact h3

theorem nbr_lose {G : SimpleGraph V} (u v : V) :
    Nbr G (after M c i a ∅) u v ↔ Mg (Nbr G c) (M.heir c i a) i u v := by
  constructor
  · rintro ⟨h1, x, y, h2, h3, h4⟩
    simp only [after, notMem_empty, ite_false, true_and] at h2 h3
    refine ⟨h1, c.owner x, c.owner y, h2, h3, ?_, x, y, rfl, rfl, h4⟩
    intro e; apply h1; rw [← h2, ← h3, e]
  · rintro ⟨h1, u', v', h2, h3, -, x, y, rfl, rfl, h4⟩
    refine ⟨h1, x, y, ?_, ?_, h4⟩
    · simp only [after, notMem_empty, ite_false, true_and]; exact h2
    · simp only [after, notMem_empty, ite_false, true_and]; exact h3

end SR03
