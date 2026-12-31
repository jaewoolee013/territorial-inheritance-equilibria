/- SR05V: near the tie each of the four rulers attacks as soon as he is asked; the exact payoffs. -/
import SR05T
import SR05U
import SR04AL

open Finset

set_option linter.unusedSectionVars false

namespace SR05

open Real SR03 SR04
open SR01 hiding stk
open Set (Icc)

variable {γ B C X Y Z ε J : ℝ}

theorem sum_mid {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c : Config V} {i j k m : V} {J I Q S : ℝ} (h : Fan M c j i k m J I Q S) (g : V → ℝ) :
    c.active \ {j} ≠ ∅ ∧ ((c.active \ {j}).card : ℝ) = 3 ∧ ∑ r ∈ c.active \ {j}, g r = g i + g k + g m := by
  have n0 : j ∉ ({i, k, m} : Finset V) := by simp [h.ji, h.jk, h.jm]
  have n1 : i ∉ ({k, m} : Finset V) := by simp [h.ik, h.im]
  have e : c.active \ {j} = {i, k, m} := by
    rw [h.act, sdiff_singleton_eq_erase, erase_insert n0]
  rw [e]
  refine ⟨insert_ne_empty _ _, ?_, by rw [sum_insert n1, sum_pair h.km]; ring⟩
  rw [card_insert_of_notMem n1, card_pair h.km]; norm_num

section
variable (h0 : 0 < γ) (h1 : γ < 1)
include h0 h1

end

end SR05
