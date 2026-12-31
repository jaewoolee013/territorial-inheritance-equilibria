/- SR04AJ: the total of all armies in the states of SR04AE. -/
import SR04AI

open Finset

namespace SR04

open SR01 SR03

variable {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c : Config V} {i j k m r t x y' z : V} {P W R : Finset V} {a : Attack V}
  {l : List (Attack V)} {K : Config V → Finset V → Set (V → ℝ)} {v A D : V → ℝ} {J I Q S y e : ℝ}

theorem Fan.sumR (hc : Good c) (h : Fan M c j i k m J I Q S) : sumR c = J + I + Q + S := by
  have e : SR03.sumR c = ∑ t ∈ c.active, c.res t :=
    (sum_subset (subset_univ _) fun t _ ht => hc.zero t ht).symm
  have n1 : j ∉ ({i, k, m} : Finset V) := by simp [h.ji, h.jk, h.jm]
  have n2 : i ∉ ({k, m} : Finset V) := by simp [h.ik, h.im]
  rw [e, h.act, sum_insert n1, sum_insert n2, sum_pair h.km, h.rj, h.ri, h.rk, h.rm]; ring

end SR04
