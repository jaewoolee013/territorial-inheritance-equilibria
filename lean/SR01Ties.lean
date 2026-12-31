/- SR01Ties: expected values are affine in the final values. -/
import SR01Cont
import SR01Three
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

open Finset

namespace SR01

variable {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c c₀ : Config V} {i j k : V}
  {a : Attack V} {W : Finset V}

/-! ### Affine final values -/

/-- Execution of a plan is affine in the final values. -/
theorem exec_one_sub (hh : HeirOK M) (hf : ∀ x, 0 < x → 0 < M.f x) (h0 : Good c₀)
    {F F' : Config V → ℝ} {N : ℕ}
    (hF : ∀ c', Reach M c₀ c' → c'.active.card < N → F' c' = 1 - F c') :
    ∀ (l : List (Attack V)) (c : Config V), Reach M c₀ c → ValidPlan M i c l →
      c.active.card ≤ N → (l ≠ [] ∨ c.active.card < N) → exec M F' i l c = 1 - exec M F i l c
  | [], c, hr, _, _, h => by
      rcases h with h | h
      · exact absurd rfl h
      · exact hF c hr h
  | a :: l, c, hr, hv, hN, _ => by
      simp only [exec]
      have e := prob_sum (M := M) c a
      rw [← e, ← sum_sub_distrib]
      refine sum_congr rfl fun W hW => ?_
      have hW' := mem_powerset.1 hW
      have hr' := Reach.step hr hv.1 hv.2.1 hW'
      have hlt := (card_after_lt hh hv.1 hW').trans_le hN
      split_ifs with h1
      · subst h1
        rw [exec_one_sub hh hf h0 hF l _ hr' hv.2.2 hlt.le (Or.inr hlt)]; ring
      · rw [hF _ hr' hlt]; ring

theorem E_one_sub (hh : HeirOK M) (hf : ∀ x, 0 < x → 0 < M.f x) (h0 : Good c₀) {s : Profile V}
    (hs : Feasible M c₀ s) {φ : Config V → ℝ} :
    ∀ c P, Reach M c₀ c → E M s (fun c => 1 - φ c) c P = 1 - E M s φ c P := by
  refine state_ind fun c P ih1 ih2 hr => ?_
  rcases sdiff_eq_empty_or c P with h | h
  · rw [E_done h, E_done h]
  · have h' : c.active \ P ≠ ∅ := by intro e; rw [e] at h; simp at h
    rw [E_avg hh (fun i hi hiP => hs c hr P i hi hiP) h',
      E_avg hh (fun i hi hiP => hs c hr P i hi hiP) h', eq_sub_iff_add_eq, ← add_div,
      ← sum_add_distrib, div_eq_one_iff_eq h.ne', card_eq_sum_ones, Nat.cast_sum]
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨hj1, hj2⟩ := mem_sdiff.1 hj
    unfold pick
    split_ifs with hn
    · rw [ih2 j hj1 hj2 hr]; simp
    · rw [exec_one_sub hh hf h0 (N := c.active.card) (F := fun c' => E M s φ c' ∅)
        (fun c' hr' hlt => ih1 c' hlt ∅ hr') _ c hr (hs c hr P j hj1 hj2) le_rfl (Or.inl hn)]
      simp

end SR01
