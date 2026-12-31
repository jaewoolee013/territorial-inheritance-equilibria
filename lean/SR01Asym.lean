/- SR01Asym: the total of all armies, and simple bounds for expected values. -/
import SR01Tullock
import SR01Three
import SR01Ties

open Finset

namespace SR01

variable {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c c₀ : Config V} {i j k v : V}
  {a : Attack V} {W : Finset V}

/-! ### General tools -/

/-- Sum of all resources. -/
def total (c : Config V) : ℝ := ∑ j, c.res j

theorem Good.res_nonneg (hc : Good c) (j : V) : 0 ≤ c.res j := by
  by_cases hj : j ∈ c.active
  · exact (hc.pos j hj).le
  · rw [hc.zero j hj]

theorem Good.res_le_total (hc : Good c) (j : V) : c.res j ≤ total c :=
  single_le_sum (f := c.res) (fun k _ => hc.res_nonneg k) (mem_univ j)

theorem Good.add_le_total (hc : Good c) (hjk : j ≠ k) : c.res j + c.res k ≤ total c := by
  unfold total
  rw [← sum_pair hjk]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => hc.res_nonneg k

omit [Fintype V] [DecidableEq V] in
theorem avg_le {A : Finset V} {g : V → ℝ} {K : ℝ} (hA : 0 < (A.card : ℝ))
    (h : ∀ i ∈ A, g i ≤ K) : (∑ i ∈ A, g i) / (A.card : ℝ) ≤ K := by
  rw [div_le_iff₀ hA]
  calc ∑ i ∈ A, g i ≤ ∑ _i ∈ A, K := sum_le_sum h
    _ = K * A.card := by rw [sum_const, nsmul_eq_mul]; ring

/-- A bound that holds at all final configurations holds in expectation. -/
theorem exec_le (hh : HeirOK M) (hf : ∀ x, 0 < x → 0 < M.f x) (h0 : Good c₀) {F : Config V → ℝ}
    {K : ℝ} (hF : ∀ c', Reach M c₀ c' → F c' ≤ K) :
    ∀ (l : List (Attack V)) (c : Config V), Reach M c₀ c → ValidPlan M i c l → exec M F i l c ≤ K
  | [], c, hr, _ => hF c hr
  | a :: l, c, hr, hv => by
      simp only [exec]
      calc _ ≤ ∑ W ∈ a.targets.powerset, prob M c a W * K := by
            refine sum_le_sum fun W hW => ?_
            have hW' := mem_powerset.1 hW
            have hr' := Reach.step hr hv.1 hv.2.1 hW'
            refine mul_le_mul_of_nonneg_left ?_ (prob_pos hf (hr.good hh h0) hv.1 hW').le
            split_ifs with h1
            · subst h1; exact exec_le hh hf h0 hF l _ hr' hv.2.2
            · exact hF _ hr'
        _ = K := by rw [← sum_mul, prob_sum, one_mul]

theorem E_le (hh : HeirOK M) (hf : ∀ x, 0 < x → 0 < M.f x) (h0 : Good c₀) {s : Profile V}
    (hs : Feasible M c₀ s) {φ : Config V → ℝ} {K : ℝ} (hφ : ∀ c, Reach M c₀ c → φ c ≤ K) :
    ∀ c P, Reach M c₀ c → E M s φ c P ≤ K := by
  -- induction over states; plans are handled through a truncated value function
  refine state_ind fun c P ih1 ih2 hr => ?_
  rcases sdiff_eq_empty_or c P with h | h
  · rw [E_done h]; exact hφ c hr
  · have h' : c.active \ P ≠ ∅ := by intro e; rw [e] at h; simp at h
    rw [E_avg hh (fun i hi hiP => hs c hr P i hi hiP) h']
    refine avg_le h fun j hj => ?_
    obtain ⟨hj1, hj2⟩ := mem_sdiff.1 hj
    unfold pick
    split_ifs with hn
    · exact ih2 j hj1 hj2 hr
    · have hv := hs c hr P j hj1 hj2
      have e := exec_mono hh hf h0 (N := c.active.card) (F := fun c' => E M s φ c' ∅)
        (F' := fun _ => K) (fun c' hr' hlt => ih1 c' hlt ∅ hr') _ c hr hv le_rfl (Or.inl hn)
      exact e.trans (exec_le hh hf h0 (F := fun _ => K) (fun _ _ => le_rfl) _ c hr hv)

end SR01
