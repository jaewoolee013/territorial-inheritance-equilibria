/- SR04BB: the payoffs of an equilibrium in mixed strategies: one vector for every state, and all payoffs together are all resources. -/
import SR04BA

open Finset MeasureTheory

namespace SR04

open SR01 SR03 SR03.Mix

variable {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c c₀ : Config V} {x y z i : V} {P : Finset V} {v w : V → ℝ} {σ : MProfile V}

omit [Fintype V] in
theorem exec_zero : ∀ (l : List (Attack V)) (c : Config V), exec M (fun _ => (0:ℝ)) i l c = 0
  | [], _ => rfl
  | a :: l, c => by
      simp only [exec]
      refine sum_eq_zero fun W _ => ?_
      split_ifs with h1
      · rw [exec_zero l]; ring
      · ring

omit [Fintype V] in
theorem exec_sum {ι : Type} (S : Finset ι) (F : ι → Config V → ℝ) (l : List (Attack V)) (c : Config V) :
    exec M (fun c => ∑ j ∈ S, F j c) i l c = ∑ j ∈ S, exec M (F j) i l c := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact exec_zero l c
  | insert a s ha ih => simp only [sum_insert ha]; rw [exec_add, ih]

/-- All expected payoffs together are all resources. -/
theorem mpay_sum (hh : HeirOK M) (H : OneM M c₀ σ) : ∀ c P, Reach M c₀ c → ∑ j, mpay M σ j c P = total c₀ := by
  refine state_ind fun c P ih1 ih2 hr => ?_
  by_cases hd : c.active \ P = ∅
  · rw [← total_reach hr]; exact sum_congr rfl fun j _ => Em_done hd
  have hcard : ((c.active \ P).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 (ne_empty_iff_nonempty.1 hd)).ne'
  have e : ∀ j, mpay M σ j c P = (∑ i ∈ c.active \ P, (σ c P i).mean (pickm M σ (fun c' => c'.res j) c P i)) / ((c.active \ P).card : ℝ) :=
    fun j => Em_avg hh (fun i hi hiP => H.feasible c hr P i hi hiP) hd
  simp only [e]
  rw [← sum_div, sum_comm, div_eq_iff hcard]
  have key : ∀ i ∈ c.active \ P, ∑ j, (σ c P i).mean (pickm M σ (fun c' => c'.res j) c P i) = total c₀ := by
    intro i hi
    obtain ⟨hi, hiP⟩ := mem_sdiff.1 hi
    have ok := H.feasible c hr P i hi hiP
    have e2 : ∀ l, ValidPlan M i c l → ∑ j, pickm M σ (fun c' => c'.res j) c P i l = total c₀ := by
      intro l hl
      by_cases hn : l = []
      · subst hn; simp only [pickm, ite_true]; exact ih2 i hi hiP hr
      · simp only [pickm, hn, ite_false]
        rw [← exec_sum univ (fun j c' => Em M σ (fun c' => c'.res j) c' ∅)]
        exact exec_const hh (N := c.active.card) (A := c.active) (fun c' hr' _ hlt => ih1 c' hlt ∅ hr') l c hr subset_rfl hl le_rfl (Or.inl hn)
    unfold Lot.mean
    let _ := (σ c P i).alg
    have : IsProbabilityMeasure (σ c P i).μ := ok.1
    have := integral_finsetSum (μ := (σ c P i).μ) univ fun j _ => H.integrable c hr P i hi hiP j
    show ∑ j, ∫ l, pickm M σ (fun c' => c'.res j) c P i l ∂(σ c P i).μ = _
    rw [← this, integral_congr_ae (ok.2.2.mono fun l hl => e2 l hl), integral_const]
    simp
  rw [sum_congr rfl key, sum_const, nsmul_eq_mul, mul_comm]

/-- The payoff vectors of the mixed profile `σ`. -/
def KM (M : Model V) (c₀ : Config V) (σ : MProfile V) (c : Config V) (P : Finset V) : Set (V → ℝ) :=
  {v | Reach M c₀ c ∧ P ⊆ c.active ∧ ∀ j, v j = mpay M σ j c P}

/-- What is used of an equilibrium in mixed strategies: a system with one vector for every state that can be reached; the vectors add up
to all resources. -/
structure One (M : Model V) (c₀ : Config V) (K : Config V → Finset V → Set (V → ℝ)) : Prop where
  sys : Sys M K
  ex : ∀ c, Reach M c₀ c → ∀ P ⊆ c.active, ∃ v, v ∈ K c P
  one : ∀ c P v w, v ∈ K c P → w ∈ K c P → v = w
  sum : ∀ c P v, v ∈ K c P → ∑ j, v j = total c₀

theorem mix_one (hh : HeirOK M) (h0 : Good c₀) (H : IsMixMPE M c₀ σ) : One M c₀ (KM M c₀ σ) where
  sys := mix_sys hh h0 H
  ex c hr P hP := ⟨fun j => mpay M σ j c P, hr, hP, fun _ => rfl⟩
  one c P v w hv hw := by funext j; rw [hv.2.2 j, hw.2.2 j]
  sum c P v hv := by
    rw [← mpay_sum hh (H.one hh) c P hv.1]; exact sum_congr rfl fun j _ => hv.2.2 j

end SR04
