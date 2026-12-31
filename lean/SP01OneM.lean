/- SP01OneM: how many deviations have to be compared in a Markov perfect equilibrium in mixed strategies.

`SR03.Mix.IsMixMPE` compares a mixed Markov profile with all feasible mixed Markov strategies of one ruler, changed at any number of states;
such a deviation need not have expected payoffs, and then Lean counts it with the value zero.  `SR03.Mix.OneM` only compares with one possible
plan chosen for certain at one state.  Payoffs are never negative, so both notions are the same (`oneM_iff`).  Hence the results on the
absence of mixed Markov perfect equilibria do not depend on deviations whose expected payoffs do not exist, and they hold for every notion
that allows at least the single sure plans.  Deviations that depend on the history are not treated here. -/
import SR03W
import SR03MA

open Finset MeasureTheory

namespace SP01

open SR01 SR03 SR03.Mix

variable {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c c₀ : Config V} {i : V} {P : Finset V}

/-- No ruler ever expects a negative payoff. -/
theorem em_nonneg (hh : HeirOK M) (hf : ∀ x, 0 < x → 0 < M.f x) (h0 : Good c₀) {σ : MProfile V} (f : MFeas M c₀ σ) (j : V) :
    ∀ c P, Reach M c₀ c → 0 ≤ Em M σ (fun c' => c'.res j) c P := by
  refine state_ind fun c P ih1 ih2 hr => ?_
  have hc := hr.good hh h0
  by_cases hd : c.active \ P = ∅
  · rw [Em_done hd]
    by_cases hj : j ∈ c.active
    · exact (hc.pos j hj).le
    · exact (hc.zero j hj).ge
  · rw [Em_avg hh (fun i hi hiP => f c hr P i hi hiP) hd]
    refine div_nonneg (sum_nonneg fun i hi => ?_) (Nat.cast_nonneg _)
    obtain ⟨hi, hiP⟩ := mem_sdiff.1 hi
    have ok := f c hr P i hi hiP
    let _ := (σ c P i).alg
    refine integral_nonneg_of_ae (ok.2.2.mono fun l hl => ?_)
    show 0 ≤ pickm M σ (fun c' => c'.res j) c P i l
    unfold pickm
    by_cases e : l = []
    · rw [ite_eq_left e]; exact ih2 i hi hiP hr
    · rw [ite_eq_right e, exec_eq]
      have h1 : execH M i l c (fun _ => 0) = 0 := by
        have : ∀ (l : List (Attack V)) (c : Config V), execH M i l c (fun _ => 0) = 0 := by
          intro l
          induction l with
          | nil => intro c; rfl
          | cons a l ih => intro c; simp only [execH]; exact sum_eq_zero fun W _ => by split_ifs <;> simp [ih]
        exact this l c
      rw [← h1]
      exact execH_mono hh hf l c hc hl fun ω ho => ih1 _ ((run_card hh _ ω c hl ho).2 e) ∅ (hr.trans (run_reach _ _ _ hl ho))

/-- **A profile without a better single plan is a Markov perfect equilibrium in mixed strategies**: no mixed Markov strategy, changed at any
number of states, with or without expected payoffs, is better. -/
theorem OneM.mix (hh : HeirOK M) (hf : ∀ x, 0 < x → 0 < M.f x) (h0 : Good c₀) {σ : MProfile V} (h : OneM M c₀ σ) : IsMixMPE M c₀ σ := by
  refine ⟨h.feasible, h.integrable, fun i σ' f' ha => ?_⟩
  have key : ∀ c P, Reach M c₀ c → P ⊆ c.active → mpay M σ' i c P ≤ mpay M σ i c P := by
    refine state_ind fun c P ih1 ih2 hr hP => ?_
    have hc := hr.good hh h0
    unfold mpay at ih1 ih2 ⊢
    by_cases hd : c.active \ P = ∅
    · rw [Em_done hd, Em_done hd]
    · rw [Em_avg hh (fun j hj hjP => f' c hr P j hj hjP) hd, Em_avg hh (fun j hj hjP => h.feasible c hr P j hj hjP) hd]
      refine div_le_div_of_nonneg_right (sum_le_sum fun j hj => ?_) (Nat.cast_nonneg _)
      obtain ⟨hj, hjP⟩ := mem_sdiff.1 hj
      have ok := h.feasible c hr P j hj hjP
      have ok' := f' c hr P j hj hjP
      -- plan by plan
      have pt : ∀ l, ValidPlan M j c l → pickm M σ' (fun c' => c'.res i) c P j l ≤ pickm M σ (fun c' => c'.res i) c P j l := by
        intro l hl
        unfold pickm
        by_cases e : l = []
        · rw [ite_eq_left e, ite_eq_left e]; exact ih2 j hj hjP hr (insert_subset hj hP)
        · rw [ite_eq_right e, ite_eq_right e, exec_eq, exec_eq]
          exact execH_mono hh hf l c hc hl fun ω ho => ih1 _ ((run_card hh _ ω c hl ho).2 e) ∅ (hr.trans (run_reach _ _ _ hl ho)) (empty_subset _)
      -- the average under `σ` is not negative
      have nn : 0 ≤ (σ c P j).mean (pickm M σ (fun c' => c'.res i) c P j) := by
        let _ := (σ c P j).alg
        refine integral_nonneg_of_ae (ok.2.2.mono fun l hl => ?_)
        show 0 ≤ pickm M σ (fun c' => c'.res i) c P j l
        unfold pickm
        by_cases e : l = []
        · rw [ite_eq_left e]; exact em_nonneg hh hf h0 h.feasible i c _ hr
        · rw [ite_eq_right e, exec_eq]
          have h1 : ∀ (l : List (Attack V)) (c : Config V), execH M j l c (fun _ => 0) = 0 := by
            intro l
            induction l with
            | nil => intro c; rfl
            | cons a l ih => intro c; simp only [execH]; exact sum_eq_zero fun W _ => by split_ifs <;> simp [ih]
          rw [← h1 l c]
          exact execH_mono hh hf l c hc hl fun ω ho => em_nonneg hh hf h0 h.feasible i _ ∅ (hr.trans (run_reach _ _ _ hl ho))
      by_cases int : (σ' c P j).Int (pickm M σ' (fun c' => c'.res i) c P j)
      · by_cases e : j = i
        · subst e
          let _ := (σ' c P j).alg
          have : IsProbabilityMeasure (σ' c P j).μ := ok'.1
          have k := integral_mono_ae (μ := (σ' c P j).μ) int (integrable_const ((σ c P j).mean (pickm M σ (fun c' => c'.res j) c P j)))
            (ok'.2.2.mono fun l hl => (pt l hl).trans (h.best c hr P hP j hj hjP l hl))
          rw [integral_const] at k
          simpa [Lot.mean] using k
        · rw [ha c P j e] at int ⊢
          let _ := (σ c P j).alg
          exact integral_mono_ae (μ := (σ c P j).μ) int (h.integrable c hr P j hj hjP i) (ok.2.2.mono fun l hl => pt l hl)
      · have : (σ' c P j).mean (pickm M σ' (fun c' => c'.res i) c P j) = 0 := by
          let _ := (σ' c P j).alg
          exact integral_undef int
        rw [this]; exact nn
  exact fun c hr P hP _ _ => key c P hr hP

/-- **The two notions agree.** -/
theorem oneM_iff (hh : HeirOK M) (hf : ∀ x, 0 < x → 0 < M.f x) (h0 : Good c₀) {σ : MProfile V} : OneM M c₀ σ ↔ IsMixMPE M c₀ σ :=
  ⟨OneM.mix hh hf h0, fun h => h.one hh⟩

end SP01
