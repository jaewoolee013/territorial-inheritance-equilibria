/- SR04V: what equilibria with memory and equilibria in mixed strategies have in common.  A family of sets of payoff vectors
`K c P`, one for every state, is a system (`Sys`) when every vector in it comes from optimal answers followed by vectors of the family. -/
import SR03Z
import SR03MA
import SR02Exist4

open Finset

namespace SR04

open SR01 SR03

variable {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c : Config V} {i j : V} {P : Finset V}

/-- `d` are expected payoffs when ruler `i` is asked at `c`: every plan `l` has a payoff vector `A l`, taken from `C` after peace and
built from `K` after a war; no plan is better for `i`, some plan is as good, and `d` lies between the payoffs of the optimal plans. -/
def Ask (M : Model V) (K : Config V → Set (V → ℝ)) (C : Set (V → ℝ)) (i : V) (c : Config V) (d : V → ℝ) : Prop :=
  ∃ A : List (Attack V) → V → ℝ, (∀ l, ValidPlan M i c l → A l ∈ Att M K C i l c) ∧
    (∀ l, ValidPlan M i c l → A l i ≤ d i) ∧ (∃ l, ValidPlan M i c l ∧ A l i = d i) ∧
    (∀ j k, (∀ l, ValidPlan M i c l → A l i = d i → A l j ≤ k) → d j ≤ k) ∧
    (∀ j k, (∀ l, ValidPlan M i c l → A l i = d i → k ≤ A l j) → k ≤ d j)

/-- A family of payoff vectors that is closed under optimal play. -/
structure Sys (M : Model V) (K : Config V → Finset V → Set (V → ℝ)) : Prop where
  good : ∀ c P v, v ∈ K c P → Good c
  done : ∀ c P v, v ∈ K c P → c.active \ P = ∅ → v = c.res
  step : ∀ c P v, v ∈ K c P → c.active \ P ≠ ∅ → ∃ D : V → V → ℝ,
    (∀ j, v j * ((c.active \ P).card : ℝ) = ∑ i ∈ c.active \ P, D i j) ∧
    ∀ i ∈ c.active \ P, Ask M (fun c' => K c' ∅) (K c (insert i P)) i c (D i)

/-! ### Equilibria with memory -/

/-- The payoff vectors of the profile `σ` after the histories that lead to the state `(c, P)`. -/
def KH (M : Model V) (z : Config V × Finset V) (σ : HProfile V) (c : Config V) (P : Finset V) : Set (V → ℝ) :=
  {v | ∃ h, Legal M z h ∧ cur M z h = (c, P) ∧ ∀ j, v j = EH M (fun c => c.res j) c P (shifts h σ)}

theorem shift_shifts (h : List (Event V)) (e : Event V) (σ : HProfile V) : shift e (shifts h σ) = shifts (h ++ [e]) σ := by
  funext g; simp [shift, shifts]

theorem spe_sys (hh : HeirOK M) {z : Config V × Finset V} (hz : Good z.1) {σ : HProfile V} (H : IsSPE M z σ) : Sys M (KH M z σ) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rintro c P v ⟨h, hL, hc, -⟩
    have := (cur_reach h z hL).good hh hz
    rw [hc] at this; exact this
  · rintro c P v ⟨h, hL, hc, hv⟩ hd
    funext j; rw [hv j, EH_done hd]
  · rintro c P v ⟨h, hL, hc, hv⟩ hd
    have fe : ∀ i ∈ c.active, i ∉ P → ValidPlan M i c (shifts h σ [] i) := by
      intro i hi hiP
      have := H.feasible h hL i (by rw [hc]; exact hi) (by rw [hc]; exact hiP)
      rw [hc] at this
      simpa [shifts] using this
    have hcard : (0:ℝ) < ((c.active \ P).card : ℝ) := by exact_mod_cast card_pos.2 (ne_empty_iff_nonempty.1 hd)
    -- the vector of every plan
    let A : V → List (Attack V) → V → ℝ := fun i l j => pickH M (fun c => c.res j) c P i l (fun ω => shift ⟨i, l, ω⟩ (shifts h σ))
    refine ⟨fun i j => A i (shifts h σ [] i) j, fun j => ?_, fun i hi => ?_⟩
    · rw [hv j, EH_avg hh fe hd, div_mul_cancel₀ _ hcard.ne']
    obtain ⟨hi, hiP⟩ := mem_sdiff.1 hi
    refine ⟨A i, fun l hl => ⟨?_, ?_⟩, fun l hl => ?_, ⟨_, fe i hi hiP, rfl⟩, fun j k hk => hk _ (fe i hi hiP) rfl,
      fun j k hk => hk _ (fe i hi hiP) rfl⟩
    · rintro rfl
      refine ⟨h ++ [⟨i, [], []⟩], (legal_append _ _ _).2 ⟨hL, ?_⟩, ?_, fun j => ?_⟩
      · rw [hc]; exact ⟨⟨hi, hiP, trivial, rfl⟩, trivial⟩
      · rw [cur_append, hc]; exact nxt_peace (M := M) (c, P) i []
      · show pickH M _ c P i [] _ = _
        rw [pickH, ite_eq_left rfl, shift_shifts]
    · intro hne
      refine ⟨fun ω j => EH M (fun c => c.res j) (run M i l ω c) ∅ (shift ⟨i, l, ω⟩ (shifts h σ)), fun ω ho => ?_, fun j => ?_⟩
      · refine ⟨h ++ [⟨i, l, ω⟩], (legal_append _ _ _).2 ⟨hL, ?_⟩, ?_, fun j => ?_⟩
        · rw [hc]; exact ⟨⟨hi, hiP, hl, ho⟩, trivial⟩
        · rw [cur_append, hc]; exact nxt_war (M := M) (c, P) i hne ω
        · show EH M _ _ ∅ (shift _ _) = _
          rw [shift_shifts]
      · show pickH M _ c P i l _ = _
        rw [pickH, ite_eq_right hne]
    · -- one deviation at the history `h`
      let τ : HProfile V := fun h' j => if h' = h ∧ j = i then l else σ h' j
      have ft : FeasH M z τ := by
        intro h' hL' j hj hjP
        by_cases e : h' = h ∧ j = i
        · obtain ⟨rfl, rfl⟩ := e
          have : τ h' j = l := by simp [τ]
          rw [this, hc]; exact hl
        · have : τ h' j = σ h' j := by simp only [τ, e, ite_false]
          rw [this]; exact H.feasible h' hL' j hj hjP
      have ha : ∀ h' j, j ≠ i → τ h' j = σ h' j := fun h' j hj => by simp [τ, hj]
      have opt := H.opt i τ ft ha h hL
      rw [hc] at opt
      have t0 : ∀ j, shifts h τ [] j = if j = i then l else shifts h σ [] j := fun j => by simp [shifts, τ]
      have ft' : ∀ j ∈ c.active, j ∉ P → ValidPlan M j c (shifts h τ [] j) := by
        intro j hj hjP
        rw [t0]; split_ifs with e
        · subst e; exact hl
        · exact fe j hj hjP
      have later : ∀ e, shift e (shifts h τ) = shift e (shifts h σ) := by
        intro e
        rw [shift_shifts, shift_shifts]
        funext g j
        show τ _ j = σ _ j
        have : ¬ (h ++ [e] ++ g = h ∧ j = i) := by
          rintro ⟨h1, -⟩
          have := congrArg List.length h1
          simp at this
        simp only [τ, this, ite_false]
      change EH M (fun c => c.res i) c P _ ≤ EH M (fun c => c.res i) c P _ at opt
      rw [EH_avg hh ft' hd, EH_avg hh fe hd, div_le_div_iff_of_pos_right hcard] at opt
      simp only [later] at opt
      rw [← add_sum_erase _ _ (mem_sdiff.2 ⟨hi, hiP⟩), ← add_sum_erase _ _ (mem_sdiff.2 ⟨hi, hiP⟩)] at opt
      have rest : ∑ j ∈ (c.active \ P).erase i, pickH M (fun c => c.res i) c P j (shifts h τ [] j)
          (fun ω => shift ⟨j, shifts h τ [] j, ω⟩ (shifts h σ)) = ∑ j ∈ (c.active \ P).erase i, pickH M (fun c => c.res i) c P j (shifts h σ [] j)
          (fun ω => shift ⟨j, shifts h σ [] j, ω⟩ (shifts h σ)) := by
        refine sum_congr rfl fun j hj => ?_
        rw [t0, ite_eq_right (mem_erase.1 hj).1]
      rw [rest, t0, ite_eq_left rfl] at opt
      show pickH M _ c P i l _ ≤ pickH M _ c P i _ _
      linarith

/-! ### Equilibria in mixed strategies -/

open SR03.Mix MeasureTheory in
theorem mix_sys (hh : HeirOK M) {c₀ : Config V} (h0 : Good c₀) {σ : MProfile V} (H : IsMixMPE M c₀ σ) :
    Sys M (fun c P => {v | Reach M c₀ c ∧ P ⊆ c.active ∧ ∀ j, v j = mpay M σ j c P}) := by
  have H := H.one hh
  refine ⟨?_, ?_, ?_⟩
  · rintro c P v ⟨hr, -, -⟩; exact hr.good hh h0
  · rintro c P v ⟨hr, -, hv⟩ hd
    funext j; rw [hv j, mpay, Em_done hd]
  · rintro c P v ⟨hr, hP, hv⟩ hd
    have hcard : ((c.active \ P).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 (ne_empty_iff_nonempty.1 hd)).ne'
    refine ⟨fun i j => (σ c P i).mean (pickm M σ (fun c' => c'.res j) c P i), fun j => ?_, fun i hi => ?_⟩
    · rw [hv j, mpay, Em_avg hh (fun i hi hiP => H.feasible c hr P i hi hiP) hd, div_mul_cancel₀ _ hcard]
    obtain ⟨hi, hiP⟩ := mem_sdiff.1 hi
    have ok := H.feasible c hr P i hi hiP
    have hopt := fun l hl => H.best c hr P hP i hi hiP l hl
    obtain ⟨k1, -, -⟩ := Lot.opt ok (g := fun l j => pickm M σ (fun c' => c'.res j) c P i l)
      (fun j => rfl) (H.integrable c hr P i hi hiP) (i := i) hopt
    -- almost every plan drawn is optimal
    have ae : let _ := (σ c P i).alg; ∀ᵐ l ∂(σ c P i).μ, ValidPlan M i c l ∧ pickm M σ (fun c' => c'.res i) c P i l =
        (σ c P i).mean (pickm M σ (fun c' => c'.res i) c P i) := by
      let _ := (σ c P i).alg
      obtain ⟨h1, h2, h3⟩ := ok
      have : IsProbabilityMeasure (σ c P i).μ := h1
      have hint : Integrable (pickm M σ (fun c' => c'.res i) c P i) (σ c P i).μ := H.integrable c hr P i hi hiP i
      set d := (σ c P i).mean (pickm M σ (fun c' => c'.res i) c P i) with hd'
      have e : ∫ l, (d - pickm M σ (fun c' => c'.res i) c P i l) ∂(σ c P i).μ = 0 := by
        rw [integral_sub (integrable_const _) hint, integral_const, hd']
        simp [Lot.mean]
      have nn : 0 ≤ᵐ[(σ c P i).μ] fun l => d - pickm M σ (fun c' => c'.res i) c P i l := h3.mono fun l hl => sub_nonneg.2 (hopt l hl)
      have := (integral_eq_zero_iff_of_nonneg_ae nn ((integrable_const _).sub hint)).1 e
      filter_upwards [h3, this] with l hl h0
      exact ⟨hl, by have : d - pickm M σ (fun c' => c'.res i) c P i l = 0 := h0; linarith⟩
    refine ⟨fun l j => pickm M σ (fun c' => c'.res j) c P i l, fun l hl => ⟨?_, ?_⟩, hopt, k1, fun j k hk => ?_, fun j k hk => ?_⟩
    · rintro rfl
      exact ⟨hr, insert_subset hi hP, fun j => by simp [pickm, mpay]⟩
    · intro hne
      refine ⟨fun ω j => mpay M σ j (run M i l ω c) ∅, fun ω ho => ⟨hr.trans (run_reach _ _ _ hl ho), empty_subset _, fun j => rfl⟩, fun j => ?_⟩
      show pickm M σ _ c P i l = _
      rw [pickm, ite_eq_right hne, exec_eq]; rfl
    · let _ := (σ c P i).alg
      have : IsProbabilityMeasure (σ c P i).μ := ok.1
      have := integral_mono_ae (μ := (σ c P i).μ) (H.integrable c hr P i hi hiP j) (integrable_const k)
        (ae.mono fun l hl => hk l hl.1 hl.2)
      rw [integral_const] at this
      simpa [Lot.mean] using this
    · let _ := (σ c P i).alg
      have : IsProbabilityMeasure (σ c P i).μ := ok.1
      have := integral_mono_ae (μ := (σ c P i).μ) (integrable_const k) (H.integrable c hr P i hi hiP j)
        (ae.mono fun l hl => hk l hl.1 hl.2)
      rw [integral_const] at this
      simpa [Lot.mean] using this

end SR04
