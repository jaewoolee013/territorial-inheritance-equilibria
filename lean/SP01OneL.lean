/- SP01OneL: which deviations the results on Markov perfect equilibria need.

A notion of equilibrium with fewer possible deviations has more equilibria, so a statement "there is none" is strongest for the notion with the
fewest deviations.  `NoBetterPlan` is a very weak notion: at every state that can occur no ruler gains by one other possible plan, chosen for
certain, once.  Everything else stays as it is.  `one_sure` carries the absence of such profiles from the game with one heir to the games with
labels.  `NoEquilibrium` collects the four kinds of equilibrium that are excluded in C09 (iii) and C08 (ii).

What is required of the profile itself: at every state that can occur every ruler draws his plan from a probability on some σ-algebra of his
own for which "waiting" is an event, almost every plan is possible, and all expected payoffs exist. -/
import SP01Markov
import SP01OneM

open Finset MeasureTheory

namespace SP01

open SR01 SR04 SR06 SR03.Mix

variable {V : Type} [Fintype V] [DecidableEq V] {L : LModel V} {M : Model V} {c c₀ : Config V} {i : V} {P : Finset V}

/-- **A mixed Markov profile without a better single plan**, with labels. -/
structure NoBetterPlan (L : LModel V) (c₀ : Config V) (σ : MProfA V) : Prop where
  feasible : MFeasA L c₀ σ
  integrable : ∀ c, ReachA L c₀ c → ∀ P i, i ∈ c.active → i ∉ P → ∀ j, (σ c P i).Int (pickA L σ (fun c' => c'.res j) c P i)
  best : ∀ c, ReachA L c₀ c → ∀ P ⊆ c.active, ∀ i ∈ c.active, i ∉ P → ∀ l, VP L i c l →
    pickA L σ (fun c' => c'.res i) c P i l ≤ (σ c P i).mean (pickA L σ (fun c' => c'.res i) c P i)

/-- Leaving out the labels of such a profile gives such a profile of the game with one heir. -/
theorem one_sure (H : Sure L M) (hh : HeirOK M) (h0 : Good c₀) {σ : MProfA V} (h : NoBetterPlan L c₀ σ) : OneM M c₀ fun c P i => (σ c P i).down := by
  have fM := feas_down H hh h0 h.feasible
  have C := corr_down H hh h0 h.feasible
  have E := fun φ => em_corr H hh h0 C h.feasible fM φ
  refine ⟨fM, fun c hr P i hi hiP j => down_int _ _ ?_, fun c hr P hP i hi hiP k hk => ?_⟩
  · have ok := h.feasible c (reach_up H hh h0 hr) P i hi hiP
    have := h.integrable c (reach_up H hh h0 hr) P i hi hiP j
    let _ := (σ c P i).alg
    refine (this : Integrable _ (σ c P i).μ).congr (ok.2.2.mono fun l hl => ?_)
    obtain ⟨h1, h2⟩ := off_down H l c (hr.good hh h0) hl
    exact pick_corr H hh h0 hr (fun c' g1 _ => E _ c' ∅ g1) (E _ c _ hr) h1 h2
  · obtain ⟨l, h1, h2⟩ := off_up H k c (hr.good hh h0) hk
    have g := fun {l k} (hk : ValidPlan M i c k) (h : Off L M i c l k) =>
      pick_corr (P := P) (φ := fun c' => c'.res i) H hh h0 hr (fun c' g1 _ => E _ c' ∅ g1) (E _ c _ hr) hk h
    rw [← g hk h2, ← C c hr P i hi hiP _ _ fun l k _ hk h => g hk h]
    exact h.best c (reach_up H hh h0 hr) P hP i hi hiP l h1

/-- For pure Markov profiles the notion says: no other possible plan is better, at any state that can occur. -/
theorem one_pure {s : ProfA V} : NoBetterPlan L c₀ (pur s) ↔ FeasA L c₀ s ∧ ∀ c, ReachA L c₀ c → ∀ P ⊆ c.active, ∀ i ∈ c.active, i ∉ P → ∀ l, VP L i c l →
    pickA L (pur s) (fun c' => c'.res i) c P i l ≤ pickA L (pur s) (fun c' => c'.res i) c P i (s c P i) := by
  constructor
  · refine fun h => ⟨fun c hr P i hi hiP => ?_, fun c hr P hP i hi hiP l hl => ?_⟩
    · have ok : ∀ᵐ l ∂(@Measure.dirac _ ⊤ (s c P i)), VP L i c l := (h.feasible c hr P i hi hiP).2.2
      let _ : MeasurableSpace (List (Act V)) := ⊤
      exact (ae_dirac_iff MeasurableSpace.measurableSet_top).1 ok
    · rw [← LotA.sure_mean (s c P i) (pickA L (pur s) (fun c' => c'.res i) c P i)]
      exact h.best c hr P hP i hi hiP l hl
  · rintro ⟨f, h⟩
    refine ⟨pur_feas f, fun c hr P i hi hiP j => ?_, fun c hr P hP i hi hiP l hl => ?_⟩
    · let _ : MeasurableSpace (List (Act V)) := ⊤
      have : MeasurableSingletonClass (List (Act V)) := ⟨fun _ => trivial⟩
      show Integrable _ (Measure.dirac (s c P i))
      exact integrable_dirac (by simp)
    · rw [show pur s c P i = LotA.sure (s c P i) from rfl, LotA.sure_mean]
      exact h c hr P hP i hi hiP l hl

/-- **No equilibrium of any of the four kinds**: no pure subgame perfect equilibrium with memory, no mixed Markov profile without a better
single plan, no mixed and no pure Markov perfect equilibrium. -/
structure NoEquilibrium (L : LModel V) (c₀ : Config V) : Prop where
  spe : ¬ ∃ σ, SR06.IsSPE L (c₀, ∅) σ
  plan : ¬ ∃ σ, NoBetterPlan L c₀ σ
  mixed : ¬ ∃ σ, IsMixMPEA L c₀ σ
  pure : ¬ ∃ s, IsMPEA L c₀ s

/-- **From the game with one heir to every version with labels.** -/
theorem no_equilibrium (H : Sure L M) (hh : HeirOK M) (hL : Lott L) (hf : ∀ x, 0 < x → 0 < M.f x) (h0 : Good c₀)
    (h : (¬ ∃ σ, SR03.IsSPE M (c₀, ∅) σ) ∧ (¬ ∃ σ, IsMixMPE M c₀ σ) ∧ ¬ ∃ s, IsMPE M c₀ s) : NoEquilibrium L c₀ :=
  have k := none_sure H hh hL hf h0 h
  ⟨k.1, fun ⟨_, g⟩ => h.2.1 ⟨_, OneM.mix hh hf h0 (one_sure H hh h0 g)⟩, k.2.1, k.2.2⟩

end SP01
