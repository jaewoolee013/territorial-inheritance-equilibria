/- SP01Push: a random choice carried over by a map.

A mixed strategy is a probability on plans for any σ-algebra (`SR03.Mix.Lot`).  To compare plans with and without labels such a probability
has to be carried over by a map `g`.  The σ-algebra on the other side consists of all sets whose preimage is measurable up to a set of measure
zero.  Then a function `φ` has an expected value on the other side exactly when `φ ∘ g` has one, and the two are equal; if there is none, the
number that Lean assigns (zero) is the same too. -/
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory

namespace SP01

variable {α β : Type} [mα : MeasurableSpace α] (μ : Measure α) (g : α → β)

/-- `g`, read on the space with all sets that are measurable up to a set of measure zero. -/
def nmap : NullMeasurableSpace α μ → β := g

/-- The identity from the completed space to the space itself. -/
def nid : NullMeasurableSpace α μ → α := fun x => x

/-- Sets whose preimage is measurable up to a set of measure zero. -/
@[instance_reducible] def pushAlg : MeasurableSpace β := MeasurableSpace.map (nmap μ g) inferInstance

/-- The probability of a set is the probability of its preimage. -/
noncomputable def push : @Measure β (pushAlg μ g) := @Measure.map _ _ _ (pushAlg μ g) (nmap μ g) μ.completion

theorem nmap_meas : @Measurable _ _ _ (pushAlg μ g) (nmap μ g) := fun _ hs => hs

theorem push_mset {s : Set β} : @MeasurableSet β (pushAlg μ g) s ↔ NullMeasurableSet (g ⁻¹' s) μ := Iff.rfl

theorem nid_mp : MeasurePreserving (nid μ) μ.completion μ := by
  have hm : Measurable (nid μ) := fun s hs => (hs.nullMeasurableSet : NullMeasurableSet s μ)
  refine ⟨hm, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm hs]
  exact Measure.completion_apply μ s

theorem push_ok [IsProbabilityMeasure μ] : @IsProbabilityMeasure β (pushAlg μ g) (push μ g) := by
  let _ := pushAlg μ g
  refine ⟨?_⟩
  show Measure.map (nmap μ g) μ.completion Set.univ = 1
  rw [Measure.map_apply (nmap_meas μ g) MeasurableSet.univ]
  exact (Measure.completion_apply μ Set.univ).trans measure_univ

theorem push_ae {p : β → Prop} (h : ∀ᵐ x ∂μ, p (g x)) : let _ := pushAlg μ g; ∀ᵐ y ∂(push μ g), p y := by
  let _ := pushAlg μ g
  have h0 : μ {x | p (g x)}ᶜ = 0 := h
  have hs : MeasurableSet {y | p y} := (NullMeasurableSet.of_null h0).of_compl
  have : ∀ᵐ y ∂(Measure.map (nmap μ g) μ.completion), p y := by
    rw [ae_map_iff (nmap_meas μ g).aemeasurable hs]
    exact h
  exact this

theorem push_int {φ : β → ℝ} : (let _ := pushAlg μ g; Integrable φ (push μ g)) ↔ Integrable (fun x => φ (g x)) μ := by
  let _ := pushAlg μ g
  constructor
  · intro h
    have h1 : Integrable (φ ∘ nmap μ g) μ.completion := (h : Integrable φ (Measure.map (nmap μ g) μ.completion)).comp_measurable (nmap_meas μ g)
    have h2 : AEStronglyMeasurable (fun x => φ (g x)) μ := by
      obtain ⟨f, hf, e⟩ := h1.1
      have hf' : NullMeasurable (fun x : α => f x) μ := fun B hB => hf.measurable hB
      have e' : (fun x : α => f x) =ᵐ[μ] fun x => φ (g x) := Filter.EventuallyEq.symm e
      exact (hf'.aemeasurable.congr e').aestronglyMeasurable
    exact ((nid_mp μ).integrable_comp h2).1 h1
  · intro h
    have h1 : Integrable (φ ∘ nmap μ g) μ.completion := ((nid_mp μ).integrable_comp h.1).2 h
    have hm : Measurable φ := fun B hB => (h.1.aemeasurable.nullMeasurable hB : NullMeasurableSet _ μ)
    exact (integrable_map_measure hm.aestronglyMeasurable (nmap_meas μ g).aemeasurable).2 h1

theorem push_mean (φ : β → ℝ) : (let _ := pushAlg μ g; ∫ y, φ y ∂(push μ g)) = ∫ x, φ (g x) ∂μ := by
  let _ := pushAlg μ g
  by_cases h : Integrable (fun x => φ (g x)) μ
  · have h' : Integrable φ (Measure.map (nmap μ g) μ.completion) := (push_int μ g).2 h
    show ∫ y, φ y ∂(Measure.map (nmap μ g) μ.completion) = _
    rw [integral_map (nmap_meas μ g).aemeasurable h'.1]
    have k := nid_mp μ
    have h2 := integral_map (μ := μ.completion) k.measurable.aemeasurable (f := fun x => φ (g x)) (by rw [k.map_eq]; exact h.1)
    rw [k.map_eq] at h2
    exact h2.symm
  · have h' : ¬ Integrable φ (push μ g) := fun k => h ((push_int μ g).1 k)
    rw [integral_undef h]; exact integral_undef h'

end SP01
