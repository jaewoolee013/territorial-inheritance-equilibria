/- SR02Rel: the round of three rulers as a compact system of equations and inequalities. -/
import SR02Round
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas

open Finset

namespace SR01

variable {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c c₀ : Config V} {i j k z : V}
  {a : Attack V} {W : Finset V} {s : Profile V}

/-- `f` continued to the left of zero. -/
def ext0 (f : ℝ → ℝ) (t : ℝ) : ℝ := f (max t 0)

/-- `win`, made continuous everywhere by a floor `δ` under the denominator. -/
noncomputable def wd (f : ℝ → ℝ) (δ a b : ℝ) : ℝ := ext0 f a / max δ (ext0 f a + ext0 f b)

theorem ext0_continuous {f : ℝ → ℝ} (hc : ContinuousOn f (Set.Ici 0)) : Continuous (ext0 f) :=
  hc.comp_continuous (continuous_id.max continuous_const) fun _ => Set.mem_Ici.2 (le_max_right _ _)

theorem wd_continuous {f : ℝ → ℝ} (hc : ContinuousOn f (Set.Ici 0)) {δ : ℝ} (hδ : 0 < δ) :
    Continuous fun p : ℝ × ℝ => wd f δ p.1 p.2 := by
  have h1 := ext0_continuous hc
  unfold wd
  refine (h1.comp continuous_fst).div (continuous_const.max
    ((h1.comp continuous_fst).add (h1.comp continuous_snd))) fun p => ?_
  exact (hδ.trans_le (le_max_left _ _)).ne'

theorem wd_eq {f : ℝ → ℝ} (hf : PoorRewarding f) (h0 : f 0 = 0) {m a b : ℝ} (hm : 0 < m)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : m ≤ a ∨ m ≤ b) : wd f (f m) a b = win f a b := by
  have mono : ∀ x, m ≤ x → f m ≤ f x := fun x hx => by
    rcases hx.eq_or_lt with h | h
    · rw [h]
    · exact (hf.mono _ _ hm h).le
  have nn : ∀ x, 0 ≤ x → 0 ≤ f x := fun x hx => by
    rcases hx.eq_or_lt with h | h
    · rw [← h, h0]
    · exact (hf.pos _ h).le
  unfold wd win ext0
  rw [max_eq_left ha, max_eq_left hb, max_eq_right]
  rcases h with h | h
  · linarith [mono a h, nn b hb]
  · linarith [mono b h, nn a ha]

/-- Payoff of a ruler `z` who is attacked by `i` with the share `x z` of the army of `i`. -/
noncomputable def hit (f : ℝ → ℝ) (δ T : ℝ) (r : V → ℝ) (i : V) (x : V → ℝ) (z : V) : ℝ :=
  T * (wd f δ (r z) (r i * x z) * wd f δ (r z + r i * x z) (T - r z - r i * x z))

/-- Payoffs of all rulers when `i` attacks with shares `x`. -/
noncomputable def gain (f : ℝ → ℝ) (δ T : ℝ) (A : Finset V) (r : V → ℝ) (i : V) (x : V → ℝ)
    (z : V) : ℝ :=
  if z = i then T - ∑ w ∈ A.erase i, hit f δ T r i x w else hit f δ T r i x z

omit [Fintype V] [DecidableEq V] in
theorem hit_continuous {f : ℝ → ℝ} (hc : ContinuousOn f (Set.Ici 0)) {δ : ℝ} (hδ : 0 < δ)
    (T : ℝ) (i z : V) : Continuous fun p : (V → ℝ) × (V → ℝ) => hit f δ T p.1 i p.2 z := by
  have h := wd_continuous hc hδ
  unfold hit
  refine continuous_const.mul (Continuous.mul ?_ ?_)
  · exact h.comp (f := fun p : (V → ℝ) × (V → ℝ) => (p.1 z, p.1 i * p.2 z)) (by fun_prop)
  · exact h.comp (f := fun p : (V → ℝ) × (V → ℝ) =>
      (p.1 z + p.1 i * p.2 z, T - p.1 z - p.1 i * p.2 z)) (by fun_prop)

omit [Fintype V] in
theorem gain_continuous {f : ℝ → ℝ} (hc : ContinuousOn f (Set.Ici 0)) {δ : ℝ} (hδ : 0 < δ)
    (T : ℝ) (A : Finset V) (i z : V) :
    Continuous fun p : (V → ℝ) × (V → ℝ) => gain f δ T A p.1 i p.2 z := by
  unfold gain
  split_ifs
  · exact continuous_const.sub (continuous_finsetSum _ fun w _ => hit_continuous hc hδ T i w)
  · exact hit_continuous hc hδ T i z

/-- Shares of an army sent to neighbours. -/
def Shares (N : V → V → Prop) (i : V) : Set (V → ℝ) :=
  {x | (∀ z, 0 ≤ x z) ∧ (∀ z, ¬ N i z → x z = 0) ∧ ∑ z, x z = 1}

omit [DecidableEq V] in
theorem Shares.le_one {N : V → V → Prop} {x : V → ℝ} (h : x ∈ Shares N i) (z : V) : x z ≤ 1 := by
  rw [← h.2.2]; exact single_le_sum (f := x) (fun w _ => h.1 w) (mem_univ z)

omit [DecidableEq V] in
theorem shares_closed (N : V → V → Prop) (i : V) : IsClosed (Shares N i) := by
  have e : Shares N i = (⋂ z, {x : V → ℝ | 0 ≤ x z}) ∩ ((⋂ z, ⋂ (_ : ¬ N i z), {x : V → ℝ | x z = 0})
      ∩ {x | ∑ z, x z = 1}) := by
    ext x; simp [Shares]
  rw [e]
  refine (isClosed_iInter fun z => isClosed_le continuous_const (continuous_apply z)).inter
    ((isClosed_iInter fun z => isClosed_iInter fun _ => isClosed_eq (continuous_apply z)
      continuous_const).inter (isClosed_eq (by fun_prop) continuous_const))

/-- Shares chosen, resulting payoffs, and values of the states of one round. -/
abbrev Om (V : Type) :=
  (Finset V → V → V → ℝ) × (Finset V → V → V → ℝ) × (Finset V → V → ℝ)

/-- The constant bound on all entries. -/
def bnd (V : Type) (B : ℝ) : Om V := (fun _ _ _ => B, fun _ _ _ => B, fun _ _ => B)

/-- `ω` describes optimal play in one round among the rulers `A` with resources `r`:
`ω.2.2 P z` is the value for `z` after the rulers in `P` have chosen peace, `ω.2.1 P i` are the
payoffs when `i` is asked then, and `ω.1 P i` are the shares used if `i` attacks. -/
structure Rel (f : ℝ → ℝ) (δ T : ℝ) (A : Finset V) (N : V → V → Prop) (r : V → ℝ) (ω : Om V) :
    Prop where
  done : ∀ z ∈ A, ω.2.2 A z = r z
  avg : ∀ P ⊂ A, ∀ z ∈ A, ω.2.2 P z * ((A \ P).card : ℝ) = ∑ i ∈ A \ P, ω.2.1 P i z
  choice : ∀ P ⊂ A, ∀ i ∈ A \ P, (∀ z ∈ A, ω.2.1 P i z = ω.2.2 (insert i P) z) ∨
    (ω.1 P i ∈ Shares N i ∧ ∀ z ∈ A, ω.2.1 P i z = gain f δ T A r i (ω.1 P i) z)
  wait : ∀ P ⊂ A, ∀ i ∈ A \ P, ω.2.2 (insert i P) i ≤ ω.2.1 P i i
  best : ∀ P ⊂ A, ∀ i ∈ A \ P, ∀ x ∈ Shares N i, gain f δ T A r i x i ≤ ω.2.1 P i i

theorem rel_closed {f : ℝ → ℝ} (hc : ContinuousOn f (Set.Ici 0)) {δ : ℝ} (hδ : 0 < δ)
    (T : ℝ) (A : Finset V) (N : V → V → Prop) :
    IsClosed {p : (V → ℝ) × Om V | Rel f δ T A N p.1 p.2} := by
  have cη : ∀ P z, Continuous fun p : (V → ℝ) × Om V => p.2.2.2 P z := fun P z => by fun_prop
  have cy : ∀ P i z, Continuous fun p : (V → ℝ) × Om V => p.2.2.1 P i z := fun P i z => by fun_prop
  have cx : ∀ P i, Continuous fun p : (V → ℝ) × Om V => p.2.1 P i := fun P i => by fun_prop
  have cg : ∀ P i z, Continuous fun p : (V → ℝ) × Om V => gain f δ T A p.1 i (p.2.1 P i) z :=
    fun P i z => (gain_continuous hc hδ T A i z).comp
      (f := fun p : (V → ℝ) × Om V => (p.1, p.2.1 P i)) (continuous_fst.prodMk (cx P i))
  have cg' : ∀ (x : V → ℝ) i z, Continuous fun p : (V → ℝ) × Om V => gain f δ T A p.1 i x z :=
    fun x i z => (gain_continuous hc hδ T A i z).comp
      (f := fun p : (V → ℝ) × Om V => (p.1, x)) (continuous_fst.prodMk continuous_const)
  have e : {p : (V → ℝ) × Om V | Rel f δ T A N p.1 p.2} =
      {p | ∀ z ∈ A, p.2.2.2 A z = p.1 z} ∩
      ({p | ∀ P ⊂ A, ∀ z ∈ A, p.2.2.2 P z * ((A \ P).card : ℝ) = ∑ i ∈ A \ P, p.2.2.1 P i z} ∩
      ({p | ∀ P ⊂ A, ∀ i ∈ A \ P, (∀ z ∈ A, p.2.2.1 P i z = p.2.2.2 (insert i P) z) ∨
        (p.2.1 P i ∈ Shares N i ∧ ∀ z ∈ A, p.2.2.1 P i z = gain f δ T A p.1 i (p.2.1 P i) z)} ∩
      ({p | ∀ P ⊂ A, ∀ i ∈ A \ P, p.2.2.2 (insert i P) i ≤ p.2.2.1 P i i} ∩
      {p | ∀ P ⊂ A, ∀ i ∈ A \ P, ∀ x ∈ Shares N i, gain f δ T A p.1 i x i ≤ p.2.2.1 P i i}))) := by
    ext p
    exact ⟨fun h => ⟨h.done, h.avg, h.choice, h.wait, h.best⟩,
      fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩
  rw [e]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)))
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun z => isClosed_iInter fun _ => isClosed_eq (cη A z) (by fun_prop)
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun P => isClosed_iInter fun _ => isClosed_iInter fun z =>
      isClosed_iInter fun _ => isClosed_eq ((cη P z).mul continuous_const)
        (continuous_finsetSum _ fun i _ => cy P i z)
  · simp only [Set.ofPred_forall, Set.ofPred_or, Set.ofPred_and]
    refine isClosed_iInter fun P => isClosed_iInter fun _ => isClosed_iInter fun i =>
      isClosed_iInter fun _ => IsClosed.union ?_ (IsClosed.inter ?_ ?_)
    · exact isClosed_iInter fun z => isClosed_iInter fun _ => isClosed_eq (cy P i z) (cη _ z)
    · exact (shares_closed N i).preimage (cx P i)
    · exact isClosed_iInter fun z => isClosed_iInter fun _ => isClosed_eq (cy P i z) (cg P i z)
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun P => isClosed_iInter fun _ => isClosed_iInter fun i =>
      isClosed_iInter fun _ => isClosed_le (cη _ i) (cy P i i)
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun P => isClosed_iInter fun _ => isClosed_iInter fun i =>
      isClosed_iInter fun _ => isClosed_iInter fun x => isClosed_iInter fun _ =>
        isClosed_le (cg' x i i) (cy P i i)

end SR01
