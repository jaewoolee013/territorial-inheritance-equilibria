/- SP01Markov: Markov perfect equilibria of the game with labels, pure and mixed, and their relation to the game with one heir.

`SR01.IsMPE` and `SR03.Mix.IsMixMPE` are stated for `Model`, where moves have no labels.  This file states the same two notions for the game
with labels (`LModel`): a strategy depends on the state, on the rulers who have waited in the round and on who is asked; every state counts
that can occur, also after the draw of an heir with probability zero; a deviation is any feasible strategy of the same kind, at any number
of states.  If a rule gives the land for certain to the heir named by `M`, an equilibrium with labels becomes one without labels when the
labels are left out.  So the absence of Markov perfect equilibria carries over from `M` to every version with labels. -/
import SP01Sure
import SP01Push
import SR03MA

open Finset MeasureTheory

set_option linter.unusedVariables false

namespace SP01

open SR01 SR06 SR03.Mix

variable {V : Type} [Fintype V] [DecidableEq V] {L : LModel V} {M : Model V} {c c₀ : Config V} {i : V} {P : Finset V}

/-! ### Definitions -/

/-- A random choice of a plan with labels: a measure on the set of all plans, for any σ-algebra. -/
structure LotA (V : Type) where
  alg : MeasurableSpace (List (Act V))
  μ : @Measure (List (Act V)) alg

/-- Expected value of `g` under a random choice. -/
noncomputable def LotA.mean (m : LotA V) (g : List (Act V) → ℝ) : ℝ := let _ := m.alg; ∫ l, g l ∂m.μ

/-- `m` is a probability, "waiting" is an event, and almost every plan drawn has the property `p`. -/
def LotA.Ok (m : LotA V) (p : List (Act V) → Prop) : Prop :=
  let _ := m.alg; IsProbabilityMeasure m.μ ∧ MeasurableSet {l : List (Act V) | l = []} ∧ ∀ᵐ l ∂m.μ, p l

/-- `g` has an expected value under `m`. -/
def LotA.Int (m : LotA V) (g : List (Act V) → ℝ) : Prop := let _ := m.alg; Integrable g m.μ

/-- The sure choice of `l`. -/
noncomputable def LotA.sure (l : List (Act V)) : LotA V := ⟨⊤, @Measure.dirac _ ⊤ l⟩

/-- Expected value of `F` at the state in which the plan ends. -/
noncomputable def execA (L : LModel V) (F : Config V → ℝ) (i : V) : List (Act V) → Config V → ℝ
  | [], c => F c
  | b :: l, c => ∑ o ∈ outs i b.1, pro L c i b o * (if o = full i b.1 then execA L F i l (aft c i b.1 o) else F (aft c i b.1 o))

/-- A mixed Markov profile with labels. -/
abbrev MProfA (V : Type) := Config V → Finset V → V → LotA V

/-- Expected final value of `φ` from the state `(c, P)`. -/
noncomputable def EmA (L : LModel V) (σ : MProfA V) (φ : Config V → ℝ) : Config V → Finset V → ℝ
  | c, P =>
    if c.active \ P = ∅ then φ c
    else (∑ i ∈ (c.active \ P).attach, (σ c P i.1).mean fun l =>
      if l = [] then EmA L σ φ c (insert i.1 P)
      else execA L (fun c' => if h : c'.active.card < c.active.card then EmA L σ φ c' ∅ else φ c') i.1 l c) / ((c.active \ P).card : ℝ)
  termination_by c P => (c.active.card, (c.active \ P).card)
  decreasing_by
    · apply Prod.Lex.right
      apply card_lt_card
      rw [ssubset_iff_of_subset]
      · refine ⟨i.1, i.2, ?_⟩
        simp
      · intro x hx
        simp only [mem_sdiff, mem_insert, not_or] at hx ⊢
        exact ⟨hx.1, hx.2.2⟩
    · exact Prod.Lex.left _ _ h

/-- Value of the plan `l` of ruler `i` at `(c, P)`. -/
noncomputable def pickA (L : LModel V) (σ : MProfA V) (φ : Config V → ℝ) (c : Config V) (P : Finset V) (i : V) (l : List (Act V)) : ℝ :=
  if l = [] then EmA L σ φ c (insert i P) else execA L (fun c' => EmA L σ φ c' ∅) i l c

/-- States that can occur in the game started at `c₀`, heirs with probability zero included. -/
inductive ReachA (L : LModel V) (c₀ : Config V) : Config V → Prop
  | refl : ReachA L c₀ c₀
  | step {c : Config V} {i : V} {a : Attack V} {t : V} {o : Out V} :
      ReachA L c₀ c → a.Valid L.G c i → L.tag c i a t → o ∈ outs i a → ReachA L c₀ (aft c i a o)

/-- Almost every plan drawn is possible, at every state that can occur. -/
def MFeasA (L : LModel V) (c₀ : Config V) (σ : MProfA V) : Prop :=
  ∀ c, ReachA L c₀ c → ∀ P i, i ∈ c.active → i ∉ P → (σ c P i).Ok (VP L i c)

/-- **Markov perfect equilibrium in mixed strategies, with labels.**  All expected payoffs exist, and at every state that can occur no ruler
gains by another feasible mixed Markov strategy of his own, at any number of states.  As in `SR03.Mix.IsMixMPE` a deviation need not have
expected payoffs; then the number compared is the value zero that Lean gives to an integral that does not exist. -/
structure IsMixMPEA (L : LModel V) (c₀ : Config V) (σ : MProfA V) : Prop where
  feasible : MFeasA L c₀ σ
  integrable : ∀ c, ReachA L c₀ c → ∀ P i, i ∈ c.active → i ∉ P → ∀ j, (σ c P i).Int (pickA L σ (fun c' => c'.res j) c P i)
  opt : ∀ i σ', MFeasA L c₀ σ' → (∀ c P j, j ≠ i → σ' c P j = σ c P j) →
    ∀ c, ReachA L c₀ c → ∀ P, P ⊆ c.active → i ∈ c.active → i ∉ P → EmA L σ' (fun c' => c'.res i) c P ≤ EmA L σ (fun c' => c'.res i) c P

/-- A pure Markov profile with labels. -/
abbrev ProfA (V : Type) := Config V → Finset V → V → List (Act V)

/-- A pure profile, seen as a mixed one that is always sure. -/
noncomputable def pur (s : ProfA V) : MProfA V := fun c P i => LotA.sure (s c P i)

/-- The profile prescribes only possible plans at the states that can occur. -/
def FeasA (L : LModel V) (c₀ : Config V) (s : ProfA V) : Prop := ∀ c, ReachA L c₀ c → ∀ P i, i ∈ c.active → i ∉ P → VP L i c (s c P i)

/-- **Markov perfect equilibrium in pure strategies, with labels**: no ruler gains by another feasible pure Markov strategy. -/
structure IsMPEA (L : LModel V) (c₀ : Config V) (s : ProfA V) : Prop where
  feasible : FeasA L c₀ s
  opt : ∀ i s', FeasA L c₀ s' → (∀ c P j, j ≠ i → s' c P j = s c P j) →
    ∀ c, ReachA L c₀ c → ∀ P, P ⊆ c.active → i ∈ c.active → i ∉ P → EmA L (pur s') (fun c' => c'.res i) c P ≤ EmA L (pur s) (fun c' => c'.res i) c P

/-! ### One step -/

omit [Fintype V] [DecidableEq V] in
theorem LotA.sure_ok {l : List (Act V)} {p : List (Act V) → Prop} (h : p l) : (LotA.sure l).Ok p := by
  let _ : MeasurableSpace (List (Act V)) := ⊤
  refine ⟨Measure.dirac.isProbabilityMeasure, trivial, ?_⟩
  show ∀ᵐ l' ∂(Measure.dirac l), p l'
  rw [ae_dirac_eq]; exact h

omit [Fintype V] [DecidableEq V] in
theorem LotA.sure_mean (l : List (Act V)) (g : List (Act V) → ℝ) : (LotA.sure l).mean g = g l := by
  let _ : MeasurableSpace (List (Act V)) := ⊤
  have : MeasurableSingletonClass (List (Act V)) := ⟨fun _ => trivial⟩
  show ∫ l', g l' ∂(Measure.dirac l) = g l
  exact integral_dirac g l

omit [Fintype V] [DecidableEq V] in
theorem LotA.mean_congr {m : LotA V} {p : List (Act V) → Prop} (h : m.Ok p) {g g' : List (Act V) → ℝ} (e : ∀ l, p l → g l = g' l) : m.mean g = m.mean g' := by
  let _ := m.alg
  exact integral_congr_ae (h.2.2.mono fun l hl => e l hl)

theorem execA_congr {N : ℕ} {F F' : Config V → ℝ} (hF : ∀ c' : Config V, c'.active.card < N → F c' = F' c') : ∀ (l : List (Act V)) (c : Config V), VP L i c l →
    c.active.card ≤ N → l ≠ [] ∨ c.active.card < N → execA L F i l c = execA L F' i l c
  | [], c, _, _, h => hF c (h.resolve_left fun h => h rfl)
  | b :: l, c, hl, hN, _ => by
      refine sum_congr rfl fun o ho => ?_
      have h1 := (card_aft_lt hl.1 ho).trans_le hN
      congr 1
      split_ifs with e
      · subst e; exact execA_congr hF l _ hl.2.2 h1.le (Or.inr h1)
      · exact hF _ h1

theorem EmA_done {σ : MProfA V} {φ : Config V → ℝ} (h : c.active \ P = ∅) : EmA L σ φ c P = φ c := by rw [EmA, ite_eq_left h]

theorem EmA_avg {σ : MProfA V} {φ : Config V → ℝ} (hv : ∀ i ∈ c.active, i ∉ P → (σ c P i).Ok (VP L i c)) (h : c.active \ P ≠ ∅) :
    EmA L σ φ c P = (∑ i ∈ c.active \ P, (σ c P i).mean (pickA L σ φ c P i)) / ((c.active \ P).card : ℝ) := by
  rw [EmA, ite_eq_right h, ← sum_attach (c.active \ P)]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have hi := mem_sdiff.1 i.2
  refine LotA.mean_congr (hv i.1 hi.1 hi.2) fun l hl => ?_
  unfold pickA
  by_cases hs : l = []
  · simp [hs]
  · rw [ite_eq_right hs, ite_eq_right hs]
    refine execA_congr (N := c.active.card) (fun c' hc' => ?_) _ c hl le_rfl (Or.inl hs)
    simp [hc']

theorem ReachA.good (h : ReachA L c₀ c) (h0 : Good c₀) : Good c := by
  induction h with
  | refl => exact h0
  | step _ hv _ ho ih => exact good_aft ih hv ho

theorem reach_up (H : Sure L M) (hh : HeirOK M) (h0 : Good c₀) (h : Reach M c₀ c) : ReachA L c₀ c := by
  induction h with
  | refl => exact ReachA.refl
  | @step c i a W hr hv ha hW ih =>
    have hc := hr.good hh h0
    obtain ⟨b, h1, h2⟩ := H.up c i a hc hv ha
    rw [← mk1_aft, ← h2.same.aft (mk1_mem H hc hv hW)]
    exact ReachA.step ih (H.G ▸ h2.same.valid hv) h1 (by rw [h2.same.outs]; exact mk1_mem H hc hv hW)

/-! ### The same values with and without labels -/

theorem off_execA (H : Sure L M) : ∀ {l : List (Act V)} {k : List (Attack V)} {c : Config V}, Good c → ValidPlan M i c k → Off L M i c l k →
    ∀ F : Config V → ℝ, execA L F i l c = exec M F i k c
  | [], [], _, _, _, _, _ => rfl
  | b :: l, a :: k, c, hc, hk, h, F => by
      have hv := hk.1
      show ∑ o ∈ outs i b.1, pro L c i b o * (if o = full i b.1 then execA L F i l (aft c i b.1 o) else F (aft c i b.1 o)) =
        ∑ W ∈ a.targets.powerset, prob M c a W * (if W = a.targets then exec M F i k (after M c i a W) else F (after M c i a W))
      rw [sum_point H hc hv h.1]
      refine sum_congr rfl fun W hW => ?_
      have hW := mem_powerset.1 hW
      rw [h.1.same.full, h.1.same.aft (mk1_mem H hc hv hW), mk1_aft]
      congr 1
      by_cases e : W = a.targets
      · rw [ite_eq_left ((mk1_full hv.nonempty).2 e), ite_eq_left e]
        subst e
        exact off_execA H (good_after H hc hv subset_rfl) hk.2.2 h.2 _
      · rw [ite_eq_right fun h => e ((mk1_full hv.nonempty).1 h), ite_eq_right e]
  | [], _ :: _, _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, _, h, _ => h.elim

/-- The two profiles choose the same attacks with the same probabilities, at every state of the game with one heir. -/
def Corr (L : LModel V) (M : Model V) (c₀ : Config V) (σ : MProfA V) (τ : MProfile V) : Prop :=
  ∀ c, Reach M c₀ c → ∀ P j, j ∈ c.active → j ∉ P → ∀ (gA : List (Act V) → ℝ) (gM : List (Attack V) → ℝ),
    (∀ l k, VP L j c l → ValidPlan M j c k → Off L M j c l k → gA l = gM k) → (σ c P j).mean gA = (τ c P j).mean gM

theorem pick_corr (H : Sure L M) (hh : HeirOK M) (h0 : Good c₀) {σ : MProfA V} {τ : MProfile V} {φ : Config V → ℝ} (hr : Reach M c₀ c)
    (e1 : ∀ c', Reach M c₀ c' → c'.active.card < c.active.card → EmA L σ φ c' ∅ = Em M τ φ c' ∅) (e2 : EmA L σ φ c (insert i P) = Em M τ φ c (insert i P))
    {l : List (Act V)} {k : List (Attack V)} (hk : ValidPlan M i c k) (h : Off L M i c l k) : pickA L σ φ c P i l = pickm M τ φ c P i k := by
  unfold pickA pickm
  by_cases e : k = []
  · rw [ite_eq_left e, ite_eq_left (h.nil.2 e), e2]
  · rw [ite_eq_right e, ite_eq_right fun h' => e (h.nil.1 h'), off_execA H (hr.good hh h0) hk h, SR03.exec_eq, SR03.exec_eq]
    exact SR03.execH_congr _ _ fun ω ho => e1 _ (hr.trans (SR03.run_reach _ _ _ hk ho)) ((SR03.run_card hh _ ω c hk ho).2 e)

theorem em_corr (H : Sure L M) (hh : HeirOK M) (h0 : Good c₀) {σ : MProfA V} {τ : MProfile V} (C : Corr L M c₀ σ τ)
    (fA : MFeasA L c₀ σ) (fM : MFeas M c₀ τ) (φ : Config V → ℝ) : ∀ c P, Reach M c₀ c → EmA L σ φ c P = Em M τ φ c P := by
  refine state_ind fun c P ih1 ih2 hr => ?_
  by_cases hd : c.active \ P = ∅
  · rw [EmA_done hd, Em_done hd]
  · rw [EmA_avg (fun i hi hiP => fA c (reach_up H hh h0 hr) P i hi hiP) hd, Em_avg hh (fun i hi hiP => fM c hr P i hi hiP) hd]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨hi, hiP⟩ := mem_sdiff.1 hi
    exact C c hr P i hi hiP _ _ fun l k _ hk h => pick_corr H hh h0 hr (fun c' g1 g2 => ih1 c' g2 ∅ g1) (ih2 i hi hiP hr) hk h

/-! ### Leaving out the labels, and writing labels -/

/-- The random choice without the labels. -/
noncomputable def LotA.down (m : LotA V) : Lot V := let _ := m.alg; ⟨pushAlg m.μ (List.map Prod.fst), push m.μ (List.map Prod.fst)⟩

omit [Fintype V] [DecidableEq V] in
theorem down_mean (m : LotA V) (g : List (Attack V) → ℝ) : m.down.mean g = m.mean fun l => g (l.map Prod.fst) := by
  let _ := m.alg
  exact push_mean m.μ (List.map Prod.fst) g

omit [Fintype V] [DecidableEq V] in
theorem down_int (m : LotA V) (g : List (Attack V) → ℝ) (h : m.Int fun l => g (l.map Prod.fst)) : m.down.Int g := by
  let _ := m.alg
  exact (push_int m.μ (List.map Prod.fst)).2 h

omit [Fintype V] [DecidableEq V] in
theorem down_ok {m : LotA V} {p : List (Act V) → Prop} {q : List (Attack V) → Prop} (h : m.Ok p) (e : ∀ l, p l → q (l.map Prod.fst)) : m.down.Ok q := by
  let _ := m.alg
  obtain ⟨h1, h2, h3⟩ := h
  have : IsProbabilityMeasure m.μ := h1
  refine ⟨push_ok _ _, ?_, push_ae _ _ (h3.mono fun l hl => e l hl)⟩
  refine (push_mset m.μ (List.map Prod.fst)).2 ?_
  have : (List.map Prod.fst ⁻¹' {l : List (Attack V) | l = []} : Set (List (Act V))) = {l | l = []} := by ext l; simp
  rw [this]; exact h2.nullMeasurableSet

open Classical in
/-- A way to write labels on a plan: admissible ones if the plan is possible. -/
noncomputable def wr (L : LModel V) (M : Model V) (c : Config V) (i : V) (k : List (Attack V)) : List (Act V) :=
  if h : ∃ l, VP L i c l ∧ Off L M i c l k then h.choose else k.map fun a => (a, i)

theorem wr_ok (H : Sure L M) (hc : Good c) {k : List (Attack V)} (hk : ValidPlan M i c k) : VP L i c (wr L M c i k) ∧ Off L M i c (wr L M c i k) k := by
  have h := off_up H k c hc hk
  unfold wr
  rw [dite_eq_left h]
  exact h.choose_spec

theorem wr_nil {k : List (Attack V)} : wr L M c i k = [] ↔ k = [] := by
  classical
  by_cases h : ∃ l, VP L i c l ∧ Off L M i c l k
  · unfold wr
    rw [dite_eq_left h]
    exact h.choose_spec.2.nil
  · unfold wr
    rw [dite_eq_right h]; simp

/-- The random choice with labels written on every plan. -/
noncomputable def upL (L : LModel V) (M : Model V) (c : Config V) (i : V) (m : Lot V) : LotA V := let _ := m.alg; ⟨pushAlg m.μ (wr L M c i), push m.μ (wr L M c i)⟩

theorem up_mean (m : Lot V) (g : List (Act V) → ℝ) : (upL L M c i m).mean g = m.mean fun k => g (wr L M c i k) := by
  let _ := m.alg
  exact push_mean m.μ (wr L M c i) g

theorem up_ok (H : Sure L M) (hc : Good c) {m : Lot V} (h : m.Ok (ValidPlan M i c)) : (upL L M c i m).Ok (VP L i c) := by
  let _ := m.alg
  obtain ⟨h1, h2, h3⟩ := h
  have : IsProbabilityMeasure m.μ := h1
  refine ⟨push_ok _ _, ?_, push_ae _ _ (h3.mono fun l hl => (wr_ok H hc hl).1)⟩
  refine (push_mset m.μ (wr L M c i)).2 ?_
  have : (wr L M c i ⁻¹' {l : List (Act V) | l = []} : Set (List (Attack V))) = {l | l = []} := by ext l; exact wr_nil
  rw [this]; exact h2.nullMeasurableSet

/-! ### Equilibria -/

theorem corr_down (H : Sure L M) (hh : HeirOK M) (h0 : Good c₀) {σ : MProfA V} (f : MFeasA L c₀ σ) : Corr L M c₀ σ fun c P i => (σ c P i).down := by
  intro c hr P j hj hjP gA gM e
  have hc := hr.good hh h0
  rw [down_mean]
  exact LotA.mean_congr (f c (reach_up H hh h0 hr) P j hj hjP) fun l hl => by
    obtain ⟨h1, h2⟩ := off_down H l c hc hl
    exact e l _ hl h1 h2

theorem feas_down (H : Sure L M) (hh : HeirOK M) (h0 : Good c₀) {σ : MProfA V} (f : MFeasA L c₀ σ) : MFeas M c₀ fun c P i => (σ c P i).down :=
  fun c hr P i hi hiP => down_ok (f c (reach_up H hh h0 hr) P i hi hiP) fun l hl => (off_down H l c (hr.good hh h0) hl).1

open Classical in
/-- `σ` with the strategy of `i` replaced by `τ`, labels written on it; where `τ` is not feasible (states that do not occur without labels), `i` waits. -/
noncomputable def putL (L : LModel V) (M : Model V) (σ : MProfA V) (i : V) (τ : MProfile V) : MProfA V := fun c P j =>
  if j = i then (if Good c ∧ (τ c P i).Ok (ValidPlan M i c) then upL L M c i (τ c P i) else LotA.sure []) else σ c P j

/-- **Mixed Markov perfect equilibria**: leaving out the labels of an equilibrium gives an equilibrium of the game with one heir. -/
theorem mix_sure (H : Sure L M) (hh : HeirOK M) (h0 : Good c₀) {σ : MProfA V} (h : IsMixMPEA L c₀ σ) : IsMixMPE M c₀ fun c P i => (σ c P i).down := by
  classical
  have fM := feas_down H hh h0 h.feasible
  have C := corr_down H hh h0 h.feasible
  have E := fun φ => em_corr H hh h0 C h.feasible fM φ
  refine ⟨fM, fun c hr P i hi hiP j => down_int _ _ ?_, fun i τ hτ ha c hr P hP hi hiP => ?_⟩
  · have ok := h.feasible c (reach_up H hh h0 hr) P i hi hiP
    have := h.integrable c (reach_up H hh h0 hr) P i hi hiP j
    let _ := (σ c P i).alg
    refine (this : Integrable _ (σ c P i).μ).congr (ok.2.2.mono fun l hl => ?_)
    obtain ⟨h1, h2⟩ := off_down H l c (hr.good hh h0) hl
    exact pick_corr H hh h0 hr (fun c' g1 _ => E _ c' ∅ g1) (E _ c _ hr) h1 h2
  · have f' : MFeasA L c₀ (putL L M σ i τ) := by
      intro c' hr' P' j hj hjP
      unfold putL
      split_ifs with e1 e2
      · subst e1; exact up_ok H e2.1 e2.2
      · exact LotA.sure_ok trivial
      · exact h.feasible c' hr' P' j hj hjP
    have C' : Corr L M c₀ (putL L M σ i τ) τ := by
      intro c' hr' P' j hj hjP gA gM e
      by_cases e1 : j = i
      · subst e1
        have ok := hτ c' hr' P' j hj hjP
        have hc := hr'.good hh h0
        have e2 : putL L M σ j τ c' P' j = upL L M c' j (τ c' P' j) := by unfold putL; rw [ite_eq_left rfl, ite_eq_left ⟨hc, ok⟩]
        rw [e2, up_mean]
        exact Lot.mean_congr ok fun k hk => e _ _ (wr_ok H hc hk).1 hk (wr_ok H hc hk).2
      · have e2 : putL L M σ i τ c' P' j = σ c' P' j := by unfold putL; rw [ite_eq_right e1]
        rw [e2, ha c' P' j e1]
        exact C c' hr' P' j hj hjP gA gM e
    have := h.opt i _ f' (fun c P j hj => by unfold putL; rw [ite_eq_right hj]) c (reach_up H hh h0 hr) P hP hi hiP
    unfold mpay
    rwa [em_corr H hh h0 C' f' hτ _ c P hr, E _ c P hr] at this

/-- A pure profile has the same values in both formulations of the game with one heir. -/
theorem em_pure (hh : HeirOK M) {s : Profile V} (fs : Feasible M c₀ s) (φ : Config V → ℝ) : ∀ c P, Reach M c₀ c → Em M (fun c P i => Lot.sure (s c P i)) φ c P = E M s φ c P := by
  refine state_ind fun c P ih1 ih2 hr => ?_
  by_cases hd : c.active \ P = ∅
  · rw [Em_done hd, E_done hd]
  · rw [Em_avg hh (fun i hi hiP => Lot.sure_ok (fs c hr P i hi hiP)) hd, E_avg hh (fun i hi hiP => fs c hr P i hi hiP) hd]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨hi, hiP⟩ := mem_sdiff.1 hi
    have hk := fs c hr P i hi hiP
    rw [Lot.sure_mean]
    unfold pickm pick
    by_cases e : s c P i = []
    · rw [ite_eq_left e, ite_eq_left e]; exact ih2 i hi hiP hr
    · rw [ite_eq_right e, ite_eq_right e, SR03.exec_eq, SR03.exec_eq]
      exact SR03.execH_congr _ _ fun ω ho => ih1 _ ((SR03.run_card hh _ ω c hk ho).2 e) ∅ (hr.trans (SR03.run_reach _ _ _ hk ho))

theorem pur_feas {s : ProfA V} (f : FeasA L c₀ s) : MFeasA L c₀ (pur s) := fun c hr P i hi hiP => LotA.sure_ok (f c hr P i hi hiP)

/-- **Pure Markov perfect equilibria**: leaving out the labels of an equilibrium gives an equilibrium of the game with one heir. -/
theorem mpe_sure (H : Sure L M) (hh : HeirOK M) (h0 : Good c₀) {s : ProfA V} (h : IsMPEA L c₀ s) : IsMPE M c₀ fun c P i => (s c P i).map Prod.fst := by
  classical
  have fM : Feasible M c₀ fun c P i => (s c P i).map Prod.fst := fun c hr P i hi hiP =>
    (off_down H _ c (hr.good hh h0) (h.feasible c (reach_up H hh h0 hr) P i hi hiP)).1
  -- the value of a pure profile with labels, and of one without, when both choose the same attacks
  have E : ∀ {s : ProfA V} {k : Profile V}, FeasA L c₀ s → Feasible M c₀ k → (∀ c, Reach M c₀ c → ∀ P i, i ∈ c.active → i ∉ P → Off L M i c (s c P i) (k c P i)) →
      ∀ φ c P, Reach M c₀ c → EmA L (pur s) φ c P = E M k φ c P := by
    intro s k f1 f2 e φ c P hr
    rw [← em_pure hh f2 φ c P hr]
    refine em_corr H hh h0 (fun c hr P j hj hjP gA gM g => ?_) (pur_feas f1) (fun c hr P i hi hiP => Lot.sure_ok (f2 c hr P i hi hiP)) φ c P hr
    show (LotA.sure (s c P j)).mean gA = _
    rw [LotA.sure_mean, Lot.sure_mean]
    exact g _ _ (f1 c (reach_up H hh h0 hr) P j hj hjP) (f2 c hr P j hj hjP) (e c hr P j hj hjP)
  have o1 : ∀ c, Reach M c₀ c → ∀ P i, i ∈ c.active → i ∉ P → Off L M i c (s c P i) ((s c P i).map Prod.fst) := fun c hr P i hi hiP =>
    (off_down H _ c (hr.good hh h0) (h.feasible c (reach_up H hh h0 hr) P i hi hiP)).2
  refine ⟨fM, fun i k hk ha c hr P hP hi hiP => ?_⟩
  let s' : ProfA V := fun c P j => if j = i then (if Good c ∧ ValidPlan M i c (k c P i) then wr L M c i (k c P i) else []) else s c P j
  have f' : FeasA L c₀ s' := by
    intro c' hr' P' j hj hjP
    show VP L j c' (if j = i then _ else _)
    split_ifs with e1 e2
    · subst e1; exact (wr_ok H e2.1 e2.2).1
    · exact trivial
    · exact h.feasible c' hr' P' j hj hjP
  have o2 : ∀ c, Reach M c₀ c → ∀ P j, j ∈ c.active → j ∉ P → Off L M j c (s' c P j) (k c P j) := by
    intro c' hr' P' j hj hjP
    show Off L M j c' (if j = i then _ else _) _
    by_cases e1 : j = i
    · subst e1
      have hc := hr'.good hh h0
      have hv := hk c' hr' P' j hj hjP
      rw [ite_eq_left rfl, ite_eq_left ⟨hc, hv⟩]
      exact (wr_ok H hc hv).2
    · rw [ite_eq_right e1, ha c' P' j e1]
      exact o1 c' hr' P' j hj hjP
  have := h.opt i s' f' (fun c P j hj => by show (if j = i then _ else _) = _; rw [ite_eq_right hj]) c (reach_up H hh h0 hr) P hP hi hiP
  unfold payoff
  rwa [E f' hk o2 _ c P hr, E h.feasible fM o1 _ c P hr] at this

/-- **From the game with one heir to every version with labels**: if the first has no equilibrium of any of the three kinds, neither has the second. -/
theorem none_sure (H : Sure L M) (hh : HeirOK M) (hL : Lott L) (hf : ∀ x, 0 < x → 0 < M.f x) (h0 : Good c₀)
    (h : (¬ ∃ σ, SR03.IsSPE M (c₀, ∅) σ) ∧ (¬ ∃ σ, IsMixMPE M c₀ σ) ∧ ¬ ∃ s, IsMPE M c₀ s) :
    (¬ ∃ σ, SR06.IsSPE L (c₀, ∅) σ) ∧ (¬ ∃ σ, IsMixMPEA L c₀ σ) ∧ ¬ ∃ s, IsMPEA L c₀ s :=
  ⟨fun k => h.1 (spe_sure H hh hL hf h0 k), fun ⟨_, k⟩ => h.2.1 ⟨_, mix_sure H hh h0 k⟩, fun ⟨_, k⟩ => h.2.2 ⟨_, mpe_sure H hh h0 k⟩⟩

end SP01
