/- SR03MA: mixed Markov strategies and Markov perfect equilibrium in mixed strategies. -/
import SR01Equil
import Mathlib.MeasureTheory.Integral.Bochner.Set

open Finset MeasureTheory

namespace SR03.Mix

open SR01

variable {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c c₀ : Config V}

/-- A random choice of a plan: a measure on the set of all plans, for any σ-algebra. -/
structure Lot (V : Type) where
  alg : MeasurableSpace (List (Attack V))
  μ : @Measure (List (Attack V)) alg

/-- Expected value of `g` under a random choice. -/
noncomputable def Lot.mean (m : Lot V) (g : List (Attack V) → ℝ) : ℝ :=
  let _ := m.alg; ∫ l, g l ∂m.μ

/-- `m` is a probability, "peace" is an event, and almost every plan drawn has the property `p`. -/
def Lot.Ok (m : Lot V) (p : List (Attack V) → Prop) : Prop :=
  let _ := m.alg; IsProbabilityMeasure m.μ ∧ MeasurableSet {l : List (Attack V) | l = []} ∧ ∀ᵐ l ∂m.μ, p l

/-- `g` has an expected value under `m`. -/
def Lot.Int (m : Lot V) (g : List (Attack V) → ℝ) : Prop := let _ := m.alg; Integrable g m.μ

/-- The sure choice of `l`. -/
noncomputable def Lot.sure (l : List (Attack V)) : Lot V := ⟨⊤, @Measure.dirac _ ⊤ l⟩

omit [Fintype V] [DecidableEq V] in
theorem Lot.sure_ok {l : List (Attack V)} {p : List (Attack V) → Prop} (h : p l) : (Lot.sure l).Ok p := by
  let _ : MeasurableSpace (List (Attack V)) := ⊤
  refine ⟨Measure.dirac.isProbabilityMeasure, trivial, ?_⟩
  show ∀ᵐ l' ∂(Measure.dirac l), p l'
  rw [ae_dirac_eq]; exact h

omit [Fintype V] [DecidableEq V] in
theorem Lot.sure_mean (l : List (Attack V)) (g : List (Attack V) → ℝ) : (Lot.sure l).mean g = g l := by
  let _ : MeasurableSpace (List (Attack V)) := ⊤
  have : MeasurableSingletonClass (List (Attack V)) := ⟨fun _ => trivial⟩
  show ∫ l', g l' ∂(Measure.dirac l) = g l
  exact integral_dirac g l

omit [Fintype V] [DecidableEq V] in
theorem Lot.mean_congr {m : Lot V} {p : List (Attack V) → Prop} (h : m.Ok p) {g g' : List (Attack V) → ℝ}
    (e : ∀ l, p l → g l = g' l) : m.mean g = m.mean g' := by
  let _ := m.alg
  exact integral_congr_ae (h.2.2.mono fun l hl => e l hl)

/-- **Consequences of an optimal random choice** among the plans with property `p`: `g l j` is the payoff
of `j` from plan `l`, and `d j` the expected payoffs. -/
theorem Lot.opt {m : Lot V} {p : List (Attack V) → Prop} (h : m.Ok p) {g : List (Attack V) → V → ℝ}
    {d : V → ℝ} (hd : ∀ j, d j = m.mean fun l => g l j) (hint : ∀ j, m.Int fun l => g l j) {i : V}
    (hopt : ∀ l, p l → g l i ≤ d i) :
    (∃ l, p l ∧ g l i = d i) ∧
    (∀ j k, (∀ l, p l → g l j = k) → d j = k) ∧
    ∀ b : V → ℝ, (∀ l, l ≠ [] → p l → g l i = d i → ∀ j, g l j = b j) →
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (∀ j, d j = t * b j + (1 - t) * g [] j) ∧ (0 < t → d i = b i) ∧
        (t < 1 → d i = g [] i) := by
  let _ := m.alg
  obtain ⟨h1, h2, h3⟩ := h
  have : IsProbabilityMeasure m.μ := h1
  have hae : ∀ᵐ l ∂m.μ, p l ∧ g l i = d i := by
    have e : ∫ l, (d i - g l i) ∂m.μ = 0 := by
      rw [integral_sub (integrable_const _) (hint i), integral_const, hd i]
      simp [Lot.mean]
    have nn : 0 ≤ᵐ[m.μ] fun l => d i - g l i := h3.mono fun l hl => sub_nonneg.2 (hopt l hl)
    have := (integral_eq_zero_iff_of_nonneg_ae nn ((integrable_const _).sub (hint i))).1 e
    filter_upwards [h3, this] with l hl h0
    exact ⟨hl, by have : d i - g l i = 0 := h0; linarith⟩
  refine ⟨hae.exists, fun j k hk => ?_, fun b hb => ?_⟩
  · rw [hd j]
    show ∫ l, g l j ∂m.μ = k
    rw [integral_congr_ae (h3.mono fun l hl => hk l hl), integral_const]; simp
  · set N : Set (List (Attack V)) := {l | l = []} with hN
    have hs0 : 0 ≤ m.μ.real N := measureReal_nonneg
    have hs1 : m.μ.real N ≤ 1 := measureReal_le_one
    refine ⟨1 - m.μ.real N, by linarith, by linarith, fun j => ?_, fun h => ?_, fun h => ?_⟩
    · rw [hd j]
      show ∫ l, g l j ∂m.μ = _
      have e : (fun l => g l j) =ᵐ[m.μ] fun l => b j + N.indicator (fun _ => g [] j - b j) l := by
        filter_upwards [hae] with l hl
        by_cases h0 : l = []
        · subst h0; simp [hN]
        · have : l ∉ N := h0
          rw [Set.indicator_of_notMem this, add_zero]; exact hb l h0 hl.1 hl.2 j
      rw [integral_congr_ae e, integral_add (integrable_const _) ((integrable_const _).indicator h2),
        integral_const, integral_indicator_const _ h2]
      simp; ring
    · have hne : ¬ ∀ᵐ l ∂m.μ, l ∈ N := fun hN' => by
        have : m.μ N = 1 := (prob_compl_eq_zero_iff h2).1 hN'
        have : m.μ.real N = 1 := by simp [Measure.real, this]
        linarith
      have : ∃ᶠ l in ae m.μ, l ∉ N := by rwa [Filter.not_eventually] at hne
      obtain ⟨l, h4, h5, h6⟩ := (this.and_eventually hae).exists
      rw [← h6]; exact hb l h4 h5 h6 i
    · have hne : ¬ ∀ᵐ l ∂m.μ, l ∉ N := fun hN' => by
        have : m.μ N = 0 := measure_eq_zero_iff_ae_notMem.2 hN'
        have : m.μ.real N = 0 := by simp [Measure.real, this]
        linarith
      have : ∃ᶠ l in ae m.μ, l ∈ N := by
        rw [Filter.not_eventually] at hne
        exact hne.mono fun l hl => not_not.1 hl
      obtain ⟨l, h4, -, h6⟩ := (this.and_eventually hae).exists
      have : l = [] := h4
      subst this; exact h6.symm

/-- A mixed Markov strategy profile: at every state the ruler who is asked draws a plan. -/
abbrev MProfile (V : Type) := Config V → Finset V → V → Lot V

/-- Expected final value of `φ` under a mixed profile. -/
noncomputable def Em (M : Model V) (σ : MProfile V) (φ : Config V → ℝ) : Config V → Finset V → ℝ
  | c, P =>
    if c.active \ P = ∅ then φ c
    else (∑ i ∈ (c.active \ P).attach, (σ c P i.1).mean fun l =>
      if l = [] then Em M σ φ c (insert i.1 P)
      else exec M (fun c' => if h : c'.active.card < c.active.card then Em M σ φ c' ∅ else φ c')
        i.1 l c) / ((c.active \ P).card : ℝ)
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

/-- Value of plan `l` of ruler `i` at `(c, P)`. -/
noncomputable def pickm (M : Model V) (σ : MProfile V) (φ : Config V → ℝ) (c : Config V)
    (P : Finset V) (i : V) (l : List (Attack V)) : ℝ :=
  if l = [] then Em M σ φ c (insert i P) else exec M (fun c' => Em M σ φ c' ∅) i l c

/-- Almost every plan drawn is possible, at every state of the game started at `c₀`. -/
def MFeas (M : Model V) (c₀ : Config V) (σ : MProfile V) : Prop :=
  ∀ c, Reach M c₀ c → ∀ P i, i ∈ c.active → i ∉ P → (σ c P i).Ok (ValidPlan M i c)

/-- Expected final resources of ruler `i`. -/
noncomputable def mpay (M : Model V) (σ : MProfile V) (i : V) (c : Config V) (P : Finset V) : ℝ :=
  Em M σ (fun c' => c'.res i) c P

/-- **Markov perfect equilibrium in mixed strategies** of the game started at `c₀`: all expected payoffs
exist, and at every state no ruler gains by changing his own mixed strategy, at any number of states. -/
structure IsMixMPE (M : Model V) (c₀ : Config V) (σ : MProfile V) : Prop where
  feasible : MFeas M c₀ σ
  integrable : ∀ c, Reach M c₀ c → ∀ P i, i ∈ c.active → i ∉ P → ∀ j,
    (σ c P i).Int (pickm M σ (fun c' => c'.res j) c P i)
  opt : ∀ i σ', MFeas M c₀ σ' → (∀ c P j, j ≠ i → σ' c P j = σ c P j) →
    ∀ c, Reach M c₀ c → ∀ P, P ⊆ c.active → i ∈ c.active → i ∉ P →
      mpay M σ' i c P ≤ mpay M σ i c P

theorem Em_done {σ : MProfile V} {φ : Config V → ℝ} {P : Finset V} (h : c.active \ P = ∅) :
    Em M σ φ c P = φ c := by
  rw [Em, ite_eq_left h]

theorem Em_avg (hh : HeirOK M) {σ : MProfile V} {φ : Config V → ℝ} {P : Finset V}
    (hv : ∀ i ∈ c.active, i ∉ P → (σ c P i).Ok (ValidPlan M i c)) (h : c.active \ P ≠ ∅) :
    Em M σ φ c P = (∑ i ∈ c.active \ P, (σ c P i).mean (pickm M σ φ c P i)) / ((c.active \ P).card : ℝ) := by
  rw [Em, ite_eq_right h, ← sum_attach (c.active \ P)]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have hi := mem_sdiff.1 i.2
  refine Lot.mean_congr (hv i.1 hi.1 hi.2) fun l hl => ?_
  unfold pickm
  by_cases hs : l = []
  · simp [hs]
  · rw [ite_eq_right hs, ite_eq_right hs]
    refine exec_congr hh (N := c.active.card) (fun c' hc' => ?_) _ c hl le_rfl (Or.inl hs)
    simp [hc']

/-- Two profiles that agree on a set of states closed under play have the same values there. -/
theorem Em_congr {σ σ' : MProfile V} (φ : Config V → ℝ) (Q : Config V → Finset V → Prop)
    (q1 : ∀ c P i, Q c P → Q c (insert i P)) (q2 : ∀ c P c', Q c P → c'.active.card < c.active.card → Q c' ∅)
    (q3 : ∀ c P, Q c P → ∀ i ∈ c.active, i ∉ P → σ c P i = σ' c P i) :
    ∀ c P, Q c P → Em M σ φ c P = Em M σ' φ c P := by
  have key : ∀ n k (c : Config V) P, c.active.card = n → (c.active \ P).card = k → Q c P →
      Em M σ φ c P = Em M σ' φ c P := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ihk =>
        intro c P hn hk hQ
        rw [Em, Em]
        split_ifs with h
        · rfl
        · congr 1
          refine sum_congr rfl fun i _ => ?_
          have hi := mem_sdiff.1 i.2
          rw [q3 c P hQ i.1 hi.1 hi.2]
          congr 1
          funext l
          split_ifs with h1
          · refine ihk _ ?_ c _ hn rfl (q1 c P i.1 hQ)
            rw [← hk]; apply card_lt_card
            rw [ssubset_iff_of_subset]
            · exact ⟨i.1, i.2, by simp⟩
            · intro x hx
              simp only [mem_sdiff, mem_insert, not_or] at hx ⊢
              exact ⟨hx.1, hx.2.2⟩
          · congr 1
            funext c'
            split_ifs with h2
            · exact ihn _ (hn ▸ h2) _ c' ∅ rfl rfl (q2 c P c' hQ h2)
            · rfl
  exact fun c P => key _ _ c P rfl rfl

open Classical in
/-- `σ` with the choice of `i` at `(c, P)` replaced by the plan `l`. -/
noncomputable def devm (σ : MProfile V) (c : Config V) (P : Finset V) (i : V) (l : List (Attack V)) :
    MProfile V := fun c' P' j => if c' = c ∧ P' = P ∧ j = i then Lot.sure l else σ c' P' j

/-- **No profitable plan.**  In equilibrium no plan gives the ruler who is asked more than his mixed choice. -/
theorem IsMixMPE.best (hh : HeirOK M) {σ : MProfile V} (h : IsMixMPE M c₀ σ) (hr : Reach M c₀ c)
    {P : Finset V} (hP : P ⊆ c.active) {i : V} (hi : i ∈ c.active) (hiP : i ∉ P) {l : List (Attack V)}
    (hl : ValidPlan M i c l) : pickm M σ (fun c' => c'.res i) c P i l
      ≤ (σ c P i).mean (pickm M σ (fun c' => c'.res i) c P i) := by
  classical
  set φ : Config V → ℝ := fun c' => c'.res i with hφ
  have hf : MFeas M c₀ (devm σ c P i l) := by
    intro c' hr' P' j hj hjP
    unfold devm
    split_ifs with e
    · obtain ⟨rfl, rfl, rfl⟩ := e; exact Lot.sure_ok hl
    · exact h.feasible c' hr' P' j hj hjP
  have hopt := h.opt i _ hf (fun c' P' j hj => by unfold devm; rw [ite_eq_right fun e => hj e.2.2]) c hr P hP hi hiP
  have hne : c.active \ P ≠ ∅ := ne_empty_iff_nonempty.2 ⟨i, mem_sdiff.2 ⟨hi, hiP⟩⟩
  have hcard : (0:ℝ) < ((c.active \ P).card : ℝ) := by
    exact_mod_cast card_pos.2 (ne_empty_iff_nonempty.1 hne)
  have low : ∀ c', c'.active.card < c.active.card → Em M (devm σ c P i l) φ c' ∅ = Em M σ φ c' ∅ := by
    refine fun c' hc' => Em_congr φ (fun c'' _ => c''.active.card < c.active.card) (fun _ _ _ h => h)
      (fun _ _ _ h h' => h'.trans h) (fun c'' P'' h'' j _ _ => ?_) c' ∅ hc'
    unfold devm; rw [ite_eq_right]; rintro ⟨rfl, -, -⟩; exact lt_irrefl _ h''
  have later : ∀ j ∈ c.active, j ∉ P → Em M (devm σ c P i l) φ c (insert j P) = Em M σ φ c (insert j P) := by
    intro j hj hjP
    refine Em_congr φ (fun c'' P'' => c''.active.card < c.active.card ∨ (c'' = c ∧ j ∈ P'')) ?_ ?_ ?_ c _
      (Or.inr ⟨rfl, mem_insert_self _ _⟩)
    · rintro c' P' k (h1 | ⟨h1, h2⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨h1, mem_insert_of_mem h2⟩
    · rintro c' P' c'' (h1 | ⟨h1, h2⟩) h3
      · exact Or.inl (h3.trans h1)
      · exact Or.inl (h1 ▸ h3)
    · rintro c' P' (h1 | ⟨h1, h2⟩) k _ _
      · unfold devm; rw [ite_eq_right]; rintro ⟨rfl, -, -⟩; exact lt_irrefl _ h1
      · unfold devm; rw [ite_eq_right]; rintro ⟨-, rfl, -⟩; exact hjP h2
  have pk : ∀ j ∈ c.active, j ∉ P → ∀ l', ValidPlan M j c l' →
      pickm M (devm σ c P i l) φ c P j l' = pickm M σ φ c P j l' := by
    intro j hj hjP l' hl'
    unfold pickm
    split_ifs with h1
    · exact later j hj hjP
    · exact exec_congr hh (N := c.active.card) low l' c hl' le_rfl (Or.inl h1)
  unfold mpay at hopt
  rw [Em_avg hh (fun j hj hjP => hf c hr P j hj hjP) hne, Em_avg hh (fun j hj hjP => h.feasible c hr P j hj hjP) hne,
    div_le_div_iff_of_pos_right hcard, ← add_sum_erase _ _ (mem_sdiff.2 ⟨hi, hiP⟩),
    ← add_sum_erase _ _ (mem_sdiff.2 ⟨hi, hiP⟩)] at hopt
  have hrest : ∑ j ∈ (c.active \ P).erase i, ((devm σ c P i l) c P j).mean (pickm M (devm σ c P i l) φ c P j)
      = ∑ j ∈ (c.active \ P).erase i, (σ c P j).mean (pickm M σ φ c P j) := by
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨hji, hj⟩ := mem_erase.1 hj
    obtain ⟨hj1, hj2⟩ := mem_sdiff.1 hj
    have e : (devm σ c P i l) c P j = σ c P j := by unfold devm; rw [ite_eq_right fun e => hji e.2.2]
    rw [e]
    exact Lot.mean_congr (h.feasible c hr P j hj1 hj2) fun l' hl' => pk j hj1 hj2 l' hl'
  have hself : (devm σ c P i l) c P i = Lot.sure l := by unfold devm; simp
  rw [hrest, hself, Lot.sure_mean, pk i hi hiP l hl] at hopt
  linarith

/-- What the proofs use: at every state of the game started at `c₀` the mixed choices are possible, all
payoffs exist, and no single plan is better. -/
structure OneM (M : Model V) (c₀ : Config V) (σ : MProfile V) : Prop where
  feasible : MFeas M c₀ σ
  integrable : ∀ c, Reach M c₀ c → ∀ P i, i ∈ c.active → i ∉ P → ∀ j,
    (σ c P i).Int (pickm M σ (fun c' => c'.res j) c P i)
  best : ∀ c, Reach M c₀ c → ∀ P ⊆ c.active, ∀ i ∈ c.active, i ∉ P → ∀ l, ValidPlan M i c l →
    pickm M σ (fun c' => c'.res i) c P i l ≤ (σ c P i).mean (pickm M σ (fun c' => c'.res i) c P i)

theorem IsMixMPE.one (hh : HeirOK M) {σ : MProfile V} (h : IsMixMPE M c₀ σ) : OneM M c₀ σ :=
  ⟨h.feasible, h.integrable, fun _ hr _ hP _ hi hiP _ hl => h.best hh hr hP hi hiP hl⟩

end SR03.Mix
