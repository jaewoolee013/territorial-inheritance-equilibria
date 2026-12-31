/- SR06A: the game with other rules for the land of a totally defeated attacker.

An attack carries a label (a name written down by the attacker; a rule may ignore it).  After a total defeat nature draws the heir among
the attacked rulers with the probabilities `lot`.  A deterministic rule is the case of probabilities 0 and 1; the proportional lottery and
"the largest stake inherits, ties are decided by the attacker's label" are other cases.  Everything else is as in `SR01`. -/
import SR03W

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SR06

open SR01 SR03

variable {V : Type} [Fintype V] [DecidableEq V]

/-- An attack with a label. -/
abbrev Act (V : Type) := Attack V × V

/-- What happens to an attack: the fronts won, and who owns the attacker's land afterwards. -/
abbrev Out (V : Type) := Finset V × V

/-- Map, contest function, labels that may be written on an attack, and the probabilities of the heirs after a total defeat. -/
structure LModel (V : Type) where
  G : SimpleGraph V
  f : ℝ → ℝ
  tag : Config V → V → Attack V → V → Prop
  lot : Config V → V → Act V → V → ℝ

/-- The map after the outcome `o` of the attack `a` of `i`. -/
def aft (c : Config V) (i : V) (a : Attack V) (o : Out V) : Config V where
  owner v := if c.owner v ∈ o.1 then i else if o.1 = ∅ ∧ c.owner v = i then o.2 else c.owner v
  res j := if j = i then ∑ k ∈ o.1, (a.stake k + c.res k)
    else if j ∈ o.1 then 0
    else if j ∈ a.targets then c.res j + a.stake j else c.res j

/-- The possible outcomes: an attacker who wins some front keeps his land, otherwise one of the attacked rulers gets it. -/
def outs (i : V) (a : Attack V) : Finset (Out V) :=
  univ.filter fun o => o.1 ⊆ a.targets ∧ if o.1 = ∅ then o.2 ∈ a.targets else o.2 = i

/-- The old model with the heir `h` whenever `h` was attacked. -/
noncomputable def LModel.at (L : LModel V) (h : V) : Model V where
  G := L.G
  f := L.f
  heir _ i a := if h ∈ a.targets then h else if H : a.targets.Nonempty then H.choose else i
  allow _ _ _ := True

/-- Probability of the outcome `o`: the fronts are independent, the heir is drawn by `lot`. -/
noncomputable def pro (L : LModel V) (c : Config V) (i : V) (b : Act V) (o : Out V) : ℝ :=
  prob (L.at i) c b.1 o.1 * if o.1 = ∅ then L.lot c i b o.2 else 1

/-- The outcome in which all fronts are won. -/
def full (i : V) (a : Attack V) : Out V := (a.targets, i)

variable {L : LModel V} {c c₀ : Config V} {i j h : V} {P W : Finset V} {a : Attack V} {t : V} {o : Out V}

theorem at_heir (h : V) : HeirOK (L.at h) := by
  intro c i a hn
  show (if h ∈ a.targets then h else if H : a.targets.Nonempty then H.choose else i) ∈ a.targets
  split_ifs with h1
  · exact h1
  · exact hn.choose_spec

theorem mem_outs : o ∈ outs i a ↔ o.1 ⊆ a.targets ∧ if o.1 = ∅ then o.2 ∈ a.targets else o.2 = i := by simp [outs]

theorem outs_sub (ho : o ∈ outs i a) : o.1 ⊆ a.targets := (mem_outs.1 ho).1

theorem outs_lose (h : t ∈ a.targets) : ((∅, t) : Out V) ∈ outs i a := mem_outs.2 ⟨empty_subset _, by simpa using h⟩

theorem outs_win (h : W ⊆ a.targets) (hW : W ≠ ∅) : ((W, i) : Out V) ∈ outs i a := mem_outs.2 ⟨h, by simp [hW]⟩

theorem full_mem (h : a.targets.Nonempty) : full i a ∈ outs i a := outs_win subset_rfl h.ne_empty

/-- The new map is a map of the old model. -/
theorem aft_eq (ho : o ∈ outs i a) : aft c i a o = after (L.at o.2) c i a o.1 := by
  obtain ⟨h1, h2⟩ := mem_outs.1 ho
  refine Config.ext (funext fun v => ?_) rfl
  show (if c.owner v ∈ o.1 then i else if o.1 = ∅ ∧ c.owner v = i then o.2 else c.owner v) = _
  show _ = (if c.owner v ∈ o.1 then i else if o.1 = ∅ ∧ c.owner v = i then (L.at o.2).heir c i a else c.owner v)
  by_cases e : o.1 = ∅
  · rw [ite_eq_left e] at h2
    have : (L.at o.2).heir c i a = o.2 := ite_eq_left h2
    rw [this]
  · simp [e]

/-- Sums over outcomes: total defeat with an heir, or a nonempty set of won fronts. -/
theorem sum_outs {R : Type} [AddCommMonoid R] (F : Out V → R) :
    ∑ o ∈ outs i a, F o = ∑ h ∈ a.targets, F (∅, h) + ∑ W ∈ a.targets.powerset.erase ∅, F (W, i) := by
  have e : outs i a = (a.targets.image fun h => ((∅, h) : Out V)) ∪ ((a.targets.powerset.erase ∅).image fun W => ((W, i) : Out V)) := by
    ext ⟨W, h⟩
    simp only [mem_outs, mem_union, mem_image, mem_erase, mem_powerset, Prod.mk.injEq]
    by_cases hW : W = ∅
    · subst hW; simp
    · simp only [hW, ite_false]
      constructor
      · rintro ⟨h1, h2⟩; exact Or.inr ⟨W, ⟨hW, h1⟩, rfl, h2.symm⟩
      · rintro (⟨x, -, h1, -⟩ | ⟨W', ⟨-, h1⟩, rfl, rfl⟩)
        · exact absurd h1.symm hW
        · exact ⟨h1, rfl⟩
  rw [e, sum_union, sum_image, sum_image]
  · intro x _ y _ h; exact (Prod.mk.inj h).1
  · intro x _ y _ h; exact (Prod.mk.inj h).2
  · rw [disjoint_left]
    intro o h1 h2
    obtain ⟨x, -, rfl⟩ := mem_image.1 h1
    obtain ⟨W, hW, e⟩ := mem_image.1 h2
    exact (mem_erase.1 hW).1 (Prod.mk.inj e).1

/-- The numbers `lot` are probabilities on the attacked rulers. -/
structure Lott (L : LModel V) : Prop where
  nn : ∀ c i a t h, a.Valid L.G c i → L.tag c i a t → h ∈ a.targets → 0 ≤ L.lot c i (a, t) h
  one : ∀ c i a t, a.Valid L.G c i → L.tag c i a t → ∑ h ∈ a.targets, L.lot c i (a, t) h = 1

theorem pro_nn (hL : Lott L) (hf : ∀ x, 0 < x → 0 < L.f x) (hc : Good c) (hv : a.Valid L.G c i) (ht : L.tag c i a t) (ho : o ∈ outs i a) :
    0 ≤ pro L c i (a, t) o := by
  have h1 := (prob_pos (M := L.at i) hf hc hv (outs_sub ho)).le
  refine mul_nonneg h1 ?_
  split_ifs with e
  · have := (mem_outs.1 ho).2; rw [ite_eq_left e] at this
    exact hL.nn _ _ _ _ _ hv ht this
  · exact zero_le_one

theorem pro_sum (hL : Lott L) (hv : a.Valid L.G c i) (ht : L.tag c i a t) : ∑ o ∈ outs i a, pro L c i (a, t) o = 1 := by
  rw [sum_outs]
  have e1 : ∑ h ∈ a.targets, pro L c i (a, t) (∅, h) = prob (L.at i) c a ∅ := by
    unfold pro; simp only [ite_true]; rw [← mul_sum, hL.one _ _ _ _ hv ht, mul_one]
  have e2 : ∑ W ∈ a.targets.powerset.erase ∅, pro L c i (a, t) (W, i) = ∑ W ∈ a.targets.powerset.erase ∅, prob (L.at i) c a W :=
    sum_congr rfl fun W hW => by unfold pro; simp [(mem_erase.1 hW).1]
  rw [e1, e2, add_sum_erase _ _ (empty_mem_powerset _), prob_sum]

theorem card_aft_lt (hv : a.Valid L.G c i) (ho : o ∈ outs i a) : (aft c i a o).active.card < c.active.card := by
  rw [aft_eq (L := L) ho]; exact card_after_lt (at_heir _) hv (outs_sub ho)

theorem good_aft (hc : Good c) (hv : a.Valid L.G c i) (ho : o ∈ outs i a) : Good (aft c i a o) := by
  rw [aft_eq (L := L) ho]; exact hc.after (at_heir _) hv (outs_sub ho)

theorem total_aft (hv : a.Valid L.G c i) (ho : o ∈ outs i a) : ∑ j, (aft c i a o).res j = ∑ j, c.res j :=
  total_after (M := L.at i) hv (outs_sub ho)

/-! ### Plans, histories, payoffs, subgame perfection -/

/-- A plan: attacks with labels, the next one only after a complete victory. -/
def VP (L : LModel V) (i : V) : Config V → List (Act V) → Prop
  | _, [] => True
  | c, b :: l => b.1.Valid L.G c i ∧ L.tag c i b.1 b.2 ∧ VP L i (aft c i b.1 (full i b.1)) l

/-- One move: who was asked, his plan (the empty plan is peace), and the outcome of every attack carried out. -/
structure EvR (V : Type) where
  who : V
  plan : List (Act V)
  won : List (Out V)

def run (i : V) : List (Act V) → List (Out V) → Config V → Config V
  | b :: l, o :: ω, c => if o = full i b.1 then run i l ω (aft c i b.1 o) else aft c i b.1 o
  | _, _, c => c

/-- `ω` is a possible outcome of the plan: it stops at the first attack in which some front is lost. -/
def Outc (i : V) : List (Act V) → List (Out V) → Prop
  | [], ω => ω = []
  | _ :: _, [] => False
  | b :: l, o :: ω => o ∈ outs i b.1 ∧ if o = full i b.1 then Outc i l ω else ω = []

def nxt (z : Config V × Finset V) (e : EvR V) : Config V × Finset V :=
  if e.plan = [] then (z.1, insert e.who z.2) else (run e.who e.plan e.won z.1, ∅)

def OkE (L : LModel V) (z : Config V × Finset V) (e : EvR V) : Prop :=
  e.who ∈ z.1.active ∧ e.who ∉ z.2 ∧ VP L e.who z.1 e.plan ∧ Outc e.who e.plan e.won

def cur (z : Config V × Finset V) : List (EvR V) → Config V × Finset V
  | [] => z
  | e :: h => cur (nxt z e) h

def Legal (L : LModel V) (z : Config V × Finset V) : List (EvR V) → Prop
  | [] => True
  | e :: h => OkE L z e ∧ Legal L (nxt z e) h

/-- A pure strategy profile with memory. -/
abbrev HP (V : Type) := List (EvR V) → V → List (Act V)

def shift (e : EvR V) (σ : HP V) : HP V := fun h => σ (e :: h)

def shifts (h : List (EvR V)) (σ : HP V) : HP V := fun h' => σ (h ++ h')

noncomputable def execH (L : LModel V) (i : V) : List (Act V) → Config V → (List (Out V) → ℝ) → ℝ
  | [], _, F => F []
  | b :: l, c, F => ∑ o ∈ outs i b.1, pro L c i b o *
      (if o = full i b.1 then execH L i l (aft c i b.1 o) (fun ω => F (o :: ω)) else F [o])

/-- Expected final value of `φ` from the state `(c, P)` under a profile with memory. -/
noncomputable def EH (L : LModel V) (φ : Config V → ℝ) : Config V → Finset V → HP V → ℝ
  | c, P, σ =>
    if c.active \ P = ∅ then φ c
    else (∑ i ∈ (c.active \ P).attach,
      if σ [] i.1 = [] then EH L φ c (insert i.1 P) (shift ⟨i.1, [], []⟩ σ)
      else execH L i.1 (σ [] i.1) c (fun ω => if h : (run i.1 (σ [] i.1) ω c).active.card < c.active.card then
        EH L φ (run i.1 (σ [] i.1) ω c) ∅ (shift ⟨i.1, σ [] i.1, ω⟩ σ) else φ c)) / ((c.active \ P).card : ℝ)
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

def FeasH (L : LModel V) (z : Config V × Finset V) (σ : HP V) : Prop :=
  ∀ h, Legal L z h → ∀ i ∈ (cur z h).1.active, i ∉ (cur z h).2 → VP L i (cur z h).1 (σ h i)

/-- **Subgame perfect equilibrium in pure strategies with memory** in the game with the rule `L`. -/
structure IsSPE (L : LModel V) (z : Config V × Finset V) (σ : HP V) : Prop where
  feasible : FeasH L z σ
  opt : ∀ i τ, FeasH L z τ → (∀ h j, j ≠ i → τ h j = σ h j) → ∀ h, Legal L z h →
    EH L (fun c => c.res i) (cur z h).1 (cur z h).2 (shifts h τ) ≤
      EH L (fun c => c.res i) (cur z h).1 (cur z h).2 (shifts h σ)

/-! ### Outcomes of plans -/

theorem run_card : ∀ (l : List (Act V)) (ω : List (Out V)) (c : Config V), VP L i c l →
    Outc i l ω → (run i l ω c).active.card ≤ c.active.card ∧ (l ≠ [] → (run i l ω c).active.card < c.active.card)
  | [], _, c, _, _ => ⟨le_rfl, fun h => absurd rfl h⟩
  | _ :: _, [], _, _, h => h.elim
  | b :: l, o :: ω, c, hv, ho => by
      have h1 := card_aft_lt hv.1 ho.1
      have ho2 := ho.2
      have key : (run i (b :: l) (o :: ω) c).active.card < c.active.card := by
        simp only [run]
        split_ifs with e
        · rw [ite_eq_left e] at ho2
          subst e
          exact lt_of_le_of_lt (run_card l ω _ hv.2.2 ho2).1 h1
        · exact h1
      exact ⟨key.le, fun _ => key⟩

theorem run_good : ∀ (l : List (Act V)) (ω : List (Out V)) (c : Config V), Good c → VP L i c l →
    Outc i l ω → Good (run i l ω c)
  | [], _, c, hc, _, _ => hc
  | _ :: _, [], _, _, _, h => h.elim
  | b :: l, o :: ω, c, hc, hv, ho => by
      have ho2 := ho.2
      simp only [run]
      split_ifs with e
      · rw [ite_eq_left e] at ho2
        subst e
        exact run_good l ω _ (good_aft hc hv.1 ho.1) hv.2.2 ho2
      · exact good_aft hc hv.1 ho.1

theorem execH_congr : ∀ (l : List (Act V)) (c : Config V) {F F' : List (Out V) → ℝ},
    (∀ ω, Outc i l ω → F ω = F' ω) → execH L i l c F = execH L i l c F'
  | [], _, _, _, h => h [] rfl
  | b :: l, c, F, F', h => by
      simp only [execH]
      refine sum_congr rfl fun o ho' => ?_
      congr 1
      split_ifs with e
      · exact execH_congr l _ fun ω ho => h (o :: ω) ⟨ho', by rw [ite_eq_left e]; exact ho⟩
      · exact h [o] ⟨ho', by rw [ite_eq_right e]⟩

theorem execH_mono (hL : Lott L) (hf : ∀ x, 0 < x → 0 < L.f x) : ∀ (l : List (Act V)) (c : Config V)
    {F F' : List (Out V) → ℝ}, Good c → VP L i c l → (∀ ω, Outc i l ω → F ω ≤ F' ω) →
    execH L i l c F ≤ execH L i l c F'
  | [], _, _, _, _, _, h => h [] rfl
  | b :: l, c, F, F', hc, hv, h => by
      simp only [execH]
      refine sum_le_sum fun o ho' => ?_
      refine mul_le_mul_of_nonneg_left ?_ (pro_nn hL hf hc hv.1 hv.2.1 ho')
      split_ifs with e
      · subst e
        exact execH_mono hL hf l _ (good_aft hc hv.1 ho') hv.2.2 fun ω ho => h _ ⟨ho', by rw [ite_eq_left rfl]; exact ho⟩
      · exact h [o] ⟨ho', by rw [ite_eq_right e]⟩

/-! ### One step -/

noncomputable def pickH (L : LModel V) (φ : Config V → ℝ) (c : Config V) (P : Finset V) (i : V) (l : List (Act V))
    (τ : List (Out V) → HP V) : ℝ :=
  if l = [] then EH L φ c (insert i P) (τ []) else execH L i l c (fun ω => EH L φ (run i l ω c) ∅ (τ ω))

theorem EH_done {φ : Config V → ℝ} {σ : HP V} (h : c.active \ P = ∅) : EH L φ c P σ = φ c := by
  rw [EH, ite_eq_left h]

theorem EH_avg {φ : Config V → ℝ} {σ : HP V}
    (hv : ∀ i ∈ c.active, i ∉ P → VP L i c (σ [] i)) (h : c.active \ P ≠ ∅) :
    EH L φ c P σ = (∑ i ∈ c.active \ P, pickH L φ c P i (σ [] i) (fun ω => shift ⟨i, σ [] i, ω⟩ σ)) /
      ((c.active \ P).card : ℝ) := by
  rw [EH, ite_eq_right h, ← sum_attach (c.active \ P)]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have hi := mem_sdiff.1 i.2
  unfold pickH
  by_cases hs : σ [] i.1 = []
  · simp [hs]
  · rw [ite_eq_right hs, ite_eq_right hs]
    refine execH_congr _ _ fun ω ho => ?_
    rw [dite_eq_left ((run_card _ ω c (hv i.1 hi.1 hi.2) ho).2 hs)]

theorem FeasH.shift {z : Config V × Finset V} {σ : HP V} (h : FeasH L z σ) {e : EvR V} (he : OkE L z e) :
    FeasH L (nxt z e) (shift e σ) := fun g hg i hi hiP => h (e :: g) ⟨he, hg⟩ i hi hiP

omit [Fintype V] in
theorem nxt_peace (z : Config V × Finset V) (i : V) (ω : List (Out V)) : nxt z ⟨i, [], ω⟩ = (z.1, insert i z.2) := by
  simp [nxt]

omit [Fintype V] in
theorem nxt_war (z : Config V × Finset V) (i : V) {l : List (Act V)} (hl : l ≠ []) (ω : List (Out V)) :
    nxt z ⟨i, l, ω⟩ = (run i l ω z.1, ∅) := by simp [nxt, hl]

theorem pickH_mono (hL : Lott L) (hf : ∀ x, 0 < x → 0 < L.f x) (hc : Good c) {φ : Config V → ℝ}
    (hi : i ∈ c.active) (hiP : i ∉ P) {l : List (Act V)} (hl : VP L i c l) {τ τ' : List (Out V) → HP V}
    (h : ∀ ω, OkE L (c, P) ⟨i, l, ω⟩ → EH L φ (nxt (c, P) ⟨i, l, ω⟩).1 (nxt (c, P) ⟨i, l, ω⟩).2 (τ ω) ≤
      EH L φ (nxt (c, P) ⟨i, l, ω⟩).1 (nxt (c, P) ⟨i, l, ω⟩).2 (τ' ω)) :
    pickH L φ c P i l τ ≤ pickH L φ c P i l τ' := by
  unfold pickH
  by_cases e : l = []
  · subst e
    rw [ite_eq_left rfl, ite_eq_left rfl]
    have := h [] ⟨hi, hiP, hl, rfl⟩
    rwa [nxt_peace] at this
  · rw [ite_eq_right e, ite_eq_right e]
    refine execH_mono hL hf l c hc hl fun ω ho => ?_
    have := h ω ⟨hi, hiP, hl, ho⟩
    rwa [nxt_war _ _ e] at this

theorem IsSPE.glue (hL : Lott L) (hf : ∀ x, 0 < x → 0 < L.f x) (hc : Good c) {σ : HP V}
    (h1 : ∀ i ∈ c.active, i ∉ P → VP L i c (σ [] i))
    (h2 : ∀ e, OkE L (c, P) e → IsSPE L (nxt (c, P) e) (shift e σ))
    (h3 : ∀ i ∈ c.active, i ∉ P → ∀ l, VP L i c l →
      pickH L (fun c => c.res i) c P i l (fun ω => shift ⟨i, l, ω⟩ σ) ≤
        pickH L (fun c => c.res i) c P i (σ [] i) (fun ω => shift ⟨i, σ [] i, ω⟩ σ)) : IsSPE L (c, P) σ := by
  refine ⟨?_, ?_⟩
  · rintro (_ | ⟨e, h⟩) hL i hi hiP
    · exact h1 i hi hiP
    · exact (h2 e hL.1).feasible h hL.2 i hi hiP
  · rintro j τ hτ hj (_ | ⟨e, h⟩) hL'
    · show EH L (fun c => c.res j) c P τ ≤ EH L (fun c => c.res j) c P σ
      by_cases hd : c.active \ P = ∅
      · rw [EH_done hd, EH_done hd]
      · have v2 : ∀ i ∈ c.active, i ∉ P → VP L i c (τ [] i) := fun i hi hiP => hτ [] trivial i hi hiP
        rw [EH_avg v2 hd, EH_avg h1 hd]
        refine div_le_div_of_nonneg_right (sum_le_sum fun i hi => ?_) (by positivity)
        obtain ⟨hi, hiP⟩ := mem_sdiff.1 hi
        have later : ∀ l, VP L i c l → pickH L (fun c => c.res j) c P i l (fun ω => SR06.shift ⟨i, l, ω⟩ τ) ≤
            pickH L (fun c => c.res j) c P i l (fun ω => SR06.shift ⟨i, l, ω⟩ σ) := fun l hl =>
          pickH_mono hL hf hc hi hiP hl fun ω ho =>
            (h2 _ ho).opt j _ (hτ.shift ho) (fun g k hk => hj _ k hk) [] trivial
        by_cases e : i = j
        · subst e
          exact (later _ (v2 i hi hiP)).trans (h3 i hi hiP _ (v2 i hi hiP))
        · have := later _ (h1 i hi hiP)
          rw [hj [] i e]; exact this
    · exact (h2 e hL'.1).opt j _ (hτ.shift hL'.1) (fun g k hk => hj _ k hk) h hL'.2

/-! ### Payoff vectors of equilibria with memory -/

def Att (L : LModel V) (K : Config V → Set (V → ℝ)) (C : Set (V → ℝ)) (i : V) (l : List (Act V)) (c : Config V) :
    Set (V → ℝ) :=
  {w | (l = [] → w ∈ C) ∧ (l ≠ [] → ∃ g : List (Out V) → V → ℝ, (∀ ω, Outc i l ω → g ω ∈ K (run i l ω c)) ∧
    ∀ j, w j = execH L i l c (fun ω => g ω j))}

def Opt (L : LModel V) (K : Config V → Set (V → ℝ)) (C : Set (V → ℝ)) (i : V) (c : Config V) : Set (V → ℝ) :=
  {w | ∃ l, VP L i c l ∧ w ∈ Att L K C i l c ∧ ∀ l', VP L i c l' → ∃ w' ∈ Att L K C i l' c, w' i ≤ w i}

/-- Payoff vectors of subgame perfect equilibria from the state `(c, P)`, by backward induction. -/
def EqS (L : LModel V) : Config V → Finset V → Set (V → ℝ)
  | c, P => {w | (c.active \ P = ∅ → w = c.res) ∧ (c.active \ P ≠ ∅ → ∃ u : V → V → ℝ,
      (∀ i : {i // i ∈ c.active \ P}, u i.1 ∈ Opt L (fun c' => {w | ∃ _ : c'.active.card < c.active.card, w ∈ EqS L c' ∅})
        (EqS L c (insert i.1 P)) i.1 c) ∧
      ∀ j, w j = (∑ i ∈ c.active \ P, u i j) / ((c.active \ P).card : ℝ))}
  termination_by c P => (c.active.card, (c.active \ P).card)
  decreasing_by
    · exact Prod.Lex.left _ _ (by assumption)
    · apply Prod.Lex.right
      apply card_lt_card
      rw [ssubset_iff_of_subset]
      · refine ⟨i.1, i.2, ?_⟩
        simp
      · intro x hx
        simp only [mem_sdiff, mem_insert, not_or] at hx ⊢
        exact ⟨hx.1, hx.2.2⟩

theorem Att_congr {K K' : Config V → Set (V → ℝ)} {C : Set (V → ℝ)} {l : List (Act V)}
    (hl : VP L i c l) (h : ∀ c', c'.active.card < c.active.card → K c' = K' c') : Att L K C i l c = Att L K' C i l c := by
  ext w
  unfold Att
  refine and_congr Iff.rfl (forall_congr' fun hne => exists_congr fun g => and_congr ?_ Iff.rfl)
  exact forall_congr' fun ω => forall_congr' fun ho => by rw [h _ ((run_card l ω c hl ho).2 hne)]

theorem Opt_congr {K K' : Config V → Set (V → ℝ)} {C : Set (V → ℝ)}
    (h : ∀ c', c'.active.card < c.active.card → K c' = K' c') : Opt L K C i c = Opt L K' C i c := by
  ext w
  constructor
  · rintro ⟨l, h1, h2, h3⟩
    refine ⟨l, h1, (Att_congr h1 h) ▸ h2, fun l' h4 => ?_⟩
    obtain ⟨w', h5, h6⟩ := h3 l' h4
    exact ⟨w', (Att_congr h4 h) ▸ h5, h6⟩
  · rintro ⟨l, h1, h2, h3⟩
    refine ⟨l, h1, (Att_congr h1 h).symm ▸ h2, fun l' h4 => ?_⟩
    obtain ⟨w', h5, h6⟩ := h3 l' h4
    exact ⟨w', (Att_congr h4 h).symm ▸ h5, h6⟩

theorem EqS_done {w : V → ℝ} (h : c.active \ P = ∅) : w ∈ EqS L c P ↔ w = c.res := by
  rw [EqS]; simp [h]

theorem EqS_avg {w : V → ℝ} (h : c.active \ P ≠ ∅) : w ∈ EqS L c P ↔ ∃ u : V → V → ℝ,
    (∀ i ∈ c.active, i ∉ P → u i ∈ Opt L (fun c' => EqS L c' ∅) (EqS L c (insert i P)) i c) ∧
      ∀ j, w j = (∑ i ∈ c.active \ P, u i j) / ((c.active \ P).card : ℝ) := by
  rw [EqS]
  have e : ∀ i, Opt L (fun c' => {w | ∃ _ : c'.active.card < c.active.card, w ∈ EqS L c' ∅}) (EqS L c (insert i P)) i c =
      Opt L (fun c' => EqS L c' ∅) (EqS L c (insert i P)) i c := fun i => Opt_congr fun c' hc' => by
    ext w; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hc', h⟩⟩
  constructor
  · rintro ⟨-, h2⟩
    obtain ⟨u, h3, h4⟩ := h2 h
    exact ⟨u, fun i hi hiP => e i ▸ h3 ⟨i, mem_sdiff.2 ⟨hi, hiP⟩⟩, h4⟩
  · rintro ⟨u, h3, h4⟩
    refine ⟨fun h' => absurd h' h, fun _ => ⟨u, fun i => ?_, h4⟩⟩
    have := h3 i.1 (mem_sdiff.1 i.2).1 (mem_sdiff.1 i.2).2
    exact (e i.1).symm ▸ this

/-- **The vectors are payoffs of equilibria**: every vector in `EqS L c P` is the payoff vector of a subgame perfect
equilibrium with memory of the game that starts at `(c, P)`. -/
theorem EqS_sound (hh : Lott L) (hf : ∀ x, 0 < x → 0 < L.f x) : ∀ c P, Good c → ∀ w ∈ EqS L c P,
    ∃ σ, IsSPE L (c, P) σ ∧ ∀ j, EH L (fun c => c.res j) c P σ = w j := by
  classical
  refine state_ind fun c P ih1 ih2 hc w hw => ?_
  by_cases hd : c.active \ P = ∅
  · have hw := (EqS_done hd).1 hw
    subst hw
    have no : ∀ i ∈ c.active, i ∉ P → False := fun i hi hiP => by
      have : i ∈ c.active \ P := mem_sdiff.2 ⟨hi, hiP⟩
      rw [hd] at this; exact absurd this (notMem_empty _)
    refine ⟨fun _ _ => [], ⟨fun h hL i hi hiP => trivial, ?_⟩, fun j => EH_done hd⟩
    rintro i τ - - (_ | ⟨e, h⟩) hL
    · show EH L _ c P _ ≤ EH L _ c P _
      rw [EH_done hd, EH_done hd]
    · exact (no _ hL.1.1 hL.1.2.1).elim
  · obtain ⟨u, hu, hw⟩ := (EqS_avg hd).1 hw
    -- continuations after every plan of every ruler
    have key : ∀ i ∈ c.active, i ∉ P → ∃ (Λ : List (Act V)) (τ : List (Act V) → List (Out V) → HP V),
        VP L i c Λ ∧ (∀ l ω, OkE L (c, P) ⟨i, l, ω⟩ → IsSPE L (nxt (c, P) ⟨i, l, ω⟩) (τ l ω)) ∧
        (∀ j, pickH L (fun c => c.res j) c P i Λ (τ Λ) = u i j) ∧
        ∀ l, VP L i c l → pickH L (fun c => c.res i) c P i l (τ l) ≤ u i i := by
      intro i hi hiP
      obtain ⟨Λ, h1, h2, h3⟩ := hu i hi hiP
      -- one plan and one vector
      have one : ∀ l, VP L i c l → ∀ v ∈ Att L (fun c' => EqS L c' ∅) (EqS L c (insert i P)) i l c,
          ∃ τ : List (Out V) → HP V, (∀ ω, OkE L (c, P) ⟨i, l, ω⟩ → IsSPE L (nxt (c, P) ⟨i, l, ω⟩) (τ ω)) ∧
            ∀ j, pickH L (fun c => c.res j) c P i l τ = v j := by
        rintro l hl v ⟨hv1, hv2⟩
        by_cases e : l = []
        · subst e
          obtain ⟨σ, hs1, hs2⟩ := ih2 i hi hiP hc v (hv1 rfl)
          refine ⟨fun _ => σ, fun ω _ => by rw [nxt_peace]; exact hs1, fun j => ?_⟩
          rw [pickH, ite_eq_left rfl]; exact hs2 j
        · obtain ⟨g, hg1, hg2⟩ := hv2 e
          have : ∀ ω, ∃ σ : HP V, Outc i l ω → IsSPE L (run i l ω c, ∅) σ ∧
              ∀ j, EH L (fun c => c.res j) (run i l ω c) ∅ σ = g ω j := by
            intro ω
            by_cases ho : Outc i l ω
            · obtain ⟨σ, h⟩ := ih1 _ ((run_card l ω c hl ho).2 e) ∅ (run_good l ω c hc hl ho) _ (hg1 ω ho)
              exact ⟨σ, fun _ => h⟩
            · exact ⟨fun _ _ => [], fun h => absurd h ho⟩
          choose τ hτ using this
          refine ⟨τ, fun ω ho => by rw [nxt_war _ _ e]; exact (hτ ω ho.2.2.2).1, fun j => ?_⟩
          rw [pickH, ite_eq_right e, hg2 j]
          exact execH_congr _ _ fun ω ho => (hτ ω ho).2 j
      obtain ⟨τ0, h4, h5⟩ := one Λ h1 _ h2
      have rest : ∀ l, ∃ τ : List (Out V) → HP V, VP L i c l →
          (∀ ω, OkE L (c, P) ⟨i, l, ω⟩ → IsSPE L (nxt (c, P) ⟨i, l, ω⟩) (τ ω)) ∧
            pickH L (fun c => c.res i) c P i l τ ≤ u i i := by
        intro l
        by_cases hl : VP L i c l
        · obtain ⟨v, hv1, hv2⟩ := h3 l hl
          obtain ⟨τ, h6, h7⟩ := one l hl v hv1
          exact ⟨τ, fun _ => ⟨h6, by rw [h7]; exact hv2⟩⟩
        · exact ⟨fun _ _ _ => [], fun h => absurd h hl⟩
      choose τ hτ using rest
      refine ⟨Λ, fun l => if l = Λ then τ0 else τ l, h1, fun l ω ho => ?_, fun j => ?_, fun l hl => ?_⟩
      · by_cases e : l = Λ
        · subst e; simp only [ite_true]; exact h4 ω ho
        · simp only [ite_eq_right e]; exact (hτ l ho.2.2.1).1 ω ho
      · simp only [ite_true]; exact h5 j
      · by_cases e : l = Λ
        · subst e; simp only [ite_true]; exact (h5 i).le
        · simp only [ite_eq_right e]; exact (hτ l hl).2
    have key' : ∀ i, ∃ (Λ : List (Act V)) (τ : List (Act V) → List (Out V) → HP V), i ∈ c.active → i ∉ P →
        VP L i c Λ ∧ (∀ l ω, OkE L (c, P) ⟨i, l, ω⟩ → IsSPE L (nxt (c, P) ⟨i, l, ω⟩) (τ l ω)) ∧
        (∀ j, pickH L (fun c => c.res j) c P i Λ (τ Λ) = u i j) ∧
        ∀ l, VP L i c l → pickH L (fun c => c.res i) c P i l (τ l) ≤ u i i := by
      intro i
      by_cases h : i ∈ c.active ∧ i ∉ P
      · obtain ⟨Λ, τ, h'⟩ := key i h.1 h.2
        exact ⟨Λ, τ, fun _ _ => h'⟩
      · exact ⟨[], fun _ _ _ _ => [], fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
    choose Λ τ hL using key'
    let σ : HP V := fun h j => match h with
      | [] => Λ j
      | e :: h => τ e.who e.plan e.won h j
    have sh : ∀ i l ω, shift ⟨i, l, ω⟩ σ = τ i l ω := fun i l ω => rfl
    have hv : ∀ i ∈ c.active, i ∉ P → VP L i c (σ [] i) := fun i hi hiP => (hL i hi hiP).1
    refine ⟨σ, IsSPE.glue hh hf hc hv (fun e he => ?_) (fun i hi hiP l hl => ?_), fun j => ?_⟩
    · exact (hL e.who he.1 he.2.1).2.1 e.plan e.won he
    · simp only [sh]
      show _ ≤ pickH L (fun c => c.res i) c P i (Λ i) (τ i (Λ i))
      rw [(hL i hi hiP).2.2.1 i]
      exact (hL i hi hiP).2.2.2 l hl
    · rw [EH_avg hv hd, hw j]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      obtain ⟨hi, hiP⟩ := mem_sdiff.1 hi
      simp only [sh]
      exact (hL i hi hiP).2.2.1 j

end SR06
