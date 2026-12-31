/- SR03V: strategies that may depend on the whole history, and subgame perfection.

A history is the list of moves made so far, oldest first.  A move records who was asked, the plan he answered with
(the empty plan is peace) and, for every attack that was carried out, the fronts that were won.  The state (map of
ownership, resources, rulers who chose peace in this round) is a function of the history. -/
import SR01Rich

open Finset

namespace SR03

open SR01

variable {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c c₀ : Config V} {i j : V} {P : Finset V}

/-- One move. -/
structure Event (V : Type) where
  who : V
  plan : List (Attack V)
  won : List (Finset V)

/-- The configuration after the plan `l` of `i` when the fronts won are those in the list. -/
def run (M : Model V) (i : V) : List (Attack V) → List (Finset V) → Config V → Config V
  | a :: l, W :: ω, c => if W = a.targets then run M i l ω (after M c i a W) else after M c i a W
  | _, _, c => c

/-- `ω` is a possible outcome of the plan: it stops at the first attack in which some front is lost. -/
def Outc : List (Attack V) → List (Finset V) → Prop
  | [], ω => ω = []
  | _ :: _, [] => False
  | a :: l, W :: ω => W ⊆ a.targets ∧ if W = a.targets then Outc l ω else ω = []

/-- The state after a move: after peace the round goes on, after a plan of attacks a new round starts. -/
def nxt (M : Model V) (z : Config V × Finset V) (e : Event V) : Config V × Finset V :=
  if e.plan = [] then (z.1, insert e.who z.2) else (run M e.who e.plan e.won z.1, ∅)

/-- The move is possible at the state `z`. -/
def OkE (M : Model V) (z : Config V × Finset V) (e : Event V) : Prop :=
  e.who ∈ z.1.active ∧ e.who ∉ z.2 ∧ ValidPlan M e.who z.1 e.plan ∧ Outc e.plan e.won

/-- The state after a history that starts at the state `z`. -/
def cur (M : Model V) (z : Config V × Finset V) : List (Event V) → Config V × Finset V
  | [] => z
  | e :: h => cur M (nxt M z e) h

/-- Histories that can occur from the state `z`, whoever plays how. -/
def Legal (M : Model V) (z : Config V × Finset V) : List (Event V) → Prop
  | [] => True
  | e :: h => OkE M z e ∧ Legal M (nxt M z e) h

/-- A pure strategy profile with memory: history and ruler picked now give a plan. -/
abbrev HProfile (V : Type) := List (Event V) → V → List (Attack V)

/-- The profile after the move `e`. -/
def shift (e : Event V) (σ : HProfile V) : HProfile V := fun h => σ (e :: h)

/-- The profile after the history `h`. -/
def shifts (h : List (Event V)) (σ : HProfile V) : HProfile V := fun h' => σ (h ++ h')

/-- Expected value of `F` over the outcomes of a plan. -/
noncomputable def execH (M : Model V) (i : V) : List (Attack V) → Config V → (List (Finset V) → ℝ) → ℝ
  | [], _, F => F []
  | a :: l, c, F => ∑ W ∈ a.targets.powerset, prob M c a W *
      (if W = a.targets then execH M i l (after M c i a W) (fun ω => F (W :: ω)) else F [W])

/-- Expected final value of `φ` from the state `(c, P)` under a profile with memory. -/
noncomputable def EH (M : Model V) (φ : Config V → ℝ) : Config V → Finset V → HProfile V → ℝ
  | c, P, σ =>
    if c.active \ P = ∅ then φ c
    else (∑ i ∈ (c.active \ P).attach,
      if σ [] i.1 = [] then EH M φ c (insert i.1 P) (shift ⟨i.1, [], []⟩ σ)
      else execH M i.1 (σ [] i.1) c (fun ω => if h : (run M i.1 (σ [] i.1) ω c).active.card < c.active.card then
        EH M φ (run M i.1 (σ [] i.1) ω c) ∅ (shift ⟨i.1, σ [] i.1, ω⟩ σ) else φ c)) / ((c.active \ P).card : ℝ)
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

/-- The profile only prescribes possible plans, after every history. -/
def FeasH (M : Model V) (z : Config V × Finset V) (σ : HProfile V) : Prop :=
  ∀ h, Legal M z h → ∀ i ∈ (cur M z h).1.active, i ∉ (cur M z h).2 → ValidPlan M i (cur M z h).1 (σ h i)

/-- **Subgame perfect equilibrium in pure strategies with memory**, of the game that starts at the state `z`: after every
history no ruler gains by changing his own strategy, at any number of histories. -/
structure IsSPE (M : Model V) (z : Config V × Finset V) (σ : HProfile V) : Prop where
  feasible : FeasH M z σ
  opt : ∀ i τ, FeasH M z τ → (∀ h j, j ≠ i → τ h j = σ h j) → ∀ h, Legal M z h →
    EH M (fun c => c.res i) (cur M z h).1 (cur M z h).2 (shifts h τ) ≤
      EH M (fun c => c.res i) (cur M z h).1 (cur M z h).2 (shifts h σ)

/-- A Markov profile seen as a profile with memory, in the game that starts at `z`. -/
def lift (M : Model V) (z : Config V × Finset V) (s : Profile V) : HProfile V :=
  fun h => s (cur M z h).1 (cur M z h).2

/-! ### Outcomes of plans -/

theorem run_card (hh : HeirOK M) : ∀ (l : List (Attack V)) (ω : List (Finset V)) (c : Config V), ValidPlan M i c l →
    Outc l ω → (run M i l ω c).active.card ≤ c.active.card ∧ (l ≠ [] → (run M i l ω c).active.card < c.active.card)
  | [], _, c, _, _ => ⟨le_rfl, fun h => absurd rfl h⟩
  | _ :: _, [], _, _, h => h.elim
  | a :: l, W :: ω, c, hv, ho => by
      have h1 := card_after_lt hh hv.1 ho.1
      have ho2 := ho.2
      have key : (run M i (a :: l) (W :: ω) c).active.card < c.active.card := by
        simp only [run]
        split_ifs with e
        · rw [ite_eq_left e] at ho2
          subst e
          exact lt_of_le_of_lt (run_card hh l ω _ hv.2.2 ho2).1 h1
        · exact h1
      exact ⟨key.le, fun _ => key⟩

theorem execH_congr : ∀ (l : List (Attack V)) (c : Config V) {F F' : List (Finset V) → ℝ},
    (∀ ω, Outc l ω → F ω = F' ω) → execH M i l c F = execH M i l c F'
  | [], _, _, _, h => h [] rfl
  | a :: l, c, F, F', h => by
      simp only [execH]
      refine sum_congr rfl fun W hW => ?_
      have hW' := mem_powerset.1 hW
      congr 1
      split_ifs with e
      · exact execH_congr l _ fun ω ho => h (W :: ω) ⟨hW', by rw [ite_eq_left e]; exact ho⟩
      · exact h [W] ⟨hW', by rw [ite_eq_right e]⟩

theorem execH_mono (hh : HeirOK M) (hf : ∀ x, 0 < x → 0 < M.f x) : ∀ (l : List (Attack V)) (c : Config V)
    {F F' : List (Finset V) → ℝ}, Good c → ValidPlan M i c l → (∀ ω, Outc l ω → F ω ≤ F' ω) →
    execH M i l c F ≤ execH M i l c F'
  | [], _, _, _, _, _, h => h [] rfl
  | a :: l, c, F, F', hc, hv, h => by
      simp only [execH]
      refine sum_le_sum fun W hW => ?_
      have hW' := mem_powerset.1 hW
      refine mul_le_mul_of_nonneg_left ?_ (prob_pos hf hc hv.1 hW').le
      split_ifs with e
      · subst e
        exact execH_mono hh hf l _ (hc.after hh hv.1 hW') hv.2.2 fun ω ho => h _ ⟨hW', by rw [ite_eq_left rfl]; exact ho⟩
      · exact h [W] ⟨hW', by rw [ite_eq_right e]⟩

/-- `exec` is `execH` with a function of the final configuration. -/
theorem exec_eq (F : Config V → ℝ) : ∀ (l : List (Attack V)) (c : Config V),
    exec M F i l c = execH M i l c (fun ω => F (run M i l ω c))
  | [], c => rfl
  | a :: l, c => by
      simp only [exec, execH]
      refine sum_congr rfl fun W _ => ?_
      congr 1
      by_cases e : W = a.targets
      · rw [ite_eq_left e, ite_eq_left e, exec_eq F l]
        congr 1; funext ω; simp only [run, ite_eq_left e]
      · rw [ite_eq_right e, ite_eq_right e]; simp only [run, ite_eq_right e]

/-! ### One step -/

/-- Value of the answer `l` of ruler `i` when the profile after the outcome `ω` is `τ ω`. -/
noncomputable def pickH (M : Model V) (φ : Config V → ℝ) (c : Config V) (P : Finset V) (i : V) (l : List (Attack V))
    (τ : List (Finset V) → HProfile V) : ℝ :=
  if l = [] then EH M φ c (insert i P) (τ []) else execH M i l c (fun ω => EH M φ (run M i l ω c) ∅ (τ ω))

theorem EH_done {φ : Config V → ℝ} {σ : HProfile V} (h : c.active \ P = ∅) : EH M φ c P σ = φ c := by
  rw [EH, ite_eq_left h]

theorem EH_avg (hh : HeirOK M) {φ : Config V → ℝ} {σ : HProfile V}
    (hv : ∀ i ∈ c.active, i ∉ P → ValidPlan M i c (σ [] i)) (h : c.active \ P ≠ ∅) :
    EH M φ c P σ = (∑ i ∈ c.active \ P, pickH M φ c P i (σ [] i) (fun ω => shift ⟨i, σ [] i, ω⟩ σ)) /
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
    rw [dite_eq_left ((run_card hh _ ω c (hv i.1 hi.1 hi.2) ho).2 hs)]

theorem FeasH.shift {z : Config V × Finset V} {σ : HProfile V} (h : FeasH M z σ) {e : Event V} (he : OkE M z e) :
    FeasH M (nxt M z e) (shift e σ) := fun g hg i hi hiP => h (e :: g) ⟨he, hg⟩ i hi hiP

theorem nxt_peace (z : Config V × Finset V) (i : V) (ω : List (Finset V)) : nxt M z ⟨i, [], ω⟩ = (z.1, insert i z.2) := by
  simp [nxt]

theorem nxt_war (z : Config V × Finset V) (i : V) {l : List (Attack V)} (hl : l ≠ []) (ω : List (Finset V)) :
    nxt M z ⟨i, l, ω⟩ = (run M i l ω z.1, ∅) := by simp [nxt, hl]

/-- Deviating later than now does not pay when the profiles after the move are equilibria. -/
theorem pickH_mono (hh : HeirOK M) (hf : ∀ x, 0 < x → 0 < M.f x) (hc : Good c) {φ : Config V → ℝ}
    (hi : i ∈ c.active) (hiP : i ∉ P) {l : List (Attack V)} (hl : ValidPlan M i c l) {τ τ' : List (Finset V) → HProfile V}
    (h : ∀ ω, OkE M (c, P) ⟨i, l, ω⟩ → EH M φ (nxt M (c, P) ⟨i, l, ω⟩).1 (nxt M (c, P) ⟨i, l, ω⟩).2 (τ ω) ≤
      EH M φ (nxt M (c, P) ⟨i, l, ω⟩).1 (nxt M (c, P) ⟨i, l, ω⟩).2 (τ' ω)) :
    pickH M φ c P i l τ ≤ pickH M φ c P i l τ' := by
  unfold pickH
  by_cases e : l = []
  · subst e
    rw [ite_eq_left rfl, ite_eq_left rfl]
    have := h [] ⟨hi, hiP, hl, rfl⟩
    rwa [nxt_peace] at this
  · rw [ite_eq_right e, ite_eq_right e]
    refine execH_mono hh hf l c hc hl fun ω ho => ?_
    have := h ω ⟨hi, hiP, hl, ho⟩
    rwa [nxt_war _ _ e] at this

/-- **Gluing.**  A profile whose continuations are equilibria and whose first move is optimal given them is an equilibrium. -/
theorem IsSPE.glue (hh : HeirOK M) (hf : ∀ x, 0 < x → 0 < M.f x) (hc : Good c) {σ : HProfile V}
    (h1 : ∀ i ∈ c.active, i ∉ P → ValidPlan M i c (σ [] i))
    (h2 : ∀ e, OkE M (c, P) e → IsSPE M (nxt M (c, P) e) (shift e σ))
    (h3 : ∀ i ∈ c.active, i ∉ P → ∀ l, ValidPlan M i c l →
      pickH M (fun c => c.res i) c P i l (fun ω => shift ⟨i, l, ω⟩ σ) ≤
        pickH M (fun c => c.res i) c P i (σ [] i) (fun ω => shift ⟨i, σ [] i, ω⟩ σ)) : IsSPE M (c, P) σ := by
  refine ⟨?_, ?_⟩
  · rintro (_ | ⟨e, h⟩) hL i hi hiP
    · exact h1 i hi hiP
    · exact (h2 e hL.1).feasible h hL.2 i hi hiP
  · rintro j τ hτ hj (_ | ⟨e, h⟩) hL
    · show EH M (fun c => c.res j) c P τ ≤ EH M (fun c => c.res j) c P σ
      by_cases hd : c.active \ P = ∅
      · rw [EH_done hd, EH_done hd]
      · have v2 : ∀ i ∈ c.active, i ∉ P → ValidPlan M i c (τ [] i) := fun i hi hiP => hτ [] trivial i hi hiP
        rw [EH_avg hh v2 hd, EH_avg hh h1 hd]
        refine div_le_div_of_nonneg_right (sum_le_sum fun i hi => ?_) (by positivity)
        obtain ⟨hi, hiP⟩ := mem_sdiff.1 hi
        have later : ∀ l, ValidPlan M i c l → pickH M (fun c => c.res j) c P i l (fun ω => SR03.shift ⟨i, l, ω⟩ τ) ≤
            pickH M (fun c => c.res j) c P i l (fun ω => SR03.shift ⟨i, l, ω⟩ σ) := fun l hl =>
          pickH_mono hh hf hc hi hiP hl fun ω ho =>
            (h2 _ ho).opt j _ (hτ.shift ho) (fun g k hk => hj _ k hk) [] trivial
        by_cases e : i = j
        · subst e
          exact (later _ (v2 i hi hiP)).trans (h3 i hi hiP _ (v2 i hi hiP))
        · have := later _ (h1 i hi hiP)
          rw [hj [] i e]; exact this
    · exact (h2 e hL.1).opt j _ (hτ.shift hL.1) (fun g k hk => hj _ k hk) h hL.2

end SR03
