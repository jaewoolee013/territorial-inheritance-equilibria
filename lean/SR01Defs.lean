/-
SR01Defs: the conquest game with simultaneous attacks.

A ruler picked in a round either stays at peace or runs a finite plan of attacks.
One attack divides ALL current resources of the attacker over a nonempty set of
neighbouring rulers; every front is an independent contest.  On a front that is won the
attacker keeps the stake and takes the loser's kingdom, on a front that is lost the stake
goes to the defender.  If every front is lost the attacker is eliminated and `heir`
(one of the victorious defenders, chosen by an arbitrary rule) receives the land.
A plan with one-target attacks only is exactly an attacking sequence of the original model.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

open Finset

namespace SR01

/-- Probability that a force `x` beats a force `y`, eq. `f x / (f x + f y)`. -/
noncomputable def win (f : ℝ → ℝ) (x y : ℝ) : ℝ := f x / (f x + f y)

/-- `f` is positive and increasing on `(0,∞)` and the poorer side gains from a fight. -/
structure PoorRewarding (f : ℝ → ℝ) : Prop where
  pos : ∀ x, 0 < x → 0 < f x
  mono : ∀ x y, 0 < x → x < y → f x < f y
  poor : ∀ x y, 0 < x → x < y → x < (x + y) * win f x y

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Who owns each vertex, and the resources held by each ruler. Rulers are named by vertices. -/
@[ext] structure Config (V : Type) where
  owner : V → V
  res : V → ℝ

/-- Rulers that own at least one vertex. -/
def Config.active (c : Config V) : Finset V := univ.image c.owner

/-- Two different rulers are neighbours when some of their vertices are linked. -/
def Nbr (G : SimpleGraph V) (c : Config V) (i j : V) : Prop :=
  i ≠ j ∧ ∃ u v, c.owner u = i ∧ c.owner v = j ∧ G.Adj u v

/-- At the start every vertex is its own kingdom, with resources `r`. -/
def start (r : V → ℝ) : Config V := ⟨id, r⟩

/-- An attack: the set of targets and the part of the army sent to each of them. -/
structure Attack (V : Type) where
  targets : Finset V
  stake : V → ℝ

/-- The attack is possible for ruler `i`: neighbours only, positive forces, whole army used. -/
structure Attack.Valid (G : SimpleGraph V) (c : Config V) (i : V) (a : Attack V) : Prop where
  active : i ∈ c.active
  nonempty : a.targets.Nonempty
  nbr : ∀ j ∈ a.targets, Nbr G c i j
  pos : ∀ j ∈ a.targets, 0 < a.stake j
  total : ∑ j ∈ a.targets, a.stake j = c.res i

/-- Data of the game: map, contest function, land rule after a total defeat,
and the divisions of the army that are allowed. -/
structure Model (V : Type) where
  G : SimpleGraph V
  f : ℝ → ℝ
  heir : Config V → V → Attack V → V
  allow : Config V → V → Attack V → Prop

/-- The configuration after attack `a` of `i` when exactly the fronts in `W` are won. -/
def after (M : Model V) (c : Config V) (i : V) (a : Attack V) (W : Finset V) : Config V where
  owner v := if c.owner v ∈ W then i
    else if W = ∅ ∧ c.owner v = i then M.heir c i a else c.owner v
  res j := if j = i then ∑ k ∈ W, (a.stake k + c.res k)
    else if j ∈ W then 0
    else if j ∈ a.targets then c.res j + a.stake j else c.res j

/-- Probability that exactly the fronts in `W` are won (independent fronts). -/
noncomputable def prob (M : Model V) (c : Config V) (a : Attack V) (W : Finset V) : ℝ :=
  (∏ j ∈ W, win M.f (a.stake j) (c.res j)) *
    ∏ j ∈ a.targets \ W, (1 - win M.f (a.stake j) (c.res j))

/-- Expected value of `F` when `i` runs a plan: the round ends (and `F` is collected) at the
first attack in which some front is lost, or when the plan is finished. -/
noncomputable def exec (M : Model V) (F : Config V → ℝ) (i : V) :
    List (Attack V) → Config V → ℝ
  | [], c => F c
  | a :: l, c => ∑ W ∈ a.targets.powerset, prob M c a W *
      (if W = a.targets then exec M F i l (after M c i a W) else F (after M c i a W))

/-- Every attack in the plan is possible and allowed when it is its turn. -/
def ValidPlan (M : Model V) (i : V) : Config V → List (Attack V) → Prop
  | _, [] => True
  | c, a :: l => a.Valid M.G c i ∧ M.allow c i a ∧ ValidPlan M i (after M c i a a.targets) l

/-- A Markov strategy profile: current configuration, rulers who already chose peace in this
round, ruler picked now.  The empty plan is peace. -/
abbrev Profile (V : Type) := Config V → Finset V → V → List (Attack V)

/-- Expected final value of `φ` from the state `(c, P)` under the profile `s`.
Remaining rulers are picked with equal probability; the game ends when all chose peace.
The guard on the number of active rulers is always true for valid plans. -/
noncomputable def E (M : Model V) (s : Profile V) (φ : Config V → ℝ) :
    Config V → Finset V → ℝ
  | c, P =>
    if c.active \ P = ∅ then φ c
    else (∑ i ∈ (c.active \ P).attach,
      if s c P i.1 = [] then E M s φ c (insert i.1 P)
      else exec M (fun c' => if h : c'.active.card < c.active.card then E M s φ c' ∅ else φ c')
        i.1 (s c P i.1) c) / ((c.active \ P).card : ℝ)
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

/-- Configurations that can occur in the game started at `c₀`. -/
inductive Reach (M : Model V) (c₀ : Config V) : Config V → Prop
  | refl : Reach M c₀ c₀
  | step {c : Config V} {i : V} {a : Attack V} {W : Finset V} :
      Reach M c₀ c → a.Valid M.G c i → M.allow c i a → W ⊆ a.targets →
      Reach M c₀ (after M c i a W)

/-- The profile only prescribes feasible plans in the game started at `c₀`. -/
def Feasible (M : Model V) (c₀ : Config V) (s : Profile V) : Prop :=
  ∀ c, Reach M c₀ c → ∀ P i, i ∈ c.active → i ∉ P → ValidPlan M i c (s c P i)

/-- Expected final resources of ruler `i`. -/
noncomputable def payoff (M : Model V) (s : Profile V) (i : V) (c : Config V) (P : Finset V) : ℝ :=
  E M s (fun c' => c'.res i) c P

/-- Markov perfect equilibrium of the game started at `c₀` (pure strategies): at every state no
ruler gains by changing his own strategy, at any number of states. -/
structure IsMPE (M : Model V) (c₀ : Config V) (s : Profile V) : Prop where
  feasible : Feasible M c₀ s
  opt : ∀ i s', Feasible M c₀ s' → (∀ c P j, j ≠ i → s' c P j = s c P j) →
    ∀ c, Reach M c₀ c → ∀ P, P ⊆ c.active → i ∈ c.active → i ∉ P →
      payoff M s' i c P ≤ payoff M s i c P

/-- All rulers stay at peace whatever the order in which they are asked. -/
def Peaceful (s : Profile V) (c : Config V) : Prop :=
  ∀ P i, P ⊆ c.active → i ∈ c.active → i ∉ P → s c P i = []

/-- Whatever the order in which the active rulers are asked, one of them attacks. -/
def Conflictual (s : Profile V) (c : Config V) : Prop :=
  ∀ L : List V, L.Nodup → L.toFinset = c.active →
    ∃ l₁ i l₂, L = l₁ ++ i :: l₂ ∧ s c l₁.toFinset i ≠ []

/-- Standing assumptions on a model: the heir of a defeated attacker is one of the defenders. -/
def HeirOK (M : Model V) : Prop :=
  ∀ c i a, a.targets.Nonempty → M.heir c i a ∈ a.targets

/-- A configuration in which active rulers have positive resources and the others none. -/
structure Good (c : Config V) : Prop where
  pos : ∀ j ∈ c.active, 0 < c.res j
  zero : ∀ j, j ∉ c.active → c.res j = 0

end SR01
