/- SP01Statements: the main theorems, restated in full.

Every theorem below repeats the complete statement of a theorem that is proved in the modules `SR06*` and is proved by that theorem alone.
No mathematics is added here.  The file has two uses.  A reader finds all hypotheses in one place, and a change of a statement in a source
module makes this file fail to compile.  The names carry the labels C07 to C11 and C17 used in the paper.

Standing conventions (definitions in `SR01Defs`, `SR03V`, `SR06A`):
* `Model V` is the game with one heir for every attack, `SR03.IsSPE` its pure subgame perfect equilibria with memory;
* `LModel V` is the game with labels on attacks and a lottery of nature for the heir, `SR06.IsSPE` its pure subgame perfect equilibria
  with memory;
* `start r` is the initial state in which every vertex is a ruler with army `r v`;
* `tullock γ x = x ^ γ`. -/
import SR06ZS
import SR06ZL

open Finset

namespace SP01

open SR01 SR03 SR03.Mix SR06

/-! ### C07: at most four rulers -/

/-- C07, games with labels and lotteries. -/
theorem C07_lottery {V : Type} [Fintype V] [DecidableEq V] {L : LModel V} {c₀ : Config V}
    (R : SR06.Rule L) (hf : SR06.Reg L.f) (hp : PoorRewarding L.f) (hG : L.G.Connected)
    (h0 : Good c₀) (h4 : c₀.active.card ≤ 4) :
    ∃ σ, SR06.IsSPE L (c₀, ∅) σ :=
  SR06.exists_spe_le_four R hf hp hG h0 h4

/-- C07, games with one heir for every attack. -/
theorem C07_deterministic {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c₀ : Config V}
    (N : Nice M) (hcont : ContinuousOn M.f (Set.Ici 0)) (h0 : Good c₀) (h4 : c₀.active.card ≤ 4) :
    ∃ σ, SR03.IsSPE M (c₀, ∅) σ :=
  SR06.exists_spe_le_four' N hcont h0 h4

/-! ### C08: the heir depends on the loser and on the set of attacked rulers -/

theorem C08_boundary {γ : ℝ} {n : ℕ} (h0 : 0 < γ) (h1 : γ < 1)
    {χ : Fin n → Finset (Fin n) → Fin n} (hχ : Choice χ) :
    (∀ (G : SimpleGraph (Fin n)) (r : Fin n → ℝ), G.Connected → (∀ v, 0 < r v) →
      ∃ σ, SR03.IsSPE (gameS χ G (tullock γ)) (start r, ∅) σ) ↔ n ≤ 4 :=
  SR06.gameS_exists_spe_iff h0 h1 hχ

/-- C08, full-dimensional open failure, `γ ≥ 1/2`. -/
theorem C08_open_half {γ : ℝ} {n : ℕ} (h0 : 0 < γ) (h1 : γ < 1) (h2 : 1 / 2 ≤ γ) (hn : 5 ≤ n)
    {χ : Fin n → Finset (Fin n) → Fin n} (hχ : Choice χ) :
    ∃ G : SimpleGraph (Fin n), G.Connected ∧ ∃ O : Set (Fin n → ℝ), IsOpen O ∧ O.Nonempty ∧ ∀ r ∈ O, (∀ v, 0 < r v) ∧
      (¬ ∃ σ, SR03.IsSPE (gameS χ G (tullock γ)) (start r, ∅) σ) ∧
      (¬ ∃ σ, IsMixMPE (gameS χ G (tullock γ)) (start r) σ) ∧
      ¬ ∃ s, IsMPE (gameS χ G (tullock γ)) (start r) s :=
  SR06.gameS_open h0 h1 h2 hn hχ

/-- C08, full-dimensional open failure, six or more rulers. -/
theorem C08_open_six {γ : ℝ} {n : ℕ} (h0 : 0 < γ) (h1 : γ < 1) (hn : 6 ≤ n)
    {χ : Fin n → Finset (Fin n) → Fin n} (hχ : Choice χ) :
    ∃ G : SimpleGraph (Fin n), G.Connected ∧ ∃ O : Set (Fin n → ℝ), IsOpen O ∧ O.Nonempty ∧ ∀ r ∈ O, (∀ v, 0 < r v) ∧
      (¬ ∃ σ, SR03.IsSPE (gameS χ G (tullock γ)) (start r, ∅) σ) ∧
      (¬ ∃ σ, IsMixMPE (gameS χ G (tullock γ)) (start r) σ) ∧
      ¬ ∃ s, IsMPE (gameS χ G (tullock γ)) (start r) s :=
  SR06.gameS_open_all h0 h1 hn hχ

/-! ### C09: the highest score inherits -/

/-- C09, the largest stake inherits, ties by the smallest number. -/
theorem C09_largest_stake {γ : ℝ} (n : ℕ) (h0 : 0 < γ) (h1 : γ < 1) :
    (∀ (G : SimpleGraph (Fin n)) (r : Fin n → ℝ), G.Connected → (∀ v, 0 < r v) →
      ∃ σ, SR03.IsSPE (gameL G (tullock γ)) (start r, ∅) σ) ↔ n ≤ 4 :=
  SR06.gameL_exists_spe_iff n h0 h1

/-- C09, scores that do not depend on the unit of measurement, ties by the smallest number. -/
theorem C09_score {γ : ℝ} {φ : ℝ → ℝ → ℝ} (n : ℕ) (h0 : 0 < γ) (h1 : γ < 1) (hφ : Up φ ∨ Down φ) (hu : SR06.Unit φ) :
    (∀ (G : SimpleGraph (Fin n)) (r : Fin n → ℝ), G.Connected → (∀ v, 0 < r v) →
      ∃ σ, SR03.IsSPE (gameB φ G (tullock γ)) (start r, ∅) σ) ↔ n ≤ 4 :=
  SR06.gameB_exists_spe_iff n h0 h1 hφ hu

/-- C09, full-dimensional open failure for every game with a score, ties between two rulers decided by a symmetric choice `τ`. -/
theorem C09_score_open {γ : ℝ} {n : ℕ} {φ : ℝ → ℝ → ℝ} {τ : Fin n → Fin n → Fin n}
    (h0 : 0 < γ) (h1 : γ < 1) (hn : 5 ≤ n) (hφ : Up φ ∨ Down φ)
    (hτ : ∀ x y, x ≠ y → τ x y = x ∨ τ x y = y) (hs : ∀ x y, τ x y = τ y x) :
    ∃ G : SimpleGraph (Fin n), G.Connected ∧ ∃ O : Set (Fin n → ℝ), IsOpen O ∧ O.Nonempty ∧ ∀ r ∈ O, (∀ v, 0 < r v) ∧
      ∀ M : Model (Fin n), Nice M → HeirSp M → M.G = G → M.f = tullock γ → Score φ τ M →
        (¬ ∃ σ, SR03.IsSPE M (start r, ∅) σ) ∧ (¬ ∃ σ, IsMixMPE M (start r) σ) ∧ ¬ ∃ s, IsMPE M (start r) s :=
  SR06.score_open h0 h1 hn hφ hτ hs

/-- C09, richest, poorest, largest stake, smallest stake; ties by the smallest number. -/
theorem C09_four_rules {γ : ℝ} (n : ℕ) (h0 : 0 < γ) (h1 : γ < 1) :
    ∀ φ ∈ ({fun r _ => r, fun r _ => -r, fun _ x => x, fun _ x => -x} : Set (ℝ → ℝ → ℝ)),
      ((∀ (G : SimpleGraph (Fin n)) (r : Fin n → ℝ), G.Connected → (∀ v, 0 < r v) →
        ∃ σ, SR03.IsSPE (gameB φ G (tullock γ)) (start r, ∅) σ) ↔ n ≤ 4) :=
  SR06.four_rules n h0 h1

/-- C09, ties decided by a lottery of nature. -/
theorem C09_draw {γ : ℝ} {n : ℕ} {χ : Fin n → Finset (Fin n) → Fin n → ℝ} {φ : ℝ → ℝ → ℝ}
    (h0 : 0 < γ) (h1 : γ < 1) (hχ : Dist χ) (hφ : Up φ ∨ Down φ) :
    (∀ (G : SimpleGraph (Fin n)) (r : Fin n → ℝ), G.Connected → (∀ v, 0 < r v) →
      ∃ σ, SR06.IsSPE (gameC φ χ G (tullock γ)) (start r, ∅) σ) ↔ n ≤ 4 :=
  SR06.gameC_exists_spe_iff h0 h1 hχ hφ

/-- C09, ties decided by a lottery of nature: failure on a relatively open set of armies with total 1. -/
theorem C09_draw_open {γ : ℝ} {n : ℕ} {χ : Fin n → Finset (Fin n) → Fin n → ℝ} {φ : ℝ → ℝ → ℝ}
    (h0 : 0 < γ) (h1 : γ < 1) (hn : 5 ≤ n) (hχ : Dist χ) (hφ : Up φ ∨ Down φ) :
    ∃ G : SimpleGraph (Fin n), G.Connected ∧ ∃ O : Set (Fin n → ℝ), IsOpen O ∧
      (∃ r ∈ O, (∀ v, 0 < r v) ∧ ∑ v, r v = 1) ∧
      ∀ r ∈ O, (∀ v, 0 < r v) → ∑ v, r v = 1 → ¬ ∃ σ, SR06.IsSPE (gameC φ χ G (tullock γ)) (start r, ∅) σ :=
  SR06.gameC_open h0 h1 hn hχ hφ

/-- C09, richest, poorest, largest stake, smallest stake; a fair draw at ties. -/
theorem C09_four_draws {γ : ℝ} (n : ℕ) (h0 : 0 < γ) (h1 : γ < 1) :
    ∀ φ ∈ ({fun r _ => r, fun r _ => -r, fun _ x => x, fun _ x => -x} : Set (ℝ → ℝ → ℝ)),
      ((∀ (G : SimpleGraph (Fin n)) (r : Fin n → ℝ), G.Connected → (∀ v, 0 < r v) →
        ∃ σ, SR06.IsSPE (gameC φ unif G (tullock γ)) (start r, ∅) σ) ↔ n ≤ 4) :=
  SR06.four_draws n h0 h1

/-! ### C10: a lottery whose probabilities depend on the loser and on the set of attacked rulers -/

theorem C10_boundary {γ : ℝ} {n : ℕ} {χ : Fin n → Finset (Fin n) → Fin n → ℝ} (h0 : 0 < γ) (h1 : γ < 1) (hχ : Dist χ) :
    (∀ (G : SimpleGraph (Fin n)) (r : Fin n → ℝ), G.Connected → (∀ v, 0 < r v) →
      ∃ σ, SR06.IsSPE (lotS χ G (tullock γ)) (start r, ∅) σ) ↔ n ≤ 4 :=
  SR06.lotS_exists_spe_iff h0 h1 hχ

/-- C10, equal probabilities. -/
theorem C10_uniform {γ : ℝ} {n : ℕ} (h0 : 0 < γ) (h1 : γ < 1) :
    (∀ (G : SimpleGraph (Fin n)) (r : Fin n → ℝ), G.Connected → (∀ v, 0 < r v) →
      ∃ σ, SR06.IsSPE (lotS unif G (tullock γ)) (start r, ∅) σ) ↔ n ≤ 4 :=
  SR06.unif_exists_spe_iff h0 h1

/-- C10, failure on a relatively open set of armies with total 1, `γ ≥ 1/2`. -/
theorem C10_open_half {γ : ℝ} {n : ℕ} {χ : Fin n → Finset (Fin n) → Fin n → ℝ}
    (h0 : 0 < γ) (h1 : γ < 1) (h2 : 1 / 2 ≤ γ) (hn : 5 ≤ n) (hχ : Dist χ) :
    ∃ G : SimpleGraph (Fin n), G.Connected ∧ ∃ O : Set (Fin n → ℝ), IsOpen O ∧
      (∃ r ∈ O, (∀ v, 0 < r v) ∧ ∑ v, r v = 1) ∧
      ∀ r ∈ O, (∀ v, 0 < r v) → ∑ v, r v = 1 → ¬ ∃ σ, SR06.IsSPE (lotS χ G (tullock γ)) (start r, ∅) σ :=
  SR06.lotS_open h0 h1 h2 hn hχ

/-- C10, failure on a relatively open set of armies with total 1, six or more rulers. -/
theorem C10_open_six {γ : ℝ} {n : ℕ} {χ : Fin n → Finset (Fin n) → Fin n → ℝ}
    (h0 : 0 < γ) (h1 : γ < 1) (hn : 6 ≤ n) (hχ : Dist χ) :
    ∃ G : SimpleGraph (Fin n), G.Connected ∧ ∃ O : Set (Fin n → ℝ), IsOpen O ∧
      (∃ r ∈ O, (∀ v, 0 < r v) ∧ ∑ v, r v = 1) ∧
      ∀ r ∈ O, (∀ v, 0 < r v) → ∑ v, r v = 1 → ¬ ∃ σ, SR06.IsSPE (lotS χ G (tullock γ)) (start r, ∅) σ :=
  SR06.lotS_open_all h0 h1 hn hχ

/-! ### C11: rules without jumps -/

/-- C11, `Closed` is sufficient (it is not claimed to be necessary). -/
theorem C11_closed {V : Type} [Fintype V] [DecidableEq V] {L : LModel V} {c₀ : Config V}
    (hM : Lott L) (hf : SR06.Reg L.f) (hL : Closed L) (h0 : Good c₀) :
    ∃ σ, SR06.IsSPE L (c₀, ∅) σ :=
  SR06.exists_spe hM hf hL h0

/-- C11, lottery in proportion to the stakes. -/
theorem C11_proportional {n : ℕ} (G : SimpleGraph (Fin n)) {f : ℝ → ℝ} (hf : SR06.Reg f) {r : Fin n → ℝ} (hr : ∀ v, 0 < r v) :
    ∃ σ, SR06.IsSPE (propL G f) (start r, ∅) σ :=
  SR06.prop_exists G hf hr

/-- C11, the largest stake inherits and the attacker names the heir among equals. -/
theorem C11_largest_named {n : ℕ} (G : SimpleGraph (Fin n)) {f : ℝ → ℝ} (hf : SR06.Reg f) {r : Fin n → ℝ} (hr : ∀ v, 0 < r v) :
    ∃ σ, SR06.IsSPE (maxL G f) (start r, ∅) σ :=
  SR06.max_exists G hf hr

/-- C11, a rule that names one heir for certain is not `Closed`, if the attacker has two neighbours and one label is allowed on all his attacks. -/
theorem C11_certain_jumps {V : Type} [Fintype V] [DecidableEq V] {L : LModel V} {c : Config V} {i j k t : V}
    (hL : Lott L) (hc : Good c) (hi : i ∈ c.active) (hj : Nbr L.G c i j) (hk : Nbr L.G c i k) (jk : j ≠ k)
    (ht : ∀ a, a.Valid L.G c i → L.tag c i a t)
    (h01 : ∀ a, a.Valid L.G c i → ∀ h ∈ a.targets, L.lot c i (a, t) h = 0 ∨ L.lot c i (a, t) h = 1) :
    ¬ Closed L :=
  SR06.certain_jumps hL hc hi hj hk jk ht h01

/-! ### C17: the attacker decides ties, the score falls in army and stake -/

theorem C17_boundary {γ : ℝ} {n : ℕ} {φ : ℝ → ℝ → ℝ} (h0 : 0 < γ) (h1 : γ < 1) (hφ : SR06.Low φ) :
    (∀ (G : SimpleGraph (Fin n)) (r : Fin n → ℝ), G.Connected → (∀ v, 0 < r v) →
      ∃ σ, SR06.IsSPE (gameA φ G (tullock γ)) (start r, ∅) σ) ↔ n ≤ 4 :=
  SR06.gameA_exists_spe_iff h0 h1 hφ

/-- C17, failure on a relatively open set of armies with total 1. -/
theorem C17_open {γ : ℝ} {n : ℕ} {φ : ℝ → ℝ → ℝ} (h0 : 0 < γ) (h1 : γ < 1) (hn : 5 ≤ n) (h : 1 / 2 ≤ γ ∨ 6 ≤ n) (hφ : SR06.Low φ) :
    ∃ G : SimpleGraph (Fin n), G.Connected ∧ ∃ O : Set (Fin n → ℝ), IsOpen O ∧
      (∃ r ∈ O, (∀ v, 0 < r v) ∧ ∑ v, r v = 1) ∧
      ∀ r ∈ O, (∀ v, 0 < r v) → ∑ v, r v = 1 → ¬ ∃ σ, SR06.IsSPE (gameA φ G (tullock γ)) (start r, ∅) σ :=
  SR06.gameA_open h0 h1 hn h hφ

/-- C17, the poorest attacked ruler, the attacked ruler with the smallest stake. -/
theorem C17_two_rules {γ : ℝ} (n : ℕ) (h0 : 0 < γ) (h1 : γ < 1) :
    ∀ φ ∈ ({fun r _ => -r, fun _ x => -x} : Set (ℝ → ℝ → ℝ)),
      ((∀ (G : SimpleGraph (Fin n)) (r : Fin n → ℝ), G.Connected → (∀ v, 0 < r v) →
        ∃ σ, SR06.IsSPE (gameA φ G (tullock γ)) (start r, ∅) σ) ↔ n ≤ 4) :=
  SR06.two_choices n h0 h1

end SP01
