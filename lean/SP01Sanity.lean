/- SP01Sanity: the hypotheses of the main theorems can be met, and the contrasts between rules hold on one map with one vector of armies.
Every statement here follows at once from `SP01Statements`; none of them is offered as a further result. -/
import SP01Statements

open Finset

namespace SP01

open SR01 SR03 SR03.Mix SR06

variable {γ : ℝ} {n : ℕ}

/-- The contest function `x ^ γ` meets the assumptions of C07 and C11. -/
theorem tullock_ok (h0 : 0 < γ) (h1 : γ < 1) : SR06.Reg (tullock γ) ∧ PoorRewarding (tullock γ) :=
  ⟨tullock_reg h0, tullock_poor h0 h1⟩

/-- There are rules of the kind treated in C08: the smallest number inherits. -/
theorem choice_ok (i0 : Fin n) : Choice (fun (_ : Fin n) (T : Finset (Fin n)) => if h : T.Nonempty then T.min' h else i0) := by
  intro i T hT
  show (if h : T.Nonempty then T.min' h else i0) ∈ T
  rw [dite_eq_left hT]
  exact T.min'_mem hT

/-- A certain heir, written as a lottery with the probabilities 0 and 1. -/
def sure (χ : Fin n → Finset (Fin n) → Fin n) : Fin n → Finset (Fin n) → Fin n → ℝ := fun i T h => if h = χ i T then 1 else 0

theorem sure_dist {χ : Fin n → Finset (Fin n) → Fin n} (hχ : Choice χ) : Dist (sure χ) where
  nn := fun i T h _ _ => by unfold sure; split_ifs <;> norm_num
  one := fun i T hT => by unfold sure; rw [sum_ite_eq' T (χ i T) (fun _ => (1:ℝ)), ite_eq_left (hχ i T hT)]

/-- The boundary for certain heirs also holds in the model with lotteries (compare C08, which uses the model with one heir). -/
theorem sure_boundary (h0 : 0 < γ) (h1 : γ < 1) {χ : Fin n → Finset (Fin n) → Fin n} (hχ : Choice χ) :
    (∀ (G : SimpleGraph (Fin n)) (r : Fin n → ℝ), G.Connected → (∀ v, 0 < r v) →
      ∃ σ, SR06.IsSPE (lotS (sure χ) G (tullock γ)) (start r, ∅) σ) ↔ n ≤ 4 :=
  C10_boundary h0 h1 (sure_dist hχ)

/-- The assumption of C11 is met by the lottery in proportion to the stakes. -/
theorem closed_ok (G : SimpleGraph (Fin n)) (f : ℝ → ℝ) : Lott (propL G f) ∧ Closed (propL G f) := ⟨prop_lott, prop_closed⟩

/-- A certain heir is never `Closed` on a map in which some ruler has two neighbours. -/
theorem sure_not_closed {χ : Fin n → Finset (Fin n) → Fin n} (hχ : Choice χ) {G : SimpleGraph (Fin n)} {f : ℝ → ℝ} {i j k : Fin n}
    (hj : G.Adj i j) (hk : G.Adj i k) (jk : j ≠ k) : ¬ Closed (lotS (sure χ) G f) := by
  refine C11_certain_jumps (c := start fun _ => (1:ℝ)) (i := i) (j := j) (k := k) (t := i) (lotS_rule (sure_dist hχ)).lott
    (start_good fun _ => one_pos) (mem_image.2 ⟨i, mem_univ _, rfl⟩) ⟨hj.ne, i, j, rfl, rfl, hj⟩ ⟨hk.ne, i, k, rfl, rfl, hk⟩ jk (fun _ _ => trivial) ?_
  intro a _ h _
  show sure χ i a.targets h = 0 ∨ sure χ i a.targets h = 1
  unfold sure; split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Equal probabilities (C10) against probabilities in proportion to the stakes (C11): one map, one vector of armies. -/
theorem contrast_draws (h0 : 0 < γ) (h1 : γ < 1) (hn : 5 ≤ n) : ∃ (G : SimpleGraph (Fin n)) (r : Fin n → ℝ), G.Connected ∧ (∀ v, 0 < r v) ∧
    (¬ ∃ σ, SR06.IsSPE (lotS unif G (tullock γ)) (start r, ∅) σ) ∧ ∃ σ, SR06.IsSPE (propL G (tullock γ)) (start r, ∅) σ := by
  obtain ⟨G, r, hG, hr, h⟩ := lotS_none h0 h1 hn unif_dist
  exact ⟨G, r, hG, hr, h, C11_proportional G (tullock_reg h0) hr⟩

/-- The largest stake inherits: ties by the smallest number (C09) or by a fair draw (C09) against ties named by the attacker (C11). -/
theorem contrast_ties (h0 : 0 < γ) (h1 : γ < 1) (hn : 5 ≤ n) :
    (∃ (G : SimpleGraph (Fin n)) (r : Fin n → ℝ), G.Connected ∧ (∀ v, 0 < r v) ∧
      (¬ ∃ σ, SR03.IsSPE (gameL G (tullock γ)) (start r, ∅) σ) ∧ ∃ σ, SR06.IsSPE (maxL G (tullock γ)) (start r, ∅) σ) ∧
    ∃ (G : SimpleGraph (Fin n)) (r : Fin n → ℝ), G.Connected ∧ (∀ v, 0 < r v) ∧
      (¬ ∃ σ, SR06.IsSPE (gameC (fun _ x => x) unif G (tullock γ)) (start r, ∅) σ) ∧ ∃ σ, SR06.IsSPE (maxL G (tullock γ)) (start r, ∅) σ := by
  constructor
  · obtain ⟨G, hG, O, -, ⟨r, hr⟩, o3⟩ := gameL_open (n := n) h0 h1 hn
    exact ⟨G, r, hG, (o3 r hr).1, (o3 r hr).2.1, C11_largest_named G (tullock_reg h0) (o3 r hr).1⟩
  · obtain ⟨G, hG, O, -, ⟨r, hr, hp, hs⟩, o3⟩ := C09_draw_open (n := n) (φ := fun _ x => x) h0 h1 hn unif_dist (Or.inr down_large)
    exact ⟨G, r, hG, hp, o3 r hr hp hs, C11_largest_named G (tullock_reg h0) hp⟩

/-- The boundary read at four and at five rulers. -/
theorem four_five (h0 : 0 < γ) (h1 : γ < 1) {χ : Fin 4 → Finset (Fin 4) → Fin 4} (hχ : Choice χ) {χ' : Fin 5 → Finset (Fin 5) → Fin 5} (hχ' : Choice χ') :
    (∀ (G : SimpleGraph (Fin 4)) (r : Fin 4 → ℝ), G.Connected → (∀ v, 0 < r v) → ∃ σ, SR03.IsSPE (gameS χ G (tullock γ)) (start r, ∅) σ) ∧
    ¬ ∀ (G : SimpleGraph (Fin 5)) (r : Fin 5 → ℝ), G.Connected → (∀ v, 0 < r v) → ∃ σ, SR03.IsSPE (gameS χ' G (tullock γ)) (start r, ∅) σ :=
  ⟨(C08_boundary h0 h1 hχ).2 le_rfl, fun h => absurd ((C08_boundary h0 h1 hχ').1 h) (by norm_num)⟩

end SP01
