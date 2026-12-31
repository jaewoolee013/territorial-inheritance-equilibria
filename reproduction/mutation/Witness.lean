/- Witness: the changed statements of mutate.py marked F are false.  Each theorem proves the negation of one changed statement
from the main theorems, so a proof of the changed statement would contradict the package. -/
import SP01

open Finset Filter Topology

namespace SP01.Witness

open SR01 SR03 SR03.Mix SR06 SP01

/-- The choice of the smallest number. -/
def low (n : ℕ) (i : Fin n) (T : Finset (Fin n)) : Fin n := if h : T.Nonempty then T.min' h else i

theorem low_choice (n : ℕ) : Choice (low n) := by
  intro i T hT; show (if h : T.Nonempty then T.min' h else i) ∈ T; rw [dite_eq_left hT]; exact T.min'_mem hT

theorem half : (0:ℝ) < 1 / 2 ∧ (1:ℝ) / 2 < 1 ∧ (1:ℝ) / 2 ≤ 1 / 2 := by norm_num

/-- C07 with five in place of four. -/
theorem W1 : ¬ ∀ (L : LModel (Fin 5)) (c₀ : Config (Fin 5)), SR06.Rule L → SR06.Reg L.f → PoorRewarding L.f → L.G.Connected → Good c₀ → c₀.active.card ≤ 5 →
    ∃ σ, SR06.IsSPE L (c₀, ∅) σ := by
  intro H
  obtain ⟨G, r, hG, hr, h⟩ := lotS_none half.1 half.2.1 (le_refl 5) unif_dist
  exact h (H _ (start r) (lotS_rule unif_dist) (tullock_reg half.1) (tullock_poor half.1 half.2.1) hG (start_good hr) ((card_le_univ _).trans (by simp)))

theorem W2 : ¬ ∀ (M : Model (Fin 5)) (c₀ : Config (Fin 5)), Nice M → ContinuousOn M.f (Set.Ici 0) → Good c₀ → c₀.active.card ≤ 5 → ∃ σ, SR03.IsSPE M (c₀, ∅) σ := by
  intro H
  obtain ⟨G, r, hG, hr, h, -⟩ := gameS_none half.1 half.2.1 (le_refl 5) (low_choice 5)
  exact h (H _ (start r) (gameS_nice half.1 half.2.1 (low_choice 5) hG) (tullock_reg half.1).cont (start_good hr) ((card_le_univ _).trans (by simp)))

theorem five {P : Prop} (h : P ↔ 5 ≤ 4) : ¬ (P ↔ 5 ≤ 5) := fun k => absurd (h.1 (k.2 le_rfl)) (by norm_num)

/-- C08 with five in place of four, for every rule and every exponent. -/
theorem W3 {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) {χ : Fin 5 → Finset (Fin 5) → Fin 5} (hχ : Choice χ) :
    ¬ ((∀ (G : SimpleGraph (Fin 5)) (r : Fin 5 → ℝ), G.Connected → (∀ v, 0 < r v) → ∃ σ, SR03.IsSPE (gameS χ G (tullock γ)) (start r, ∅) σ) ↔ 5 ≤ 5) :=
  five (C08_boundary h0 h1 hχ)

/-- No failure for four rulers, for every rule of C08. -/
theorem W4 {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) {χ : Fin 4 → Finset (Fin 4) → Fin 4} (hχ : Choice χ) :
    ¬ ∃ G : SimpleGraph (Fin 4), G.Connected ∧ ∃ O : Set (Fin 4 → ℝ), IsOpen O ∧ O.Nonempty ∧ ∀ r ∈ O, (∀ v, 0 < r v) ∧
      (¬ ∃ σ, SR03.IsSPE (gameS χ G (tullock γ)) (start r, ∅) σ) ∧ (¬ ∃ σ, IsMixMPE (gameS χ G (tullock γ)) (start r) σ) ∧
      ¬ ∃ s, IsMPE (gameS χ G (tullock γ)) (start r) s := by
  rintro ⟨G, hG, O, -, ⟨r, hr⟩, h⟩
  exact (h r hr).2.1 ((C08_boundary h0 h1 hχ).2 le_rfl G r hG (h r hr).1)

theorem W5 {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) :
    ¬ ((∀ (G : SimpleGraph (Fin 5)) (r : Fin 5 → ℝ), G.Connected → (∀ v, 0 < r v) → ∃ σ, SR03.IsSPE (gameL G (tullock γ)) (start r, ∅) σ) ↔ 5 ≤ 5) :=
  five (C09_largest_stake 5 h0 h1)

theorem W6 {γ : ℝ} {φ : ℝ → ℝ → ℝ} (h0 : 0 < γ) (h1 : γ < 1) (hφ : Up φ ∨ Down φ) (hu : SR06.Unit φ) :
    ¬ ((∀ (G : SimpleGraph (Fin 5)) (r : Fin 5 → ℝ), G.Connected → (∀ v, 0 < r v) → ∃ σ, SR03.IsSPE (gameB φ G (tullock γ)) (start r, ∅) σ) ↔ 5 ≤ 5) :=
  five (C09_score 5 h0 h1 hφ hu)

/-- `score_open` for four rulers, richest ruler, ties by the smallest number. -/
theorem W7 {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) :
    ¬ ∃ G : SimpleGraph (Fin 4), G.Connected ∧ ∃ O : Set (Fin 4 → ℝ), IsOpen O ∧ O.Nonempty ∧ ∀ r ∈ O, (∀ v, 0 < r v) ∧
      ∀ M : Model (Fin 4), Nice M → HeirSp M → M.G = G → M.f = tullock γ → Score (fun r _ => r) min M →
        (¬ ∃ σ, SR03.IsSPE M (start r, ∅) σ) ∧ (¬ ∃ σ, IsMixMPE M (start r) σ) ∧ ¬ ∃ s, IsMPE M (start r) s := by
  rintro ⟨G, hG, O, -, ⟨r, hr⟩, h⟩
  obtain ⟨h2, h3⟩ := h r hr
  exact (h3 _ (gameB_nice h0 h1 hG) (gameB_sp unit_army) rfl rfl gameB_score).1 ((C09_score 4 h0 h1 (Or.inl up_rich) unit_army).2 le_rfl G r hG h2)

theorem W8 {γ : ℝ} {φ : ℝ → ℝ → ℝ} (h0 : 0 < γ) (h1 : γ < 1) (hφ : Up φ ∨ Down φ) :
    (∀ χ : Fin 5 → Finset (Fin 5) → Fin 5 → ℝ, Dist χ → ¬ ((∀ (G : SimpleGraph (Fin 5)) (r : Fin 5 → ℝ), G.Connected → (∀ v, 0 < r v) →
      ∃ σ, SR06.IsSPE (gameC φ χ G (tullock γ)) (start r, ∅) σ) ↔ 5 ≤ 5)) ∧
    ∀ χ : Fin 4 → Finset (Fin 4) → Fin 4 → ℝ, Dist χ → ¬ ∃ G : SimpleGraph (Fin 4), G.Connected ∧ ∃ O : Set (Fin 4 → ℝ), IsOpen O ∧
      (∃ r ∈ O, (∀ v, 0 < r v) ∧ ∑ v, r v = 1) ∧ ∀ r ∈ O, (∀ v, 0 < r v) → ∑ v, r v = 1 → ¬ ∃ σ, SR06.IsSPE (gameC φ χ G (tullock γ)) (start r, ∅) σ := by
  refine ⟨fun χ hχ => five (C09_draw h0 h1 hχ hφ), fun χ hχ => ?_⟩
  rintro ⟨G, hG, O, -, ⟨r, hr, hp, hs⟩, h⟩
  exact h r hr hp hs ((C09_draw h0 h1 hχ hφ).2 le_rfl G r hG hp)

theorem W9 {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) {χ : Fin 5 → Finset (Fin 5) → Fin 5 → ℝ} (hχ : Dist χ) :
    ¬ ((∀ (G : SimpleGraph (Fin 5)) (r : Fin 5 → ℝ), G.Connected → (∀ v, 0 < r v) → ∃ σ, SR06.IsSPE (lotS χ G (tullock γ)) (start r, ∅) σ) ↔ 5 ≤ 5) :=
  five (C10_boundary h0 h1 hχ)

theorem W10 {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) {χ : Fin 4 → Finset (Fin 4) → Fin 4 → ℝ} (hχ : Dist χ) :
    ¬ ∃ G : SimpleGraph (Fin 4), G.Connected ∧ ∃ O : Set (Fin 4 → ℝ), IsOpen O ∧ (∃ r ∈ O, (∀ v, 0 < r v) ∧ ∑ v, r v = 1) ∧
      ∀ r ∈ O, (∀ v, 0 < r v) → ∑ v, r v = 1 → ¬ ∃ σ, SR06.IsSPE (lotS χ G (tullock γ)) (start r, ∅) σ := by
  rintro ⟨G, hG, O, -, ⟨r, hr, hp, hs⟩, h⟩
  exact h r hr hp hs ((C10_boundary h0 h1 hχ).2 le_rfl G r hG hp)

/-- Existence without `Closed` (the hypothesis replaced by a repetition of `Lott`). -/
theorem W11 : ¬ ∀ (L : LModel (Fin 5)) (c₀ : Config (Fin 5)), Lott L → SR06.Reg L.f → Lott L → Good c₀ → ∃ σ, SR06.IsSPE L (c₀, ∅) σ := by
  intro H
  obtain ⟨G, r, -, hr, h⟩ := lotS_none half.1 half.2.1 (le_refl 5) unif_dist
  exact h (H _ (start r) (lotS_rule unif_dist).lott (tullock_reg half.1) (lotS_rule unif_dist).lott (start_good hr))

/-- The three rulers of a triangle, each with army one. -/
def tri : Config (Fin 3) := start fun _ => (1:ℝ)

theorem tri_good : Good tri := start_good fun _ => one_pos

theorem tri_nbr {i j : Fin 3} (h : i ≠ j) : Nbr (⊤ : SimpleGraph (Fin 3)) tri i j := ⟨h, i, j, rfl, rfl, h⟩

/-- Attacks of ruler 0 on 1 and 2 in which the stake against 1 vanishes. -/
theorem tri_conv (L : LModel (Fin 3)) (hL : L.G = ⊤) :
    AConv L (fun _ => tri) tri 0 (fun n : ℕ => two 1 2 1 (1 / ((n:ℝ) + 2))) {1, 2} (fun v => if v = 1 then 0 else 1) where
  conv := Conv.const tri_good
  good := tri_good
  valid n := by
    have := two_valid (L := L) (c := tri) (i := 0) (j := 1) (k := 2) (by rw [hL]; exact tri_nbr (by decide)) (by rw [hL]; exact tri_nbr (by decide)) (by decide)
      (mem_image.2 ⟨0, mem_univ _, rfl⟩) (x := 1 / ((n:ℝ) + 2)) ⟨by positivity, by
        show 1 / ((n:ℝ) + 2) < 1
        rw [div_lt_one (by positivity)]; have := (Nat.cast_nonneg n : (0:ℝ) ≤ n); linarith⟩
    exact this
  tar _ := rfl
  lim v _ := by
    have h : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 2)) atTop (𝓝 0) := by
      have := (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp (tendsto_add_atTop_nat 2)
      exact this.congr fun n => by simp
    show Tendsto (fun n : ℕ => if v = 1 then 1 / ((n:ℝ) + 2) else 1 - 1 / ((n:ℝ) + 2)) atTop (𝓝 (if v = 1 then 0 else 1))
    split_ifs
    · exact h
    · simpa using h.const_sub 1

/-- Equal probabilities under the label of the proportional lottery: not `Closed`. -/
theorem W12 (f : ℝ → ℝ) : ¬ Closed ({ G := ⊤, f := f, tag := fun _ i _ t => t = i, lot := fun _ _ b _ => 1 / (b.1.targets.card : ℝ) } : LModel (Fin 3)) := by
  intro H
  have h := (H.lim _ _ _ _ _ _ 0 (tri_conv _ rfl) fun _ => rfl).2 1 (by simp)
  have e : (limA ({1, 2} : Finset (Fin 3)) (fun v => if v = 1 then (0:ℝ) else 1)).targets = {2} := by
    ext v; fin_cases v <;> simp [limA]
  rw [ite_eq_right (by rw [e]; decide)] at h
  have k : (fun n : ℕ => 1 / (((two 1 2 1 (1 / ((n:ℝ) + 2)) : Attack (Fin 3)).targets.card : ℕ) : ℝ)) = fun _ => (1:ℝ) / 2 := by
    funext n; simp [two]
  have h' : Tendsto (fun _ : ℕ => (1:ℝ) / 2) atTop (𝓝 0) := by rw [← k]; exact h
  exact absurd (tendsto_nhds_unique h' tendsto_const_nhds) (by norm_num)

/-- `certain_jumps` with one neighbour: on two rulers the proportional lottery names the only target for certain and is `Closed`. -/
theorem W13 (f : ℝ → ℝ) : Lott (propL (⊤ : SimpleGraph (Fin 2)) f) ∧ Closed (propL (⊤ : SimpleGraph (Fin 2)) f) ∧ Good (start fun _ : Fin 2 => (1:ℝ)) ∧
    Nbr (⊤ : SimpleGraph (Fin 2)) (start fun _ => (1:ℝ)) 0 1 ∧
    ∀ a : Attack (Fin 2), a.Valid (⊤ : SimpleGraph (Fin 2)) (start fun _ => (1:ℝ)) 0 → (propL (⊤ : SimpleGraph (Fin 2)) f).tag (start fun _ => (1:ℝ)) 0 a 0 ∧
      ∀ h ∈ a.targets, (propL (⊤ : SimpleGraph (Fin 2)) f).lot (start fun _ => (1:ℝ)) 0 (a, 0) h = 0 ∨ (propL (⊤ : SimpleGraph (Fin 2)) f).lot (start fun _ => (1:ℝ)) 0 (a, 0) h = 1 := by
  refine ⟨prop_lott, prop_closed, start_good fun _ => one_pos, ⟨by decide, 0, 1, rfl, rfl, by simp⟩, fun a ha => ⟨rfl, fun h hh => Or.inr ?_⟩⟩
  have e : a.targets = {h} := by
    refine eq_singleton_iff_unique_mem.2 ⟨hh, fun k hk => ?_⟩
    have h1 := (ha.nbr k hk).1
    have h2 := (ha.nbr h hh).1
    omega
  show a.stake h / ∑ k ∈ a.targets, a.stake k = 1
  rw [e, sum_singleton, div_self (ha.pos h hh).ne']

/-- `certain_jumps` without certainty: two neighbours, one label, `Closed`. -/
theorem W14 (f : ℝ → ℝ) : Lott (propL (⊤ : SimpleGraph (Fin 3)) f) ∧ Closed (propL (⊤ : SimpleGraph (Fin 3)) f) ∧ Good tri ∧
    Nbr (⊤ : SimpleGraph (Fin 3)) tri 0 1 ∧ Nbr (⊤ : SimpleGraph (Fin 3)) tri 0 2 ∧ (1 : Fin 3) ≠ 2 ∧
    ∀ a : Attack (Fin 3), a.Valid (⊤ : SimpleGraph (Fin 3)) tri 0 → (propL (⊤ : SimpleGraph (Fin 3)) f).tag tri 0 a 0 ∧
      ∀ h ∈ a.targets, 0 ≤ (propL (⊤ : SimpleGraph (Fin 3)) f).lot tri 0 (a, 0) h :=
  ⟨prop_lott, prop_closed, tri_good, tri_nbr (by decide), tri_nbr (by decide), by decide, fun a ha => ⟨rfl, fun h hh => prop_lott.nn _ _ a 0 h ha rfl hh⟩⟩

theorem W15 {γ : ℝ} {φ : ℝ → ℝ → ℝ} (h0 : 0 < γ) (h1 : γ < 1) (hφ : SR06.Low φ) :
    ¬ ((∀ (G : SimpleGraph (Fin 5)) (r : Fin 5 → ℝ), G.Connected → (∀ v, 0 < r v) → ∃ σ, SR06.IsSPE (gameA φ G (tullock γ)) (start r, ∅) σ) ↔ 5 ≤ 5) :=
  five (C17_boundary h0 h1 hφ)

theorem W16 {γ : ℝ} {φ : ℝ → ℝ → ℝ} (h0 : 0 < γ) (h1 : γ < 1) (hφ : SR06.Low φ) :
    ¬ ∃ G : SimpleGraph (Fin 4), G.Connected ∧ ∃ O : Set (Fin 4 → ℝ), IsOpen O ∧ (∃ r ∈ O, (∀ v, 0 < r v) ∧ ∑ v, r v = 1) ∧
      ∀ r ∈ O, (∀ v, 0 < r v) → ∑ v, r v = 1 → ¬ ∃ σ, SR06.IsSPE (gameA φ G (tullock γ)) (start r, ∅) σ := by
  rintro ⟨G, hG, O, -, ⟨r, hr, hp, hs⟩, h⟩
  exact h r hr hp hs ((C17_boundary h0 h1 hφ).2 le_rfl G r hG hp)

/-- The game of C17 with the score "stake" is `Closed`, because it agrees with `maxL` on allowed labels. -/
theorem stake_closed {n : ℕ} (G : SimpleGraph (Fin n)) (f : ℝ → ℝ) : Closed (gameA (fun _ x => x) G f) := by
  have tag : ∀ (c : Config (Fin n)) i a t, (gameA (fun _ x => x) G f).tag c i a t ↔ (maxL G f).tag c i a t := fun c i a t => by
    show t ∈ best (fun _ x => x) c a ↔ _
    unfold best; rw [mem_filter]; rfl
  have lot : ∀ (c : Config (Fin n)) i a t h, (maxL G f).tag c i a t → (gameA (fun _ x => x) G f).lot c i (a, t) h = (maxL G f).lot c i (a, t) h := fun c i a t h ht => by
    have : t ∈ best (fun _ x => x) c a := (tag c i a t).2 ht
    show (if t ∈ best (fun _ x => x) c a then (if h = t then (1:ℝ) else 0) else _) = if h = t then (1:ℝ) else 0
    rw [ite_eq_left this]
  have M := max_closed (G := G) (f := f)
  refine ⟨fun C c i A S x t h ht => ?_, fun c i a t hc hv ht C hC n => (tag _ _ _ _).2 (M.near c i a t hc hv ((tag _ _ _ _).1 ht) C hC n)⟩
  have h' : AConv (maxL G f) C c i A S x := ⟨h.conv, h.good, h.valid, h.tar, h.lim⟩
  obtain ⟨h1, h2⟩ := M.lim C c i A S x t h' fun n => (tag _ _ _ _).1 (ht n)
  refine ⟨(tag _ _ _ _).2 h1, fun k hk => ?_⟩
  have := h2 k hk
  rw [← lot c i _ t k h1] at this
  exact this.congr fun n => (lot _ _ _ _ _ ((tag _ _ _ _).1 (ht n))).symm

/-- C17 with a score that rises with army and stake: false for the score "stake" and five rulers. -/
theorem W17 {γ : ℝ} (h0 : 0 < γ) : (∀ r r' x x' : ℝ, r < r' → x < x' → (fun _ x => x : ℝ → ℝ → ℝ) r x < (fun _ x => x : ℝ → ℝ → ℝ) r' x') ∧
    ¬ ((∀ (G : SimpleGraph (Fin 5)) (r : Fin 5 → ℝ), G.Connected → (∀ v, 0 < r v) → ∃ σ, SR06.IsSPE (gameA (fun _ x => x) G (tullock γ)) (start r, ∅) σ) ↔ 5 ≤ 4) :=
  ⟨fun _ _ _ _ _ h => h, fun h => absurd (h.1 fun G r _ hr => C11_closed gameA_rule.lott (tullock_reg h0) (stake_closed G _) (start_good hr)) (by norm_num)⟩

/-! ### The added modules -/

/-- Theorem 4 (iii) with four in place of five: every map and every vector of armies has an equilibrium. -/
theorem W18 {γ : ℝ} {φ : ℝ → ℝ → ℝ} (h0 : 0 < γ) (h1 : γ < 1) (hu : UnitP φ) :
    ¬ ∃ G : SimpleGraph (Fin 4), G.Connected ∧ ∃ O : Set (Fin 4 → ℝ), IsOpen O ∧ O.Nonempty ∧ ∀ r ∈ O, (∀ v, 0 < r v) ∧
      ∀ (L : LModel (Fin 4)) (h : Config (Fin 4) → Fin 4 → Attack (Fin 4) → Fin 4), L.G = G → L.f = tullock γ → Names h L → TopScore φ min G h → NoEquilibrium L (start r) := by
  rintro ⟨G, hG, O, -, ⟨r, hr⟩, h⟩
  obtain ⟨a, b⟩ := h r hr
  have hm : ∀ (c : Config (Fin 4)) (i : Fin 4) (a : Attack (Fin 4)), a.targets.Nonempty → topH φ c i a ∈ a.targets := fun c i a ha => (mem_filter.1 (topH_mem c i a ha)).1
  have R := certL_rule (G := G) (f := tullock γ) hm
  exact (b _ (topH φ) rfl rfl (certL_names hm topH_same) (topH_score hu)).spe (C07_paper R (certL_onTargets topH_same) (tullock_reg h0) (tullock_poor h0 h1) hG (start_good a)
    ((card_le_univ _).trans (by simp)))

/-- Theorem 4 (i) and Theorem 6 (i) for all games with the rule, five in place of four. -/
theorem W19 {γ : ℝ} {φ : ℝ → ℝ → ℝ} (h0 : 0 < γ) (h1 : γ < 1) (hφ : UpP φ ∨ DownP φ) (hu : UnitP φ) : ¬ (Guarantee 5 (sureQ (topH φ)) (tullock γ) ↔ 5 ≤ 5) :=
  five (R2_R6_boundary h0 h1 hφ hu)

theorem W20 {γ : ℝ} {φ : ℝ → ℝ → ℝ} (h0 : 0 < γ) (h1 : γ < 1) (hφ : LowP φ) : ¬ (Guarantee 5 (pickQ φ) (tullock γ) ↔ 5 ≤ 5) := five (R11_boundary h0 h1 hφ)

/-- R8 with the uniform draw in place of the proportional one. -/
theorem W21 : ¬ ∀ (L : LModel (Fin 5)) (r : Fin 5 → ℝ), Offers (lotQ unif) L → SR06.Reg L.f → (∀ v, 0 < r v) → ∃ σ, SR06.IsSPE L (start r, ∅) σ := by
  intro H
  have := (R9_boundary (n := 5) half.1 half.2.1 unif_dist).1 fun L r h1 h2 _ h4 => H L r h1 (h2 ▸ tullock_reg half.1) h4
  omega

/-- R7 with the smallest stake in place of the largest one. -/
theorem W22 : ¬ ∀ (L : LModel (Fin 5)) (r : Fin 5 → ℝ), Offers (pickQ fun _ x => -x) L → SR06.Reg L.f → (∀ v, 0 < r v) → ∃ σ, SR06.IsSPE L (start r, ∅) σ := by
  intro H
  have := (R11_boundary (n := 5) half.1 half.2.1 (φ := fun _ x => -x) fun _ _ _ _ _ _ _ h => neg_lt_neg h).1 fun L r h1 h2 _ h4 => H L r h1 (h2 ▸ tullock_reg half.1) h4
  omega

/-- R1 and R9: failure for four rulers. -/
theorem W23 {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) {ξ : Fin 4 → Finset (Fin 4) → Fin 4 → ℝ} (hξ : Dist ξ) : ¬ FailsSimplex 4 (lotQ ξ) (tullock γ) := by
  rintro ⟨G, hG, O, -, ⟨r, hr, hp, hs⟩, h⟩
  exact h r hr hp hs _ (lotS_offers hξ) rfl rfl ((R9_boundary h0 h1 hξ).2 le_rfl _ r (lotS_offers hξ) rfl hG hp)

end SP01.Witness
