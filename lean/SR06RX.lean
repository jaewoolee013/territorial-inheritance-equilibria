/- SR06RX: **rules that compare the attacked rulers by army and stake.** The land goes to the attacked ruler with the highest score `φ army stake`.  If the score rises with the army and falls with the stake (richest attacked ruler,
smallest stake), or the other way round (poorest attacked ruler, largest stake), an equilibrium with memory is guaranteed exactly up to four rulers, for every exponent below one, and the failure holds on open sets of armies. -/
import SR06RV
import SR06RW
import SR06X

open Finset Filter Topology

namespace SR06

open Real SR01 SR03 SR03.Mix SR04 SR05

variable {γ : ℝ} {n : ℕ} {φ : ℝ → ℝ → ℝ} {τ : Fin n → Fin n → Fin n} {M : Model (Fin n)}

/-- After a total defeat the land goes to an attacked ruler with the highest score; between two attacked rulers with equal scores `τ` decides. -/
structure Score (φ : ℝ → ℝ → ℝ) (τ : Fin n → Fin n → Fin n) (M : Model (Fin n)) : Prop where
  top : ∀ c i a, a.targets.Nonempty → M.heir c i a ∈ a.targets ∧ ∀ t ∈ a.targets, φ (c.res t) (a.stake t) ≤ φ (c.res (M.heir c i a)) (a.stake (M.heir c i a))
  tie : ∀ c i a x y, x ≠ y → a.targets = {x, y} → φ (c.res x) (a.stake x) = φ (c.res y) (a.stake y) → M.heir c i a = τ x y

/-- The score rises with the army and falls with the stake (weakly in each, strictly in both together). -/
def Up (φ : ℝ → ℝ → ℝ) : Prop := (∀ r r' x x', r' < r → x < x' → φ r' x' < φ r x) ∧ ∀ r r' x x', r ≤ r' → x' ≤ x → φ r x ≤ φ r' x'

/-- The score falls with the army and rises with the stake. -/
def Down (φ : ℝ → ℝ → ℝ) : Prop := (∀ r r' x x', r < r' → x' < x → φ r' x' < φ r x) ∧ ∀ r r' x x', r' ≤ r → x ≤ x' → φ r x ≤ φ r' x'

/-- The order of the scores does not depend on the unit of measurement. -/
def Unit (φ : ℝ → ℝ → ℝ) : Prop := ∀ t > 0, ∀ r r' x x', φ (t * r) (t * x) ≤ φ (t * r') (t * x') ↔ φ r x ≤ φ r' x'

theorem Score.two (L : Score φ τ M) {j k m : Fin n} (km : k ≠ m) (ht : τ k m = m) {c : Config (Fin n)} {a : Attack (Fin n)} (e : a.targets = {k, m}) :
    (φ (c.res m) (a.stake m) < φ (c.res k) (a.stake k) → M.heir c j a = k) ∧ (φ (c.res k) (a.stake k) ≤ φ (c.res m) (a.stake m) → M.heir c j a = m) := by
  have hk : k ∈ a.targets := by rw [e]; simp
  have hm : m ∈ a.targets := by rw [e]; simp
  obtain ⟨h1, h2⟩ := L.top c j a ⟨k, hk⟩
  have h3 : M.heir c j a = k ∨ M.heir c j a = m := by rw [e] at h1; simpa using h1
  constructor
  · intro hlt
    rcases h3 with h3 | h3
    · exact h3
    · have := h2 k hk; rw [h3] at this; linarith
  · intro hle
    rcases hle.eq_or_lt with h | h
    · rw [L.tie c j a k m km e h, ht]
    · rcases h3 with h3 | h3
      · have := h2 m hm; rw [h3] at this; linarith
      · exact h3

theorem Score.rich (L : Score φ τ M) (hφ : Up φ) {i j k m : Fin n} (km : k ≠ m) (ht : τ k m = m) (c : Config (Fin n)) : RichR M c i j k m := by
  intro a _ _ e
  have ek : SR04.stk a k = a.stake k := by rw [SR04.stk, ite_eq_left (by rw [e]; simp)]
  have em : SR04.stk a m = a.stake m := by rw [SR04.stk, ite_eq_left (by rw [e]; simp)]
  obtain ⟨h1, h2⟩ := L.two (c := c) (j := j) km ht e
  rw [ek, em]
  exact ⟨fun x y => h1 (hφ.1 _ _ _ _ x y), fun x y => h2 (hφ.2 _ _ _ _ x y)⟩

theorem Score.poor (L : Score φ τ M) (hφ : Down φ) {i j k m : Fin n} (km : k ≠ m) (ht : τ k m = m) (c : Config (Fin n)) : PoorR M c i j k m := by
  intro a _ _ e
  have ek : SR04.stk a k = a.stake k := by rw [SR04.stk, ite_eq_left (by rw [e]; simp)]
  have em : SR04.stk a m = a.stake m := by rw [SR04.stk, ite_eq_left (by rw [e]; simp)]
  obtain ⟨h1, h2⟩ := L.two (c := c) (j := j) km ht e
  rw [ek, em]
  exact ⟨fun x y => h1 (hφ.1 _ _ _ _ x y), fun x y => h2 (hφ.2 _ _ _ _ x y)⟩

/-- **No guarantee for five or more rulers under any score of these two kinds**, whatever decides ties, for every exponent below one and on an open set of armies. -/
theorem score_open (h0 : 0 < γ) (h1 : γ < 1) (hn : 5 ≤ n) (hφ : Up φ ∨ Down φ) (hτ : ∀ x y, x ≠ y → τ x y = x ∨ τ x y = y) (hs : ∀ x y, τ x y = τ y x) :
    ∃ G : SimpleGraph (Fin n), G.Connected ∧ ∃ O : Set (Fin n → ℝ), IsOpen O ∧ O.Nonempty ∧ ∀ r ∈ O, (∀ v, 0 < r v) ∧ ∀ M : Model (Fin n), Nice M → HeirSp M → M.G = G → M.f = tullock γ →
      Score φ τ M → (¬ ∃ σ, SR03.IsSPE M (start r, ∅) σ) ∧ (¬ ∃ σ, IsMixMPE M (start r) σ) ∧ ¬ ∃ s, IsMPE M (start r) s := by
  have ne : ∀ a b : Fin 5, a ≠ b → Fin.castLE hn a ≠ Fin.castLE hn b := fun a b h h' => h (Fin.castLE_injective hn h')
  obtain ⟨o, u, m, ou, om, um, t1, t2⟩ := two_ties τ hτ hs (ne 0 1 (by decide)) (ne 0 2 (by decide)) (ne 0 3 (by decide)) (ne 1 2 (by decide)) (ne 1 3 (by decide)) (ne 2 3 (by decide))
  obtain ⟨G, e, q, hG, B, hc, hq, rfl, rfl, rfl⟩ := named_fork hn ou om um
  rcases hφ with hφ | hφ
  · obtain ⟨x0, p0, s0, hN⟩ := rich_none h0 h1
    exact ⟨G, hG, open_none B hc hq (R := Score φ τ) p0 s0 (hN.mono fun x hx sx M N hf hR K c Y F five => hx sx Y F N hf (fun c' => ⟨hR.rich hφ om t1 c', hR.rich hφ um t2 c'⟩) five)⟩
  · obtain ⟨x0, p0, s0, hN⟩ := poor_none h0 h1
    exact ⟨G, hG, open_none B hc hq (R := Score φ τ) p0 s0 (hN.mono fun x hx sx M N hf hR K c Y F five => hx sx Y F N hf (fun c' => ⟨hR.poor hφ om t1 c', hR.poor hφ um t2 c'⟩) five)⟩

/-- The attacked rulers with the highest score. -/
noncomputable def best (φ : ℝ → ℝ → ℝ) (c : Config (Fin n)) (a : Attack (Fin n)) : Finset (Fin n) :=
  a.targets.filter fun j => ∀ t ∈ a.targets, φ (c.res t) (a.stake t) ≤ φ (c.res j) (a.stake j)

/-- The game with the rule "the highest score inherits, the smallest number among equals". -/
noncomputable def gameB (φ : ℝ → ℝ → ℝ) (G : SimpleGraph (Fin n)) (f : ℝ → ℝ) : Model (Fin n) where
  G := G
  f := f
  heir c i a := if h : (best φ c a).Nonempty then (best φ c a).min' h else i
  allow _ _ _ := True

variable {G : SimpleGraph (Fin n)} {f : ℝ → ℝ}

theorem best_ne (c : Config (Fin n)) (a : Attack (Fin n)) (h : a.targets.Nonempty) : (best φ c a).Nonempty := by
  obtain ⟨j, h1, h2⟩ := exists_max_image a.targets (fun j => φ (c.res j) (a.stake j)) h
  exact ⟨j, mem_filter.2 ⟨h1, h2⟩⟩

theorem gameB_heir (c : Config (Fin n)) (i : Fin n) (a : Attack (Fin n)) (h : (best φ c a).Nonempty) : (gameB φ G f).heir c i a = (best φ c a).min' h := by
  show (if h : _ then _ else _) = _
  rw [dite_eq_left h]

theorem gameB_score : Score φ min (gameB φ G f) := by
  refine ⟨fun c i a h => ?_, fun c i a x y hxy e hs => ?_⟩
  · rw [gameB_heir c i a (best_ne c a h)]
    exact mem_filter.1 (min'_mem _ _)
  · have key : best φ c a = {x, y} := by
      unfold best
      rw [e]; ext j
      simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · exact fun h => h.1
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, by rintro t (rfl | rfl); exacts [le_rfl, hs.ge]⟩
        · exact ⟨Or.inr rfl, by rintro t (rfl | rfl); exacts [hs.le, le_rfl]⟩
    have ne : (best φ c a).Nonempty := by rw [key]; simp
    rw [gameB_heir c i a ne]
    have : ∀ (S : Finset (Fin n)) (hS : S.Nonempty), S = {x, y} → S.min' hS = min x y := by
      rintro S hS rfl
      refine le_antisymm (le_min (min'_le _ _ (by simp)) (min'_le _ _ (by simp))) (le_min' _ _ _ fun t ht => ?_)
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact min_le_left _ _
      · exact min_le_right _ _
    exact this _ ne key

theorem gameB_nice (h0 : 0 < γ) (h1 : γ < 1) (hG : G.Connected) : Nice (gameB φ G (tullock γ)) :=
  ⟨fun c i a h => (gameB_score.top c i a h).1, hG, tullock_poor h0 h1, by show tullock γ 0 = 0; rw [tullock_app]; exact zero_rpow h0.ne', fun _ _ _ => trivial⟩

theorem gameB_sp (hφ : Unit φ) : HeirSp (gameB φ G f) := by
  intro t ht c i a
  have : best φ (sc t c) (sa t a) = best φ c a := by
    show (a.targets.filter fun j => ∀ s ∈ a.targets, φ (t * c.res s) (t * a.stake s) ≤ φ (t * c.res j) (t * a.stake j)) = _
    simp only [hφ t ht]; rfl
  show (if h : _ then _ else _) = (if h : _ then _ else _)
  simp only [this]

/-- **The highest score inherits: a pure subgame perfect equilibrium with memory exists on every connected map with `n` rulers and for all positive armies if and only if `n ≤ 4`.** -/
theorem gameB_exists_spe_iff (n : ℕ) (h0 : 0 < γ) (h1 : γ < 1) (hφ : Up φ ∨ Down φ) (hu : Unit φ) :
    (∀ (G : SimpleGraph (Fin n)) (r : Fin n → ℝ), G.Connected → (∀ v, 0 < r v) → ∃ σ, SR03.IsSPE (gameB φ G (tullock γ)) (start r, ∅) σ) ↔ n ≤ 4 := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨G, hG, O, -, ⟨r, hr⟩, o3⟩ := score_open (n := n) h0 h1 (by omega) hφ (τ := min) (fun x y _ => min_choice x y) min_comm
    obtain ⟨a, b⟩ := o3 r hr
    exact (b _ (gameB_nice h0 h1 hG) (gameB_sp hu) rfl rfl gameB_score).1 (h G r hG a)
  · intro hn G r hG hr
    refine exists_spe_le_four' (gameB_nice h0 h1 hG) ?_ (Good.start hr) ((card_le_univ _).trans (by simpa using hn))
    show ContinuousOn (tullock γ) (Set.Ici 0)
    exact fun x hx => (Real.continuousAt_rpow_const _ _ (Or.inr h0.le)).continuousWithinAt

/-- The richest attacked ruler. -/
theorem up_rich : Up fun r _ => r := ⟨fun _ _ _ _ h _ => h, fun _ _ _ _ h _ => h⟩
/-- The smallest stake. -/
theorem up_small : Up fun _ x => -x := ⟨fun _ _ _ _ _ h => neg_lt_neg h, fun _ _ _ _ _ h => neg_le_neg h⟩
/-- The poorest attacked ruler. -/
theorem down_poor : Down fun r _ => -r := ⟨fun _ _ _ _ h _ => neg_lt_neg h, fun _ _ _ _ h _ => neg_le_neg h⟩
/-- The largest stake. -/
theorem down_large : Down fun _ x => x := ⟨fun _ _ _ _ _ h => h, fun _ _ _ _ _ h => h⟩

theorem unit_army : Unit fun r _ => r := fun t ht r r' x x' => by simp only [mul_le_mul_iff_right₀ ht]
theorem unit_army' : Unit fun r _ => -r := fun t ht r r' x x' => by simp only [neg_le_neg_iff, mul_le_mul_iff_right₀ ht]
theorem unit_stake : Unit fun _ x => x := fun t ht r r' x x' => by simp only [mul_le_mul_iff_right₀ ht]
theorem unit_stake' : Unit fun _ x => -x := fun t ht r r' x x' => by simp only [neg_le_neg_iff, mul_le_mul_iff_right₀ ht]

/-- **Four rules at once**: richest, poorest, smallest stake, largest stake. -/
theorem four_rules (n : ℕ) (h0 : 0 < γ) (h1 : γ < 1) : ∀ φ ∈ ({fun r _ => r, fun r _ => -r, fun _ x => x, fun _ x => -x} : Set (ℝ → ℝ → ℝ)),
    ((∀ (G : SimpleGraph (Fin n)) (r : Fin n → ℝ), G.Connected → (∀ v, 0 < r v) → ∃ σ, SR03.IsSPE (gameB φ G (tullock γ)) (start r, ∅) σ) ↔ n ≤ 4) := by
  rintro φ (rfl | rfl | rfl | rfl)
  · exact gameB_exists_spe_iff n h0 h1 (Or.inl up_rich) unit_army
  · exact gameB_exists_spe_iff n h0 h1 (Or.inr down_poor) unit_army'
  · exact gameB_exists_spe_iff n h0 h1 (Or.inr down_large) unit_stake
  · exact gameB_exists_spe_iff n h0 h1 (Or.inl up_small) unit_stake'

end SR06
