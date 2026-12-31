/- SR06ZQ: **scores with ties decided by a lottery of nature**: after a total defeat the land goes to an attacked ruler with the highest score (richest, poorest, largest stake, smallest stake); when several
attacked rulers share the highest score, nature draws one of them (for example with equal probabilities). An equilibrium with memory exists on every connected map with `n` rulers and for all positive armies if
and only if `n ≤ 4`, and for `n ≥ 5` it fails on a relatively open set of armies with total 1, for every `0 < γ < 1`. -/
import SR06ZP
import SR06ZJ
import SR06RX

open Finset Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SR06

open Real SR01 SR03 SR04 SR05

variable {γ : ℝ} {n : ℕ} {χ : Fin n → Finset (Fin n) → Fin n → ℝ} {φ : ℝ → ℝ → ℝ} {G : SimpleGraph (Fin n)} {f : ℝ → ℝ}

/-- The game with the rule "the highest score inherits, nature draws among equals": `χ i T h` is the probability that `h` is drawn from the set `T` of rulers with the highest score when `i` has lost everything. -/
noncomputable def gameC (φ : ℝ → ℝ → ℝ) (χ : Fin n → Finset (Fin n) → Fin n → ℝ) (G : SimpleGraph (Fin n)) (f : ℝ → ℝ) : LModel (Fin n) where
  G := G
  f := f
  tag _ _ _ _ := True
  lot c i b h := if h ∈ best φ c b.1 then χ i (best φ c b.1) h else 0

theorem gameC_rule (hχ : Dist χ) : Rule (gameC φ χ G f) where
  lott := ⟨fun c i a t h ha _ hh => by
      show 0 ≤ if h ∈ best φ c a then χ i (best φ c a) h else 0
      split_ifs with e
      · exact hχ.nn i _ h ⟨h, e⟩ e
      · exact le_rfl, fun c i a t ha _ => by
      show ∑ h ∈ a.targets, (if h ∈ best φ c a then χ i (best φ c a) h else 0) = 1
      have sub : best φ c a ⊆ a.targets := filter_subset _ _
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 sub]
      exact hχ.one i _ (best_ne c a ha.nonempty)⟩
  tag := fun _ i _ _ => ⟨i, trivial⟩

theorem gameC_lx (hχ : Dist χ) (hG : G.Connected) : Lx γ (gameC φ χ G (tullock γ)) := ⟨gameC_rule hχ, rfl, hG⟩

theorem best_pair {c : Config (Fin n)} {a : Attack (Fin n)} {x y : Fin n} (e : a.targets = {x, y}) :
    (φ (c.res x) (a.stake x) < φ (c.res y) (a.stake y) → best φ c a = {y}) ∧ (φ (c.res y) (a.stake y) < φ (c.res x) (a.stake x) → best φ c a = {x}) ∧
      (φ (c.res x) (a.stake x) = φ (c.res y) (a.stake y) → best φ c a = {x, y}) := by
  unfold best
  rw [e]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> ext j <;> simp only [mem_filter, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
  · constructor
    · rintro ⟨rfl | rfl, h1, h2⟩
      · exact absurd h2 (not_le.2 h)
      · rfl
    · rintro rfl; exact ⟨Or.inr rfl, h.le, le_rfl⟩
  · constructor
    · rintro ⟨rfl | rfl, h1, h2⟩
      · rfl
      · exact absurd h1 (not_le.2 h)
    · rintro rfl; exact ⟨Or.inl rfl, le_rfl, h.le⟩
  · constructor
    · exact fun h => h.1
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, le_rfl, h.ge⟩
      · exact ⟨Or.inr rfl, h.le, le_rfl⟩

theorem Dist.single (hχ : Dist χ) (i x : Fin n) : χ i {x} x = 1 := by
  have := hχ.one i {x} ⟨x, by simp⟩
  rwa [sum_singleton] at this

theorem gameC_tie (hχ : Dist χ) (hφ : Up φ ∨ Down φ) {s o m : Fin n} (om : o ≠ m) : ∃ w : Bool, TieR (gameC φ χ G f) (χ s {o, m} o) w s o m := by
  have ek : ∀ {a : Attack (Fin n)}, a.targets = {o, m} → SR04.stk a o = a.stake o := fun e => by rw [SR04.stk, ite_eq_left (by rw [e]; simp)]
  have em : ∀ {a : Attack (Fin n)}, a.targets = {o, m} → SR04.stk a m = a.stake m := fun e => by rw [SR04.stk, ite_eq_left (by rw [e]; simp)]
  have l1 : ∀ (c : Config (Fin n)) (b : Act (Fin n)), best φ c b.1 = {o} → (gameC φ χ G f).lot c s b o = 1 := fun c b h => by
    show (if o ∈ best φ c b.1 then χ s (best φ c b.1) o else 0) = 1
    rw [h, ite_eq_left (by simp)]; exact hχ.single s o
  have l0 : ∀ (c : Config (Fin n)) (b : Act (Fin n)), best φ c b.1 = {m} → (gameC φ χ G f).lot c s b o = 0 := fun c b h => by
    show (if o ∈ best φ c b.1 then χ s (best φ c b.1) o else 0) = 0
    rw [h, ite_eq_right (by simpa using om)]
  have lp : ∀ (c : Config (Fin n)) (b : Act (Fin n)), best φ c b.1 = {o, m} → (gameC φ χ G f).lot c s b o = χ s {o, m} o := fun c b h => by
    show (if o ∈ best φ c b.1 then χ s (best φ c b.1) o else 0) = _
    rw [h, ite_eq_left (by simp)]
  rcases hφ with hφ | hφ
  · refine ⟨false, fun c b hb e => ?_⟩
    rw [ek e, em e]
    obtain ⟨h1, h2, h3⟩ := best_pair (φ := φ) (c := c) e
    exact ⟨fun x y => l0 c b (h1 (hφ.1 _ _ _ _ x y)), fun x y => l1 c b (h2 (hφ.1 _ _ _ _ x y)), fun x y => lp c b (h3 (by rw [x, y]))⟩
  · refine ⟨true, fun c b hb e => ?_⟩
    rw [ek e, em e]
    obtain ⟨h1, h2, h3⟩ := best_pair (φ := φ) (c := c) e
    exact ⟨fun x y => l1 c b (h2 (hφ.1 _ _ _ _ x y)), fun x y => l0 c b (h1 (hφ.1 _ _ _ _ x y)), fun x y => lp c b (h3 (by rw [x, y]))⟩

/-- Names for the fork: at a tie the first ruler does not inherit for sure. -/
theorem tie_names (hn : 5 ≤ n) (hχ : Dist χ) : ∃ e : Fin 5 → Fin n, Function.Injective e ∧ χ (e 4) {e 0, e 3} (e 0) < 1 := by
  let c : Fin 5 → Fin n := Fin.castLE hn
  have ci : Function.Injective c := Fin.castLE_injective hn
  by_cases h : χ (c 4) {c 0, c 3} (c 0) < 1
  · exact ⟨c, ci, h⟩
  · refine ⟨c ∘ Equiv.swap 0 3, ci.comp (Equiv.injective _), ?_⟩
    have e4 : (Equiv.swap (0 : Fin 5) 3) 4 = 4 := by decide
    have e0 : (Equiv.swap (0 : Fin 5) 3) 0 = 3 := by decide
    have e3 : (Equiv.swap (0 : Fin 5) 3) 3 = 0 := by decide
    simp only [Function.comp, e4, e0, e3]
    have s1 := hχ.one (c 4) {c 0, c 3} ⟨c 0, by simp⟩
    rw [sum_pair (ci.ne (by decide))] at s1
    rw [pair_comm]
    linarith

/-- **No equilibrium with memory near one vector of armies**, whatever nature's probabilities at ties are. -/
theorem gameC_core (h0 : 0 < γ) (h1 : γ < 1) (hn : 5 ≤ n) (hχ : Dist χ) (hφ : Up φ ∨ Down φ) : ∃ (G : SimpleGraph (Fin n)) (q : Fin n → Fin 5) (r0 : Fin n → ℝ) (x0 : P5), G.Connected ∧ (∀ v, 0 < r0 v) ∧
    bsum q r0 = vec x0 ∧ Sum5 x0 ∧ ∀ᶠ x in 𝓝 x0, Sum5 x → ∀ r : Fin n → ℝ, (∀ v, 0 < r v) → bsum q r = vec x → ¬ ∃ σ, IsSPE (gameC φ χ G (tullock γ)) (start r, ∅) σ := by
  obtain ⟨e, he, hh⟩ := tie_names hn hχ
  obtain ⟨G, q, hG, B, hc, hq⟩ := fork_named e he
  obtain ⟨w, hw⟩ := gameC_tie (G := G) (f := tullock γ) hχ hφ (s := e 4) (he.ne (by decide : (0 : Fin 5) ≠ 3))
  have key : ∃ x0 : P5, (0 < x0.1 ∧ 0 < x0.2.1 ∧ 0 < x0.2.2.1 ∧ 0 < x0.2.2.2.1 ∧ 0 < x0.2.2.2.2) ∧ x0.1 + x0.2.1 + x0.2.2.1 + x0.2.2.2.1 + x0.2.2.2.2 = 1 ∧
      ∀ᶠ x in 𝓝 x0, Sum5 x → ∀ {c : Config (Fin n)}, Good c → Five ((gameC φ χ G (tullock γ)).at (e 0)) c (e 0) (e 1) (e 4) (e 2) (e 3) x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 →
        SR06.EqS (gameC φ χ G (tullock γ)) c {e 1, e 4, e 2, e 3} = ∅ := by
    cases w
    · obtain ⟨x0, p0, s0, hN⟩ := tie_none_false h0 h1 hh
      exact ⟨x0, p0, s0, hN.mono fun x hx sx c gc five => hx sx (gameC_lx hχ hG) gc hw five⟩
    · obtain ⟨x0, p0, s0, hN⟩ := tie_none_true h0 h1 hh
      exact ⟨x0, p0, s0, hN.mono fun x hx sx c gc five => hx sx (gameC_lx hχ hG) gc hw five⟩
  obtain ⟨x0, p0, s0, hN⟩ := key
  obtain ⟨r0, hr0, hb0⟩ := split_res (r0 := vec x0) B (by obtain ⟨p1, p2, p3, p4, p5⟩ := p0; intro u; fin_cases u <;> simpa [vec])
  refine ⟨G, q, r0, x0, hG, hr0, hb0, s0, hN.mono fun x hx sx r hr hb => ?_⟩
  exact none_of_fiveL B hc hq (gameC_rule hχ) (tullock_poor h0 h1).pos rfl (fun gc five => hx sx gc five) hr hb

/-- **Five or more rulers, every `0 < γ < 1`: the failure holds on a relatively open set of the simplex of armies with total 1.** -/
theorem gameC_open (h0 : 0 < γ) (h1 : γ < 1) (hn : 5 ≤ n) (hχ : Dist χ) (hφ : Up φ ∨ Down φ) : ∃ G : SimpleGraph (Fin n), G.Connected ∧
    ∃ O : Set (Fin n → ℝ), IsOpen O ∧ (∃ r ∈ O, (∀ v, 0 < r v) ∧ ∑ v, r v = 1) ∧ ∀ r ∈ O, (∀ v, 0 < r v) → ∑ v, r v = 1 → ¬ ∃ σ, IsSPE (gameC φ χ G (tullock γ)) (start r, ∅) σ := by
  obtain ⟨G, q, r0, x0, hG, hr0, hb0, s0, hN⟩ := gameC_core h0 h1 hn hχ hφ
  let f : (Fin n → ℝ) → P5 := fun r => (bsum q r 0, bsum q r 1, bsum q r 4, bsum q r 2, bsum q r 3)
  have fib : ∀ r : Fin n → ℝ, bsum q r 0 + bsum q r 1 + bsum q r 4 + bsum q r 2 + bsum q r 3 = ∑ v, r v := fun r => by
    rw [← sum_fiberwise univ q r, Fin.sum_univ_five]; unfold bsum; ring
  have cf : Continuous f := by
    have cb : ∀ u, Continuous fun r : Fin n → ℝ => bsum q r u := fun u => by unfold bsum; fun_prop
    exact (cb 0).prodMk ((cb 1).prodMk ((cb 4).prodMk ((cb 2).prodMk (cb 3))))
  have vf : ∀ r, vec (f r) = bsum q r := fun r => by funext u; fin_cases u <;> simp [vec, f]
  have f0 : f r0 = x0 := by simp only [f, hb0]; simp [vec]
  have N1 := (cf.tendsto r0).eventually (by rw [f0]; exact hN)
  obtain ⟨O, hO, oO, mO⟩ := eventually_nhds_iff.1 N1
  refine ⟨G, hG, O, oO, ⟨r0, mO, hr0, ?_⟩, fun r hr hp h1' => hO r hr (by show bsum q r 0 + bsum q r 1 + bsum q r 4 + bsum q r 2 + bsum q r 3 = 1; rw [fib, h1']) r hp (vf r).symm⟩
  rw [← fib r0, hb0]; unfold Sum5 at s0; simp only [vec]; simpa using s0

/-- **The highest score inherits, nature draws among equals: exactly `n ≤ 4`.** -/
theorem gameC_exists_spe_iff (h0 : 0 < γ) (h1 : γ < 1) (hχ : Dist χ) (hφ : Up φ ∨ Down φ) :
    (∀ (G : SimpleGraph (Fin n)) (r : Fin n → ℝ), G.Connected → (∀ v, 0 < r v) → ∃ σ, IsSPE (gameC φ χ G (tullock γ)) (start r, ∅) σ) ↔ n ≤ 4 := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨G, hG, O, -, ⟨r, hr, hp, hs⟩, b⟩ := gameC_open h0 h1 (by omega : 5 ≤ n) hχ hφ
    exact b r hr hp hs (h G r hG hp)
  · intro hn G r hG hr
    exact exists_spe_le_four (gameC_rule hχ) ((gameC_lx hχ hG).reg h0 h1) (tullock_poor h0 h1) hG (Good.start hr) ((card_le_univ _).trans (by simpa using hn))

/-- **Largest stake, smallest stake, richest, poorest, with ties decided by a fair draw of nature: exactly `n ≤ 4`, for every `0 < γ < 1`.** -/
theorem four_draws (n : ℕ) (h0 : 0 < γ) (h1 : γ < 1) : ∀ φ ∈ ({fun r _ => r, fun r _ => -r, fun _ x => x, fun _ x => -x} : Set (ℝ → ℝ → ℝ)),
    ((∀ (G : SimpleGraph (Fin n)) (r : Fin n → ℝ), G.Connected → (∀ v, 0 < r v) → ∃ σ, IsSPE (gameC φ unif G (tullock γ)) (start r, ∅) σ) ↔ n ≤ 4) := by
  rintro φ (rfl | rfl | rfl | rfl)
  · exact gameC_exists_spe_iff h0 h1 unif_dist (Or.inl up_rich)
  · exact gameC_exists_spe_iff h0 h1 unif_dist (Or.inr down_poor)
  · exact gameC_exists_spe_iff h0 h1 unif_dist (Or.inr down_large)
  · exact gameC_exists_spe_iff h0 h1 unif_dist (Or.inl up_small)

end SR06
