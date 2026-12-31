/- SR06ZJ: **a lottery of nature for the land**, with probabilities that depend on the loser and on the set of attacked rulers (for example equal probabilities): an equilibrium with memory exists on every
connected map with `n` rulers and for all positive armies if and only if `n ≤ 4`. For `γ ≥ 1/2` it fails on a relatively open set of armies with total 1. -/
import SR06ZI
import SR06YK

open Finset Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SR06

open Real SR01 SR03 SR04 SR05

variable {γ : ℝ} {n : ℕ}

/-- The game in which nature draws the heir: `χ i T h` is the probability that `h` gets the land of `i` who lost against all rulers in `T`. -/
noncomputable def lotS (χ : Fin n → Finset (Fin n) → Fin n → ℝ) (G : SimpleGraph (Fin n)) (f : ℝ → ℝ) : LModel (Fin n) where
  G := G
  f := f
  tag _ _ _ _ := True
  lot _ i b h := χ i b.1.targets h

/-- Probabilities on the attacked rulers. -/
structure Dist (χ : Fin n → Finset (Fin n) → Fin n → ℝ) : Prop where
  nn : ∀ i T h, T.Nonempty → h ∈ T → 0 ≤ χ i T h
  one : ∀ i (T : Finset (Fin n)), T.Nonempty → ∑ h ∈ T, χ i T h = 1

variable {χ : Fin n → Finset (Fin n) → Fin n → ℝ}

theorem lotS_rule (hχ : Dist χ) {G : SimpleGraph (Fin n)} {f : ℝ → ℝ} : Rule (lotS χ G f) where
  lott := ⟨fun c i a t h ha _ hh => hχ.nn i a.targets h ⟨h, hh⟩ hh, fun c i a t ha _ => hχ.one i a.targets ha.nonempty⟩
  tag := fun _ i _ _ => ⟨i, trivial⟩

theorem lotS_lx (hχ : Dist χ) {G : SimpleGraph (Fin n)} (hG : G.Connected) : Lx γ (lotS χ G (tullock γ)) := ⟨lotS_rule hχ, rfl, hG⟩

/-- Names for the fork: the first ruler inherits with positive probability. -/
theorem lot_names (hn : 5 ≤ n) (hχ : Dist χ) : ∃ e : Fin 5 → Fin n, Function.Injective e ∧ 0 < χ (e 4) {e 0, e 2, e 3} (e 0) := by
  classical
  let ψ : Fin n → Finset (Fin n) → Fin n := fun i T => if h : ∃ x ∈ T, 0 < χ i T x then h.choose else if h : T.Nonempty then h.choose else i
  have ex : ∀ i (T : Finset (Fin n)), T.Nonempty → ∃ x ∈ T, 0 < χ i T x := by
    intro i T hT
    by_contra hh
    push Not at hh
    have := hχ.one i T hT
    have := sum_nonpos (fun x hx => hh x hx)
    linarith
  have hψ : Choice ψ := by
    intro i T hT
    show (if h : ∃ x ∈ T, 0 < χ i T x then h.choose else _) ∈ T
    rw [dite_eq_left (ex i T hT)]; exact (ex i T hT).choose_spec.1
  obtain ⟨e, he, hh⟩ := choice_names hn hψ
  refine ⟨e, he, ?_⟩
  have ne : ({e 0, e 2, e 3} : Finset (Fin n)).Nonempty := ⟨e 0, by simp⟩
  have := (ex (e 4) _ ne).choose_spec.2
  have e1 : ψ (e 4) {e 0, e 2, e 3} = (ex (e 4) _ ne).choose := dite_eq_left (ex (e 4) _ ne)
  rw [← e1, hh] at this
  exact this

/-- Everything that is needed for the fork with given names. -/
theorem lotS_core (h0 : 0 < γ) (h1 : γ < 1) (hn : 5 ≤ n) (hχ : Dist χ) : ∃ (G : SimpleGraph (Fin n)) (q : Fin n → Fin 5) (r0 : Fin n → ℝ) (x0 : P5), G.Connected ∧ (∀ v, 0 < r0 v) ∧ bsum q r0 = vec x0 ∧
    Sum5 x0 ∧ x0.2.2.2.1 = x0.2.2.2.2 ∧ ∀ᶠ x in 𝓝 x0, (1 / 2 ≤ γ ∨ x.2.2.2.1 = x.2.2.2.2) → Sum5 x → ∀ r : Fin n → ℝ, (∀ v, 0 < r v) → bsum q r = vec x →
      ¬ ∃ σ, IsSPE (lotS χ G (tullock γ)) (start r, ∅) σ := by
  obtain ⟨e, he, hh⟩ := lot_names hn hχ
  obtain ⟨G, q, hG, B, hc, hq⟩ := fork_named e he
  have n02 : e 0 ≠ e 2 := he.ne (by decide)
  have n03 : e 0 ≠ e 3 := he.ne (by decide)
  have n23 : e 2 ≠ e 3 := he.ne (by decide)
  have ne : ({e 0, e 2, e 3} : Finset (Fin n)).Nonempty := ⟨e 0, by simp⟩
  have s1 := hχ.one (e 4) _ ne
  rw [sum_insert (by simp [n02, n03]), sum_pair n23, ← add_assoc] at s1
  obtain ⟨x0, p0, s0, e0, hN⟩ := jump_noneL h0 h1 hh (hχ.nn (e 4) _ (e 2) ne (by simp)) (hχ.nn (e 4) _ (e 3) ne (by simp)) s1
  obtain ⟨r0, hr0, hb0⟩ := split_res (r0 := vec x0) B (by obtain ⟨p1, p2, p3, p4, p5⟩ := p0; intro u; fin_cases u <;> simpa [vec])
  refine ⟨G, q, r0, x0, hG, hr0, hb0, s0, e0, hN.mono fun x hx h2 sx r hr hb => ?_⟩
  refine none_of_fiveL B hc hq (lotS_rule hχ) (tullock_poor h0 h1).pos rfl (fun gc five => ?_) hr hb
  exact hx h2 sx (lotS_lx hχ hG) gc (fun c' b _ ht _ _ _ _ => by refine ⟨?_, ?_, ?_⟩ <;> show χ (e 4) b.1.targets _ = _ <;> rw [ht]) five

/-- **Five or more rulers: no equilibrium with memory** for some connected map and some positive armies, for every such lottery and every `γ`. -/
theorem lotS_none (h0 : 0 < γ) (h1 : γ < 1) (hn : 5 ≤ n) (hχ : Dist χ) : ∃ (G : SimpleGraph (Fin n)) (r : Fin n → ℝ), G.Connected ∧ (∀ v, 0 < r v) ∧
    ¬ ∃ σ, IsSPE (lotS χ G (tullock γ)) (start r, ∅) σ := by
  obtain ⟨G, q, r0, x0, hG, hr0, hb0, s0, e0, hN⟩ := lotS_core h0 h1 hn hχ
  exact ⟨G, r0, hG, hr0, hN.self_of_nhds (Or.inr e0) s0 r0 hr0 hb0⟩

/-- **`γ ≥ 1/2`: the failure holds on a relatively open set of the simplex of armies with total 1.** -/
theorem lotS_open (h0 : 0 < γ) (h1 : γ < 1) (h2 : 1 / 2 ≤ γ) (hn : 5 ≤ n) (hχ : Dist χ) : ∃ G : SimpleGraph (Fin n), G.Connected ∧
    ∃ O : Set (Fin n → ℝ), IsOpen O ∧ (∃ r ∈ O, (∀ v, 0 < r v) ∧ ∑ v, r v = 1) ∧ ∀ r ∈ O, (∀ v, 0 < r v) → ∑ v, r v = 1 → ¬ ∃ σ, IsSPE (lotS χ G (tullock γ)) (start r, ∅) σ := by
  obtain ⟨G, q, r0, x0, hG, hr0, hb0, s0, e0, hN⟩ := lotS_core h0 h1 hn hχ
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
  refine ⟨G, hG, O, oO, ⟨r0, mO, hr0, ?_⟩, fun r hr hp h1' => hO r hr (Or.inl h2) (by show bsum q r 0 + bsum q r 1 + bsum q r 4 + bsum q r 2 + bsum q r 3 = 1; rw [fib, h1']) r hp (vf r).symm⟩
  rw [← fib r0, hb0]; unfold Sum5 at s0; simp only [vec]; simpa using s0

/-- **The boundary for every lottery of nature that depends on the loser and on the set of attacked rulers is `n ≤ 4`.** -/
theorem lotS_exists_spe_iff (h0 : 0 < γ) (h1 : γ < 1) (hχ : Dist χ) :
    (∀ (G : SimpleGraph (Fin n)) (r : Fin n → ℝ), G.Connected → (∀ v, 0 < r v) → ∃ σ, IsSPE (lotS χ G (tullock γ)) (start r, ∅) σ) ↔ n ≤ 4 := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨G, r, hG, hr, b⟩ := lotS_none h0 h1 (by omega : 5 ≤ n) hχ
    exact b (h G r hG hr)
  · intro hn G r hG hr
    exact exists_spe_le_four (lotS_rule hχ) ((lotS_lx hχ hG).reg h0 h1) (tullock_poor h0 h1) hG (Good.start hr) ((card_le_univ _).trans (by simpa using hn))

/-- Equal probabilities. -/
noncomputable def unif : Fin n → Finset (Fin n) → Fin n → ℝ := fun _ T _ => 1 / (T.card : ℝ)

theorem unif_dist : Dist (unif (n := n)) where
  nn := fun _ T _ _ _ => by unfold unif; positivity
  one := fun _ T hT => by
    have : (T.card : ℝ) ≠ 0 := by exact_mod_cast hT.card_pos.ne'
    unfold unif; rw [sum_const, nsmul_eq_mul]; field_simp

/-- **Equal probabilities: exactly `n ≤ 4`.** -/
theorem unif_exists_spe_iff (h0 : 0 < γ) (h1 : γ < 1) :
    (∀ (G : SimpleGraph (Fin n)) (r : Fin n → ℝ), G.Connected → (∀ v, 0 < r v) → ∃ σ, IsSPE (lotS unif G (tullock γ)) (start r, ∅) σ) ↔ n ≤ 4 :=
  lotS_exists_spe_iff h0 h1 unif_dist

end SR06
