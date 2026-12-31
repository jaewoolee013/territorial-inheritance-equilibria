/- SR06ZH: **no equilibrium payoffs in the fork `u - o - s - {k, m}`** under every lottery of nature in which `o` inherits with a fixed positive probability when `s` loses against `o`, `k`
and `m` (compare SR06YJ): on an open set of armies for `γ ≥ 1/2`, and for every `γ` if the two leaves are equal. -/
import SR06ZF
import SR06ZG
import SR06YJ

open Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SR06

open Real SR03 SR04 SR05
open SR01 hiding stk
open Set (Icc)

variable {γ : ℝ}

section
variable (h0 : 0 < γ) (h1 : γ < 1)
include h0 h1

set_option maxHeartbeats 1000000 in
/-- The numbers at the base point. -/
theorem jump_numsL {p0 pk pm : ℝ} (hp0 : 0 < p0) (hpk : 0 ≤ pk) (hpm : 0 ≤ pm) (hp : p0 + pk + pm = 1) {r : ℝ} (hr : 0 < r) : ∃ ε Js σ μ : ℝ, 0 < ε ∧ ε < r ∧ 0 < Js ∧ Js < r ∧ 0 < σ ∧ σ < 1 ∧ 0 < μ ∧ |Js ^ γ / ε ^ γ - b0 γ| < r ∧ L0 γ ε Js = L1 γ ε Js ∧ Js + ε + ε < 1 / 2 ∧
    0 ≤ lowI γ ε Js ∧ 0 < highQ γ p0 pk pm (ε, ε, Js, 0) ∧ 0 < WM γ (ε, ε, Js, 0) / 4 ∧
    highQ γ p0 pk pm (ε, ε, Js, 0) / Js ^ γ * σ ^ (γ - 1) < WM γ (ε, ε, Js, 0) / 4 / (1 - ε - ε - Js) ^ γ * (1 - σ) ^ (γ - 1) ∧
    1 / (1 - ε - ε - Js) ^ γ < highQ γ p0 pk pm (ε, ε, Js, 0) / Js ^ γ * σ ^ γ + WM γ (ε, ε, Js, 0) / 4 / (1 - ε - ε - Js) ^ γ * (1 - σ) ^ γ ∧
    ∀ t ∈ Icc (0:ℝ) 1, lowI γ ε Js / Js ^ γ * t ^ γ + WM γ (ε, ε, Js, 0) / 4 / (1 - ε - ε - Js) ^ γ * (1 - t) ^ γ + μ ≤
      highQ γ p0 pk pm (ε, ε, Js, 0) / Js ^ γ * σ ^ γ + WM γ (ε, ε, Js, 0) / 4 / (1 - ε - ε - Js) ^ γ * (1 - σ) ^ γ := by
  have bp := b0_pos h0 h1
  have k0 := kk_pos (γ := γ); have k1 := kk_lt h1
  obtain ⟨ρ, hρ, PK⟩ := pick_ok h0 h1
  obtain ⟨r1, hr1, SN⟩ := base_nums h0 h1 (ρ := min ρ 1) (by positivity)
  set ρt := min (r / 2) (min (b0 γ / 4) 1) with hρt
  have t1 : ρt ≤ r / 2 := min_le_left _ _
  have t2 : ρt ≤ b0 γ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have t3 : ρt ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have t0 : 0 < ρt := by positivity
  obtain ⟨M, hM, r2, hr2, r3, hr3, TI⟩ := tie h0 h1 (ρ := ρt) t0 (by linarith)
  obtain ⟨r4, hr4, DS⟩ := dust_small h0 h1 (d := min ρ 1 / 8) (by positivity)
  set q := min (min r r1) (min r4 (1 / 8)) with hq
  have q0 : 0 < q := by positivity
  have q1 : q ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have q2 : q ≤ r1 := (min_le_left _ _).trans (min_le_right _ _)
  have q3 : q ≤ r4 := (min_le_right _ _).trans (min_le_left _ _)
  have q5 : q ≤ 1 / 8 := (min_le_right _ _).trans (min_le_right _ _)
  have cp : ContinuousAt (fun x : ℝ => x ^ γ) 0 := Real.continuousAt_rpow_const _ _ (Or.inr h0.le)
  obtain ⟨r6, hr6, C6⟩ := Metric.eventually_nhds_iff.1 (cp.eventually_lt (g := fun _ => q ^ γ / 2) continuousAt_const (by
    simp only [zero_rpow h0.ne']; positivity))
  set ε := min (min q r3) r6 / 2 with hε
  have ε0 : 0 < ε := by positivity
  have mn : 0 < min (min q r3) r6 := by positivity
  have e1 : ε < q := by have := (min_le_left (min q r3) r6).trans (min_le_left _ _); linarith
  have e2 : ε < r3 := by have := (min_le_left (min q r3) r6).trans (min_le_right _ _); linarith
  have e3 : ε < r6 := by have := min_le_right (min q r3) r6; linarith
  have eg := rpow_pos_of_pos ε0 γ
  have e4 : ε ^ γ < q ^ γ / 2 := C6 (by rw [Real.dist_eq, sub_zero, abs_of_pos ε0]; exact e3)
  obtain ⟨A1, A2, Js, j0, jr, jb, je⟩ := TI ε ε0 e2
  have jg := rpow_pos_of_pos j0 γ
  have b1 : b0 γ ≤ 1 := by
    have q := sq_nonneg (Ph γ cc); unfold b0; linarith
  have Jq : Js < q := by
    by_contra hh; push Not at hh
    have := rpow_le_rpow q0.le hh h0.le
    have w := (abs_lt.1 jb).2
    have : Js ^ γ / ε ^ γ < 2 := by linarith
    rw [div_lt_iff₀ eg] at this
    linarith
  obtain ⟨f1, -⟩ := DS ε ε0 (by linarith)
  obtain ⟨n1, n2, n3, n4, n5⟩ := SN ε Js ε0 (by linarith) j0 (by linarith) (by
    have := A2 Js j0 (by linarith) jb
    have a : (2 * kk γ + 4 * ρt) * ε ^ γ ≤ 6 * ε ^ γ := mul_le_mul_of_nonneg_right (by linarith) eg.le
    linarith)
  have m1 : min ρ 1 ≤ ρ := min_le_left _ _
  have m2 : min ρ 1 ≤ 1 := min_le_right _ _
  set b := 1 - ε - ε - Js with hb
  have a1 : 1 / 2 < b := by linarith
  have a2 : b < 1 := by linarith
  have ag := rpow_pos_of_pos (by linarith : 0 < b) γ
  have al : (1:ℝ) / 2 ≤ b ^ γ := by
    have f1 := rpow_le_rpow_of_exponent_ge (by linarith : 0 < b) a2.le h1.le; rw [rpow_one] at f1; linarith
  have au : b ^ γ ≤ 1 := rpow_le_one (by linarith) a2.le h0.le
  have hH : highQ γ p0 pk pm (ε, ε, Js, 0) = (Gq γ p0 pk pm ε ε Js 0 + Oi γ Js ε ε) / 4 := rfl
  have hG : Hf γ ε ε Js 0 (1 / 2 - Js / 2) < Gq γ p0 pk pm ε ε Js 0 := by
    unfold Gq; rw [sub_zero, add_zero]
    have a3 := mul_lt_mul_of_pos_left n2 hp0
    have a6 : p0 * Hf γ ε ε Js 0 (1 / 2 - Js / 2) + pk * Hf γ ε ε Js 0 (1 / 2 - Js / 2) + pm * Hf γ ε ε Js 0 (1 / 2 - Js / 2) = Hf γ ε ε Js 0 (1 / 2 - Js / 2) := by
      rw [← add_mul, ← add_mul, hp, one_mul]
    linarith
  have hl : lowI γ ε Js = (Hf γ ε ε Js 0 (1 / 2 - Js / 2) + Oi γ Js ε ε) / 4 := rfl
  set C := WM γ (ε, ε, Js, 0) / 4 with hC
  have hc : 1 - min ρ 1 / 2 ≤ C := by rw [hC]; linarith
  have l0 : 0 ≤ lowI γ ε Js := by rw [hl]; linarith
  have lh : lowI γ ε Js < highQ γ p0 pk pm (ε, ε, Js, 0) := by rw [hl, hH]; linarith
  have h5 : 1 / 5 * Js ^ γ ≤ highQ γ p0 pk pm (ε, ε, Js, 0) := by rw [hH]; linarith
  obtain ⟨Q0, tt⟩ := PK (highQ γ p0 pk pm (ε, ε, Js, 0) / Js ^ γ) (C / b ^ γ) (1 / b ^ γ) (by rw [le_div_iff₀ jg]; exact h5) (by rw [div_le_iff₀ ag]; linarith) (by rw [le_div_iff₀ ag]; linarith)
    (by rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) ag.le)
  obtain ⟨σ, s0, s1, s2, s3, μ, hμ, s4⟩ := pick h0 h1 (P0 := lowI γ ε Js / Js ^ γ) (by positivity) (div_lt_div_of_pos_right lh jg) Q0 tt
  exact ⟨ε, Js, σ, μ, ε0, by linarith, j0, by linarith, s0, s1, hμ, by linarith, je, by linarith, l0, by linarith, by linarith, s2, s3, s4⟩

set_option maxHeartbeats 2000000 in
/-- **No equilibrium payoffs near `x0`.** -/
theorem jump_noneL {p0 pk pm : ℝ} (hp0 : 0 < p0) (hpk : 0 ≤ pk) (hpm : 0 ≤ pm) (hp : p0 + pk + pm = 1) : ∃ x0 : P5, (0 < x0.1 ∧ 0 < x0.2.1 ∧ 0 < x0.2.2.1 ∧ 0 < x0.2.2.2.1 ∧ 0 < x0.2.2.2.2) ∧ x0.1 + x0.2.1 + x0.2.2.1 + x0.2.2.2.1 + x0.2.2.2.2 = 1 ∧ x0.2.2.2.1 = x0.2.2.2.2 ∧
    ∀ᶠ x in 𝓝 x0, (1 / 2 ≤ γ ∨ x.2.2.2.1 = x.2.2.2.2) → x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2 = 1 →
      ∀ {V : Type} [Fintype V] [DecidableEq V] {L : LModel V} {c : Config V} {o u s k m : V}, Lx γ L → Good c →
      (∀ c' (b : Act V), b.1.Valid L.G c' s → b.1.targets = {o, k, m} → c'.res o < c'.res k → c'.res o < c'.res m → b.1.stake o < b.1.stake k → b.1.stake o < b.1.stake m → L.lot c' s b o = p0 ∧ L.lot c' s b k = pk ∧ L.lot c' s b m = pm) →
      Five (L.at o) c o u s k m x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 → SR06.EqS L c {u, s, k, m} = ∅ := by
  obtain ⟨r1, hr1, SW⟩ := star_swL h0 h1 hp0 hpk hpm hp
  obtain ⟨r3, hr3, AL⟩ := dust_Al h0 h1 (β := 1 / 4) (by norm_num)
  obtain ⟨r4, hr4, DS⟩ := dust_small h0 h1 (d := 1 / 4) (by norm_num)
  obtain ⟨r5, hr5, UD⟩ := LL.us_dust h0 h1 (E := ℝ × ℝ) (b := 1) (by norm_num)
  have b1 : b0 γ < 1 := by have q := sq_nonneg (Ph γ cc); have := kk_lt h1; unfold b0; linarith
  set r := min (min r1 r3) (min r4 (min r5 (min (1 / 8) (1 - b0 γ)))) with hr
  have b1' : 0 < 1 - b0 γ := by linarith
  have r0 : 0 < r := by positivity
  have m1 : r ≤ r1 := (min_le_left _ _).trans (min_le_left _ _)
  have m3 : r ≤ r3 := (min_le_left _ _).trans (min_le_right _ _)
  have m4 : r ≤ r4 := (min_le_right _ _).trans (min_le_left _ _)
  have m5 : r ≤ r5 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have m6 : r ≤ 1 / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have m7 : r ≤ 1 - b0 γ := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨ε, Js, σ, μ, e0, e1, j0, j1, s0, s1, hμ, jb, je, sm, l0, hI, hC, s2, s3, s4⟩ := jump_numsL h0 h1 hp0 hpk hpm hp r0
  obtain ⟨L, hL, SW⟩ := SW ε Js e0 (by linarith) j0 (by linarith) (by linarith) je
  have eg := rpow_pos_of_pos e0 γ
  have je' : Js < ε := by
    by_contra hh; push Not at hh
    have := rpow_le_rpow e0.le hh h0.le
    have w := (abs_lt.1 jb).2
    have : Js ^ γ / ε ^ γ < 1 := by linarith
    rw [div_lt_iff₀ eg] at this; linarith
  set gp := (ε - Js) / 8 with hgp
  have gp0 : 0 < gp := by rw [hgp]; linarith
  -- the payoff after beating both
  have V0 : 0 ≤ EmV γ ε ε := by
    have := (cut_dust h0 h1 e0 e0 (by linarith)).1
    have := (DS ε e0 (by linarith)).1
    unfold EmV; linarith
  have cV : ContinuousAt (fun p : ℝ × ℝ => EmV γ p.1 p.2) (ε, ε) := by
    have l1 : LL (fun p : ℝ × ℝ => p.1) (ε, ε) := LL.of_cd (by fun_prop)
    have l2 : LL (fun p : ℝ × ℝ => p.2) (ε, ε) := LL.of_cd (by fun_prop)
    have lu := UD l1 l2 e0 (by simp only; linarith) e0 (by simp only; linarith) (by simp only; rw [div_self eg.ne', sub_self, abs_zero]; exact hr5)
    obtain ⟨u1, u2⟩ := us_mem h0 h1 e0 e0 (by linarith : ε + ε < 1)
    have a1 := LL.lo h0 h1 l1 lu e0 u1 (by simp only; linarith)
    have a2 := LL.lo h0 h1 l2 ((LL.const 1).sub lu) e0 (by simp only; linarith) (by simp only; linarith)
    exact ((LL.const 1).sub (a1.add a2)).cont
  set b := 1 - ε - ε - Js with hb
  obtain ⟨η, hη, X⟩ := Win.ex h0 h1 (w := false) (a := Js) (b := b) (A0 := lowI γ ε Js) (B0 := WM γ (ε, ε, Js, 0) / 4) (A1 := highQ γ p0 pk pm (ε, ε, Js, 0)) (C0 := WM γ (ε, ε, Js, 0) / 4) (L := L) (V := EmV γ ε ε)
    j0 (by linarith) l0 hC.le hI hC hL V0 s0 s1 s2 s3 hμ
  obtain ⟨ζ, hζ, SW⟩ := SW η hη
  obtain ⟨δ, d0, d1, d2, d3, W⟩ := X (min (ζ / 4) gp) (by positivity)
  obtain ⟨rW, hrW, NW⟩ := Metric.eventually_nhds_iff.1 (Win.open h0 h1 W)
  obtain ⟨ξ, hξ, SW⟩ := SW (rW / 2) (by positivity)
  obtain ⟨rV, hrV, NV⟩ := Metric.continuousAt_iff.1 cV rW hrW
  have d1' := d1.trans_le (min_le_right _ _); have d1 := d1.trans_le (min_le_left _ _)
  have σδ : 0 < σ * δ := by positivity
  have σδ' : σ * δ < δ := mul_lt_of_lt_one_left d0 s1
  refine ⟨(δ, Js - σ * δ, b - (1 - σ) * δ, ε, ε), ⟨d0, sub_pos.2 d2, sub_pos.2 d3, e0, e0⟩, by simp only [hb]; ring, rfl, ?_⟩
  -- the neighbourhood
  have near : ∀ᶠ x : P5 in 𝓝 ((δ, Js - σ * δ, b - (1 - σ) * δ, ε, ε) : P5), ((|x.1 - δ| < min rW (min (ζ / 4) gp) ∧ |x.2.1 - (Js - σ * δ)| < min (rW / 2) (min (ζ / 4) gp) ∧ |x.2.2.1 - (b - (1 - σ) * δ)| < rW) ∧
      (|x.2.2.2.1 - ε| < min (min ξ rV) gp ∧ |x.2.2.2.2 - ε| < min (min ξ rV) gp)) ∧ ((0 < x.2.2.2.1 ∧ x.2.2.2.1 < r ∧ 0 < x.2.2.2.2 ∧ x.2.2.2.2 < r) ∧
      (1 / 4 * (x.2.2.2.1 ^ γ + x.2.2.2.2 ^ γ) < x.2.2.2.1 ^ γ ∧ 1 / 4 * (x.2.2.2.1 ^ γ + x.2.2.2.2 ^ γ) < x.2.2.2.2 ^ γ)) := by
    obtain ⟨c1, c2, c3, c4, c5, -⟩ := p5_cont (δ, Js - σ * δ, b - (1 - σ) * δ, ε, ε)
    have k := fun a : ℝ => @continuousAt_const P5 ℝ _ _ (δ, Js - σ * δ, b - (1 - σ) * δ, ε, ε) a
    have ab : ∀ {f : P5 → ℝ} {v t : ℝ}, ContinuousAt f (δ, Js - σ * δ, b - (1 - σ) * δ, ε, ε) → f (δ, Js - σ * δ, b - (1 - σ) * δ, ε, ε) = v → 0 < t → ∀ᶠ x in 𝓝 ((δ, Js - σ * δ, b - (1 - σ) * δ, ε, ε) : P5), |f x - v| < t :=
      fun {f v t} hf hv ht => ((hf.sub (k v)).abs).eventually_lt (k t) (by change |f (δ, Js - σ * δ, b - (1 - σ) * δ, ε, ε) - v| < t; rw [hv, sub_self, abs_zero]; exact ht)
    have pg4 : ContinuousAt (fun x : P5 => x.2.2.2.1 ^ γ) (δ, Js - σ * δ, b - (1 - σ) * δ, ε, ε) := c4.rpow_const (Or.inr h0.le)
    have pg5 : ContinuousAt (fun x : P5 => x.2.2.2.2 ^ γ) (δ, Js - σ * δ, b - (1 - σ) * δ, ε, ε) := c5.rpow_const (Or.inr h0.le)
    exact ((ab c1 rfl (by positivity)).and ((ab c2 rfl (by positivity)).and (ab c3 rfl hrW))).and ((ab c4 rfl (by positivity)).and (ab c5 rfl (by positivity))) |>.and
      ((((k 0).eventually_lt c4 e0).and ((c4.eventually_lt (k r) e1).and (((k 0).eventually_lt c5 e0).and (c5.eventually_lt (k r) e1)))).and
      ((((k (1 / 4)).mul (pg4.add pg5)).eventually_lt pg4 (by change 1 / 4 * (ε ^ γ + ε ^ γ) < ε ^ γ; linarith)).and (((k (1 / 4)).mul (pg4.add pg5)).eventually_lt pg5 (by change 1 / 4 * (ε ^ γ + ε ^ γ) < ε ^ γ; linarith))))
  refine near.mono ?_
  rintro ⟨δ', U, S, Q, R⟩ ⟨⟨⟨g1, g2, g3⟩, g4, g5⟩, ⟨g6, g7, g8, g9⟩, g10, g11⟩ hs tot
  intro V _ _ LL c o u s k m hLx hc hR h
  dsimp only at g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 hs tot h
  have G1 := g1.trans_le (min_le_left _ _); have G1' := g1.trans_le ((min_le_right _ _).trans (min_le_left _ _)); have G1'' := g1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have G2 := g2.trans_le (min_le_left _ _); have G2' := g2.trans_le ((min_le_right _ _).trans (min_le_left _ _)); have G2'' := g2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have G4 := g4.trans_le (min_le_right _ _); have G5 := g5.trans_le (min_le_right _ _)
  obtain ⟨J', A, C, a1, a2, a3, ST, LO⟩ := SW Q R (g4.trans_le ((min_le_left _ _).trans (min_le_left _ _))) (g5.trans_le ((min_le_left _ _).trans (min_le_left _ _))) hs
  have hV := NV (x := (Q, R)) (by rw [dist_eq_norm, Prod.mk_sub_mk, Prod.norm_def]; exact max_lt (g4.trans_le ((min_le_left _ _).trans (min_le_right _ _))) (g5.trans_le ((min_le_left _ _).trans (min_le_right _ _))))
  rw [Real.dist_eq] at hV
  obtain ⟨x1, x2⟩ := abs_lt.1 a1; obtain ⟨x3, x4⟩ := abs_lt.1 G2; obtain ⟨x5, x6⟩ := abs_lt.1 G2'; obtain ⟨x7, x8⟩ := abs_lt.1 G1'
  have W' := NW (y := ((δ', U, S, J' - U), (A, C, lowI γ ε Js + η, WM γ (ε, ε, Js, 0) / 4 + η, EmV γ Q R))) (by
    rw [dist_eq_norm]
    simp only [Prod.mk_sub_mk, Prod.norm_def, Real.norm_eq_abs, sub_self, abs_zero]
    refine max_lt (max_lt G1 (max_lt (by linarith) (max_lt g3 ?_))) (max_lt (by linarith) (max_lt (by linarith) (max_lt hrW (max_lt hrW hV))))
    rw [abs_lt]; constructor <;> linarith)
  dsimp only at W'
  have v1 : 0 ≤ EmV γ Q R := by
    have := (cut_dust h0 h1 g6 g8 (by linarith)).1
    have := (DS Q g6 (by linarith)).1; have := (DS R g8 (by linarith)).1
    unfold EmV; linarith
  have N := Win.none h0 h1 hL.le v1 s4 W'
  obtain ⟨dp, Up, Sp, xp, xd, Ap, Cp, Ap', Cp', -, -, o1, o2, o3⟩ := W'
  have small : ∀ z, z ≤ δ' → U + z < Q ∧ U + z < R := fun z z1 => by
    obtain ⟨y1, y2⟩ := abs_lt.1 G1''; obtain ⟨y3, y4⟩ := abs_lt.1 G2''; obtain ⟨y5, y6⟩ := abs_lt.1 G4; obtain ⟨y7, y8⟩ := abs_lt.1 G5
    constructor <;> linarith
  set T := vl γ U S (J' - U) (δ' - (J' - U)) A C (EmV γ Q R) with hT
  have rng : ∀ z, 0 ≤ z → z ≤ δ' → |U + z - Js| < ζ := fun z z0 z1 => by rw [abs_lt]; constructor <;> linarith
  have k4 : ∀ z v1 v2 v3, 0 ≤ z → z ≤ δ' → v3 ≤ EmV γ Q R → (∃ v', StL γ p0 pk pm Q R (U + z) True v1 v') → ((∃ v', StL γ p0 pk pm Q R (U + z) False v' v2) ∨ v2 = 0) → vl γ U S z (δ' - z) v1 v2 v3 < T := by
    rintro z v1 v2 v3 z0 z1 e3 ⟨v', q1⟩ q2
    refine N z v1 v2 v3 z0 z1 e3 (fun hz => ?_) (fun hz => ?_)
    · refine ⟨((ST _ _ _ _ (rng z z0 z1) q1).1 (by linarith)).1, ?_⟩
      rcases q2 with ⟨v'', q2⟩ | rfl
      · exact ((ST _ _ _ _ (rng z z0 z1) q2).1 (by linarith)).2
      · exact Cp'.le
    · have e : U + z - J' = z - (J' - U) := by ring
      refine ⟨by rw [← e]; exact ((ST _ _ _ _ (rng z z0 z1) q1).2 (by linarith)).2 trivial, ?_⟩
      rcases q2 with ⟨v'', q2⟩ | rfl
      · rw [← e]; exact ((ST _ _ _ _ (rng z z0 z1) q2).2 (by linarith)).1
      · have := mul_nonneg hL.le (by linarith : 0 ≤ z - (J' - U)); linarith
  have hM := hLx.nice h0 h1 o
  have hT1 : total c = 1 := by
    have : total c = ∑ j ∈ c.active, c.res j := (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => hc.zero x hx).symm
    rw [this, h.act, Finset.sum_insert (by simp [h.ou, h.os, h.ok, h.om]), Finset.sum_insert (by simp [h.us, h.uk, h.um]), Finset.sum_insert (by simp [h.sk, h.sm]), Finset.sum_pair h.km,
      h.ro, h.ru, h.rs, h.rk, h.rm]; linarith
  have zb : ∀ a : Attack V, a.Valid (LL.at o).G c o → 0 ≤ stk a u ∧ stk a u ≤ δ' ∧ stk a u + stk a s = δ' := fun a hv => by
    have sum := stk_sum hv (h.targets hv)
    rw [Finset.sum_pair h.us, h.ro] at sum
    have := stk_nonneg hv u; have := stk_nonneg hv s
    exact ⟨by assumption, by linarith, sum⟩
  refine fork_noneL h0 h1 (P1 := fun z v => ∃ v', StL γ p0 pk pm Q R (U + z) True v v') (P2 := fun z v => ∃ v', StL γ p0 pk pm Q R (U + z) False v' v) hLx hc h hT1 dp Up Sp
    (AL Q R g6 (by linarith) g8 (by linarith) g10.le g11.le) v1 o1 o2 o3 (fun z v1 v2 v3 a b c d e => k4 z v1 v2 v3 a b c d (Or.inl e)) (fun v1 q1 => ?_) (fun t ht => ?_) ?_ ?_
  · have := k4 δ' v1 0 0 dp.le le_rfl (by assumption) q1 (Or.inr rfl)
    have e : vl γ U S δ' (δ' - δ') v1 0 0 = win (tullock γ) δ' U * v1 := by
      unfold vl; rw [sub_self, win0 h0 h1]; ring
    rwa [e] at this
  · obtain ⟨κ, hκ, Z⟩ := near_best h0 h1 Up Sp xp xd ht
    obtain ⟨ω, hω, LO⟩ := LO κ hκ
    set e := min (κ / 2) (ω / 2) with he
    have e0 : 0 < e := by positivity
    have e1 : e ≤ κ / 2 := min_le_left _ _
    have e2 : e ≤ ω / 2 := min_le_right _ _
    obtain ⟨b1, b2⟩ := Z (J' - U + e) (by linarith) (by linarith)
    refine ⟨J' - U + e, by linarith, by linarith, ?_⟩
    rintro v1 v2 ⟨v', q1⟩ ⟨v'', q2⟩
    exact (b2 v1 v2 _ ((LO _ _ _ _ (by linarith) (by linarith) q1).2 trivial) (LO _ _ _ _ (by linarith) (by linarith) q2).1 le_rfl).le
  · intro a hv hu v hK
    obtain ⟨z0, z1, sum⟩ := zb a hv
    have su := Finset.singleton_subset_iff.2 hu
    have fu := (h.one_u hv hu).cong (J' := 1 - (U + stk a u) - Q - R) (I' := U + stk a u) (by linarith) (by ring) rfl rfl
    exact ⟨v s, V, inferInstance, inferInstance, LL, _, o, s, k, m, _, v, hLx, hc.after hM.heir hv su, by rw [← hT1]; exact total_after hv su, fu, hK, rfl, rfl, fun _ b' hb ht t1 t2 => hR _ b' hb ht (by rw [fu.ri, fu.rk]; exact (small _ z1).1) (by rw [fu.ri, fu.rm]; exact (small _ z1).2) t1 t2⟩
  · intro a hv hs' v hK
    obtain ⟨z0, z1, sum⟩ := zb a hv
    have ss := Finset.singleton_subset_iff.2 hs'
    have fs := (h.one_s hv hs').cong (J' := 1 - (U + stk a u) - Q - R) (I' := U + stk a u) (by linarith) rfl rfl rfl
    exact ⟨v u, V, inferInstance, inferInstance, LL, _, u, o, k, m, _, v, hLx, hc.after hM.heir hv ss, by rw [← hT1]; exact total_after hv ss, Fan.at' u fs, hK, rfl, rfl, fun hh => hh.elim⟩

end

end SR06
