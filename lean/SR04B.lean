/- SR04B: three neighbouring rulers, the two signs of the second derivative combined. -/
import SR04A

open Real

namespace SR04

variable {γ u v ub : ℝ}

/-- Winning probability of the defender who holds `u` times the stake sent against him. -/
noncomputable def wn (γ u : ℝ) : ℝ := u ^ γ / (1 + u ^ γ)

theorem wn_pos (hu : 0 < u) : 0 < wn γ u := div_pos (rpow_pos_of_pos hu _) (one_add_pow_pos hu)

theorem wn_mono (h0 : 0 < γ) (hu : 0 < u) (huv : u ≤ v) : wn γ u ≤ wn γ v := by
  have a := rpow_le_rpow hu.le huv h0.le
  have b := rpow_pos_of_pos hu γ
  rw [wn, wn, div_le_div_iff₀ (one_add_pow_pos hu) (one_add_pow_pos (hu.trans_le huv))]; nlinarith

theorem wn_le_half (h0 : 0 < γ) (hu : 0 < u) (h : u ≤ 1) : wn γ u ≤ 1 / 2 := by
  have := wn_mono (γ := γ) h0 hu h
  refine this.trans (le_of_eq ?_); simp [wn]; norm_num

/-- **The two scaled second derivatives together.**  `v` is the ratio on the side of the ruler `c` with the smaller
territory after the fight, `u` and `ub` the ratios of the defenders `c` and `b` to the stakes sent against them. -/
theorem sum_pos (h0 : 0 < γ) (h1 : γ < 1) (hu : 0 < u) (hv : 0 < v) (hb : 0 < ub) (hv1 : v < 1)
    (h : S γ v ≤ S γ u ∨ (v ≤ u ∧ u < 1)) :
    0 < FF γ (S γ (1 / v)) (S γ ub) (1 / v) ub + v ^ γ / v ^ 2 * FF γ (S γ v) (S γ u) v u := by
  have hV := rpow_pos_of_pos hv γ
  have s0 := S_pos (γ := γ) hv
  have r0 := S_pos (γ := γ) hu
  have b0 := S_pos (γ := γ) hb
  have s1 := S_lt_one h1 hv hv1
  have es := S_mul (γ := γ) hv
  have er := S_mul (γ := γ) hu
  have ebb := S_mul (γ := γ) hb
  have kr := key_two h0 h1 hu
  have kb := key_two h0 h1 hb
  have eb := S_inv (γ := γ) hv
  have t0 : 0 < v ^ γ / v := div_pos hV hv
  -- the balance bracket of the two defenders
  have Er : 0 < 2 * γ * (S γ u - 1) + (1 - γ) * (1 + u) := by
    have p := one_add_pow_pos (γ := γ) hu
    have : 0 < (1 + u ^ γ) * (2 * γ * (S γ u - 1) + (1 - γ) * (1 + u)) := by
      have : (1 + u ^ γ) * (2 * γ * (S γ u - 1) + (1 - γ) * (1 + u))
          = (1 - γ) * ((1 + u) * (1 + u ^ γ)) - 2 * γ * (u ^ γ - u) := by linear_combination 2 * γ * er
      rw [this]; linarith
    exact (mul_pos_iff_of_pos_left p).1 this
  have Eb : 0 < 2 * γ * (S γ ub - 1) + (1 - γ) * (1 + ub) := by
    have p := one_add_pow_pos (γ := γ) hb
    have : 0 < (1 + ub ^ γ) * (2 * γ * (S γ ub - 1) + (1 - γ) * (1 + ub)) := by
      have : (1 + ub ^ γ) * (2 * γ * (S γ ub - 1) + (1 - γ) * (1 + ub))
          = (1 - γ) * ((1 + ub) * (1 + ub ^ γ)) - 2 * γ * (ub ^ γ - ub) := by linear_combination 2 * γ * ebb
      rw [this]; linarith
    exact (mul_pos_iff_of_pos_left p).1 this
  -- `θ ρ ≥ 1` in the second case
  have thr : v ≤ u → u < 1 → 1 ≤ v ^ γ / v * S γ u := by
    intro h2 h3
    have a1 : u ^ γ / u ≤ v ^ γ / v := by
      rw [← rpow_sub_one hu.ne', ← rpow_sub_one hv.ne']
      exact rpow_le_rpow_of_nonpos hv h2 (by linarith)
    have a2 : 1 < S γ (1 / u) := one_lt_S h1 ((one_lt_div hu).2 h3)
    rw [S_inv hu] at a2
    exact a2.le.trans (mul_le_mul_of_nonneg_right a1 r0.le)
  have half := half_le_S h0 h1 hu
  rw [eb]
  have sum1 : v ^ γ / v * S γ v + S γ v / v = 1 + 1 / v := by
    field_simp; linear_combination es
  have eV2 : v ^ γ / v ^ 2 = v ^ γ / v / v := by rw [div_div, sq]
  rw [eV2]
  generalize S γ v = σ at *
  generalize S γ u = ρ at *
  generalize S γ ub = β at *
  generalize v ^ γ / v = θ at *
  have ident : FF γ (θ * σ) β (1 / v) ub + θ / v * FF γ σ ρ v u
      = 2 * γ * (β ^ 2 - θ * σ * β) + (1 - γ) * (β * (1 + ub))
        + θ / v * (2 * γ * (ρ ^ 2 - σ * ρ) + (1 - γ) * (ρ * (1 + u))) := by
    have vv : v * v⁻¹ = 1 := mul_inv_cancel₀ hv.ne'
    unfold FF; linear_combination 2 * γ * θ * σ * sum1 - θ * σ * (γ - 1) * vv
  rw [ident]
  have tv : 0 < θ / v := div_pos t0 hv
  have es2 : θ * σ - 1 = (1 - σ) / v := by
    have : σ / v = 1 + 1 / v - θ * σ := by linarith
    rw [sub_div, this]; ring
  have sb1 : 0 < θ * σ - 1 := by rw [es2]; exact div_pos (by linarith) hv
  -- second bracket
  have B2 : 0 < θ / v * (2 * γ * (ρ ^ 2 - σ * ρ) + (1 - γ) * (ρ * (1 + u))) - 2 * γ * θ * ρ * (θ * σ - 1) := by
    have : θ / v * (2 * γ * (ρ ^ 2 - σ * ρ) + (1 - γ) * (ρ * (1 + u))) - 2 * γ * θ * ρ * (θ * σ - 1)
        = θ / v * ρ * (2 * γ * (ρ - 1) + (1 - γ) * (1 + u)) := by rw [es2]; field_simp; ring
    rw [this]; positivity
  -- first bracket
  have B1 : 0 < β * (2 * γ * (β - 1) + (1 - γ) * (1 + ub)) := mul_pos b0 Eb
  have B1' : 0 < (1 - γ) * (β * (1 + ub)) := mul_pos (by linarith) (mul_pos b0 (by linarith))
  rcases le_or_gt (θ * σ) β with c | c
  · have : 0 ≤ 2 * γ * θ * ρ * (θ * σ - 1) := by positivity
    have : 0 ≤ 2 * γ * β * (β - θ * σ) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  rcases le_or_gt β (θ * ρ) with d | d
  · have : 0 ≤ 2 * γ * (θ * ρ - β) * (θ * σ - 1) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) sb1.le
    nlinarith
  · have hh : ρ < σ := by
      by_contra hc
      have := mul_le_mul_of_nonneg_left (not_lt.1 hc) t0.le; linarith
    obtain ⟨h2, h3⟩ : v ≤ u ∧ u < 1 := h.resolve_left (not_le.2 hh)
    have h4 := thr h2 h3
    -- `β (θσ - β) ≤ θρ (θσ - θρ)`
    have h5 : θ * σ < 2 * (θ * ρ) := by nlinarith
    have h6 : 0 ≤ (β - θ * ρ) * (β + θ * ρ - θ * σ) := mul_nonneg (by linarith) (by linarith)
    have h7 : 0 ≤ 2 * γ * (θ * ρ) * (θ * ρ - 1) := mul_nonneg (by positivity) (by linarith)
    nlinarith

/-- With `b` at least a quarter of all resources and few forces sent against `c`, the pull of `b` is stronger. -/
theorem no_crit (h0 : 0 < γ) (h1 : γ < 1) (hv : 0 < v) (hvu : v ≤ u) (hS : S γ u < S γ v) (hv1 : v < 1)
    (hb : 1 / 3 ≤ ub) (hb1 : ub ≤ 1) :
    wn γ u * (v ^ γ / v * (S γ v - S γ u)) < wn γ ub * (S γ (1 / v) - S γ ub) := by
  have hu : 0 < u := hv.trans_le hvu
  have b0 : 0 < ub := by linarith
  have hV := rpow_pos_of_pos hv γ
  have hU := rpow_pos_of_pos hu γ
  have s1 := S_lt_one h1 hv hv1
  have u1 : u < 1 := by
    by_contra hc
    rcases (not_lt.1 hc).eq_or_lt with e | e
    · rw [← e, S_one] at hS; linarith
    · linarith [one_lt_S h1 e]
  have sb : S γ ub ≤ 1 := by
    rcases hb1.eq_or_lt with e | e
    · rw [e, S_one]
    · exact (S_lt_one h1 b0 e).le
  have wu := wn_le_half h0 hu u1.le
  have w0 := wn_pos (γ := γ) hu
  have wb : 1 / 4 ≤ wn γ ub := by
    refine le_trans ?_ (wn_mono h0 (by norm_num) hb)
    have : (1 / 3 : ℝ) ≤ (1 / 3 : ℝ) ^ γ := (self_lt_pow h1 (by norm_num) (by norm_num)).le
    rw [wn, div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  have a1 : u ^ γ / u ≤ v ^ γ / v := by
    rw [← rpow_sub_one hu.ne', ← rpow_sub_one hv.ne']
    exact rpow_le_rpow_of_nonpos hv hvu (by linarith)
  have b1 : v / v ^ γ ≤ u / u ^ γ := by
    rw [div_le_div_iff₀ hV hU]; rw [div_le_div_iff₀ hu hv] at a1; linarith
  have uU : u / u ^ γ < 1 := by rw [div_lt_one hU]; exact self_lt_pow h1 hu u1
  -- explicit forms
  have f1 : S γ (1 / v) - 1 = v ^ γ / v * (1 - v / v ^ γ) / (1 + v ^ γ) := by
    rw [S_inv hv, S]; have := one_add_pow_pos (γ := γ) hv; field_simp; ring
  have f2 : S γ v - S γ u = wn γ u * (1 - u / u ^ γ) - v ^ γ / (1 + v ^ γ) * (1 - v / v ^ γ) := by
    rw [S, S, wn]; have := one_add_pow_pos (γ := γ) hv; have := one_add_pow_pos (γ := γ) hu; field_simp; ring
  have t0 : 0 < v ^ γ / v := div_pos hV hv
  have p1 := one_add_pow_pos (γ := γ) hv
  have q0 : 0 < v ^ γ / (1 + v ^ γ) := div_pos hV p1
  have q1 : 1 / (1 + v ^ γ) = 1 - v ^ γ / (1 + v ^ γ) := by field_simp; ring
  have f1' : S γ (1 / v) - 1 = v ^ γ / v * ((1 - v / v ^ γ) * (1 - v ^ γ / (1 + v ^ γ))) := by rw [f1, ← q1]; ring
  have q2 : v ^ γ / (1 + v ^ γ) < 1 := by rw [div_lt_one p1]; linarith
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_left sb _) (wn_pos b0).le)
  rw [f1', f2]
  generalize wn γ ub = wb' at *
  generalize wn γ u = w at *
  generalize v ^ γ / (1 + v ^ γ) = q at *
  generalize v / v ^ γ = m at *
  generalize u / u ^ γ = n at *
  generalize v ^ γ / v = θ at *
  have g1 : 0 < 1 - n := by linarith
  have g2 : w * (w * (1 - n) - q * (1 - m)) ≤ w * (w - q) * (1 - n) := by
    have : q * (1 - n) ≤ q * (1 - m) := mul_le_mul_of_nonneg_left (by linarith) q0.le
    nlinarith
  have g3 : w * (w - q) < wb' * (1 - q) := by nlinarith
  have g4 : wb' * (1 - q) * (1 - n) ≤ wb' * ((1 - m) * (1 - q)) := by
    have : 0 ≤ wb' * (1 - q) * (n - m) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    nlinarith
  have g5 : w * (w * (1 - n) - q * (1 - m)) < wb' * ((1 - m) * (1 - q)) :=
    g2.trans_lt ((mul_lt_mul_of_pos_right g3 g1).trans_le g4)
  have := mul_lt_mul_of_pos_left g5 t0
  nlinarith

end SR04
