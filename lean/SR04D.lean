/- SR04D: three neighbouring rulers, uniqueness of the best division, proof by cases. -/
import SR04C

open Real Set

namespace SR04

variable {γ b c x y : ℝ}

theorem ratio_lt (_ : 0 < b) (h : b < x) (h1 : x < 1) : b / (x - b) < x / (1 - x) ↔ b < x ^ 2 := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]; constructor <;> intro h <;> nlinarith

theorem ratio_gt (_ : 0 < b) (h : b < x) (h1 : x < 1) : x / (1 - x) < b / (x - b) ↔ x ^ 2 < b := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]; constructor <;> intro h <;> nlinarith

theorem pd_pos (hb : 0 < b) (h : b < x) (h1 : x < 1) : 0 < pd γ b x :=
  mul_pos (wn_pos (div_pos hb (by linarith))) (wn_pos (div_pos (by linarith) (by linarith)))

theorem FF_diag (h1 : γ < 1) (h0 : 0 < γ) {u : ℝ} (hu : 1 ≤ u) : 0 < FF γ (S γ u) (S γ u) u u := by
  have s1 : 1 ≤ S γ u := by
    rcases hu.eq_or_lt with e | e
    · rw [← e, S_one]
    · exact (one_lt_S h1 e).le
  unfold FF
  have : 0 < S γ u * (γ * (S γ u - 1) + (1 - γ) * u) := by
    refine mul_pos (by linarith) ?_
    have : 0 ≤ γ * (S γ u - 1) := mul_nonneg h0.le (by linarith)
    have : 0 < (1 - γ) * u := mul_pos (by linarith) (by linarith)
    linarith
  nlinarith

/-- Shape of the payoff of a defender with at least a quarter of all resources. -/
theorem big_sign (h0 : 0 < γ) (h1 : γ < 1) (hb : 1 / 4 ≤ b) (h : b < x) (hx : x < 1) :
    (b < x ^ 2 → S γ (b / (x - b)) < S γ (x / (1 - x))) ∧ (x ^ 2 < b → S γ (x / (1 - x)) < S γ (b / (x - b))) := by
  have b0 : 0 < b := by linarith
  have a1 : 0 < x - b := by linarith
  have a2 : 0 < 1 - x := by linarith
  constructor
  · intro hs
    have huv := (ratio_lt b0 h hx).2 hs
    have x2 : 1 / 2 < x := by nlinarith
    have v1 : 1 < x / (1 - x) := (one_lt_div a2).2 (by linarith)
    rcases lt_or_ge (b / (x - b)) 1 with hu | hu
    · exact (S_lt_one h1 (div_pos b0 a1) hu).trans (one_lt_S h1 v1)
    · exact S_mono h0 h1 hu huv
  · intro hs
    have huv := (ratio_gt b0 h hx).2 hs
    rcases lt_or_ge (x / (1 - x)) 1 with hv | hv
    · have x2 : x < 1 / 2 := by rw [div_lt_one a2] at hv; linarith
      have u1 : 1 < b / (x - b) := (one_lt_div a1).2 (by linarith)
      exact (S_lt_one h1 (div_pos (by linarith) a2) hv).trans (one_lt_S h1 u1)
    · exact S_mono h0 h1 hv huv

theorem big_FF (h0 : 0 < γ) (h1 : γ < 1) (hb : 1 / 4 ≤ b) (h : b < x) (hx : x < 1) :
    0 < FF γ (S γ (x / (1 - x))) (S γ (b / (x - b))) (x / (1 - x)) (b / (x - b)) := by
  have b0 : 0 < b := by linarith
  have a1 : 0 < x - b := by linarith
  have a2 : 0 < 1 - x := by linarith
  obtain ⟨p, q⟩ := big_sign h0 h1 hb h hx
  rcases lt_trichotomy (x ^ 2) b with hs | hs | hs
  · exact FF_pos' h0 h1 (div_pos (by linarith) a2) ((ratio_gt b0 h hx).2 hs) (q hs).le
  · have e : b / (x - b) = x / (1 - x) := by rw [div_eq_div_iff a1.ne' a2.ne', ← hs]; ring
    rw [e]
    have x2 : 1 / 2 ≤ x := by nlinarith
    exact FF_diag h1 h0 ((one_le_div a2).2 (by linarith))
  · exact FF_pos h0 h1 (div_pos b0 a1) ((ratio_lt b0 h hx).2 hs) (p hs).le

theorem pd1_sign (h0 : 0 < γ) (hb : 0 < b) (h : b < x) (h1 : x < 1) :
    (0 < pd1 γ b x ↔ S γ (b / (x - b)) < S γ (x / (1 - x))) ∧ (pd1 γ b x < 0 ↔ S γ (x / (1 - x)) < S γ (b / (x - b))) := by
  have p := mul_pos h0 (pd_pos (γ := γ) hb h h1)
  have hx : 0 < x := by linarith
  unfold pd1
  constructor
  · rw [mul_pos_iff_of_pos_left p, div_pos_iff_of_pos_right hx, sub_pos]
  · rw [← neg_pos, ← mul_neg, ← neg_div, neg_sub, mul_pos_iff_of_pos_left p, div_pos_iff_of_pos_right hx, sub_pos]

theorem pd2_pos (h0 : 0 < γ) (hb : 0 < b) (h : b < x) (h1 : x < 1)
    (hF : 0 < FF γ (S γ (x / (1 - x))) (S γ (b / (x - b))) (x / (1 - x)) (b / (x - b))) : 0 < pd2 γ b x :=
  mul_pos (mul_pos h0 (pd_pos hb h h1)) (div_pos hF (pow_pos (by linarith) 2))

/-- **At a quarter or more on one side, every critical division is a strict local minimum of the losses.** -/
theorem crit_big (h0 : 0 < γ) (h1 : γ < 1) (hb : 1 / 4 ≤ b) (hc : 0 < c) (h : b < x) (hx : x < 1 - c)
    (e : pd1 γ b x - pd1 γ c (1 - x) = 0) : 0 < pd2 γ b x + pd2 γ c (1 - x) := by
  have b0 : 0 < b := by linarith
  have x1 : x < 1 := by linarith
  have y1 : 1 - x < 1 := by linarith
  have yc : c < 1 - x := by linarith
  have Fb := big_FF h0 h1 hb h x1
  have Pb := pd2_pos h0 b0 h x1 Fb
  obtain ⟨p1, p2⟩ := pd1_sign (γ := γ) h0 b0 h x1
  obtain ⟨q1, q2⟩ := pd1_sign (γ := γ) h0 hc yc y1
  obtain ⟨k1, k2⟩ := big_sign h0 h1 hb h x1
  -- enough: the scaled second derivative on the side of `c`
  have enough : 0 ≤ FF γ (S γ ((1 - x) / (1 - (1 - x)))) (S γ (c / (1 - x - c))) ((1 - x) / (1 - (1 - x))) (c / (1 - x - c)) →
      0 < pd2 γ b x + pd2 γ c (1 - x) := fun hF => by
    have : 0 ≤ pd2 γ c (1 - x) := mul_nonneg (mul_pos h0 (pd_pos hc yc y1)).le (div_nonneg hF (by positivity))
    linarith
  by_contra hcon
  have Fc := not_le.1 fun hF => hcon (enough hF)
  have u0 : 0 < c / (1 - x - c) := div_pos hc (by linarith)
  have v0 : 0 < (1 - x) / (1 - (1 - x)) := div_pos (by linarith) (by linarith)
  -- where the first derivative of the side of `c` points inwards
  have o1 : c < (1 - x) ^ 2 → S γ ((1 - x) / (1 - (1 - x))) < S γ (c / (1 - x - c)) := fun hs => by
    by_contra hS
    exact absurd (FF_pos h0 h1 u0 ((ratio_lt hc yc y1).2 hs) (not_lt.1 hS)) (not_lt.2 Fc.le)
  have o2 : (1 - x) ^ 2 < c → S γ (c / (1 - x - c)) < S γ ((1 - x) / (1 - (1 - x))) := fun hs => by
    by_contra hS
    exact absurd (FF_pos' h0 h1 v0 ((ratio_gt hc yc y1).2 hs) (not_lt.1 hS)) (not_lt.2 Fc.le)
  have eqd : c = (1 - x) ^ 2 → c / (1 - x - c) = (1 - x) / (1 - (1 - x)) := fun hs => by
    rw [div_eq_div_iff (by linarith) (by linarith)]; rw [hs]; ring
  rcases le_or_gt x (1 / 2) with hx2 | hx2
  · -- the side of `c` is the larger one
    have v1 : 1 ≤ (1 - x) / (1 - (1 - x)) := (one_le_div (by linarith)).2 (by linarith)
    have hsx : x ^ 2 ≤ b := by nlinarith
    have nb : pd1 γ b x ≤ 0 := by
      by_contra hp
      have t1 := p1.1 (not_le.1 hp)
      rcases hsx.eq_or_lt with e1 | e1
      · have t2 : b / (x - b) = x / (1 - x) := by rw [div_eq_div_iff (by linarith) (by linarith), ← e1]; ring
        rw [t2] at t1; exact lt_irrefl _ t1
      · linarith [k2 e1]
    have nc : pd1 γ c (1 - x) ≤ 0 := by linarith
    have hS : S γ ((1 - x) / (1 - (1 - x))) ≤ S γ (c / (1 - x - c)) := by
      by_contra hp; linarith [q1.2 (not_le.1 hp)]
    rcases lt_trichotomy (c / (1 - x - c)) ((1 - x) / (1 - (1 - x))) with t | t | t
    · rcases lt_or_ge (c / (1 - x - c)) 1 with u1 | u1
      · have : 1 ≤ S γ ((1 - x) / (1 - (1 - x))) := by
          rcases v1.eq_or_lt with e1 | e1
          · rw [← e1, S_one]
          · exact (one_lt_S h1 e1).le
        linarith [S_lt_one h1 u0 u1]
      · linarith [S_mono h0 h1 u1 t]
    · rw [t] at Fc; linarith [FF_diag h1 h0 v1]
    · linarith [FF_pos' h0 h1 v0 t hS]
  · -- the side of `b` is the larger one
    have v1 : (1 - x) / (1 - (1 - x)) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    have inv : x / (1 - x) = 1 / ((1 - x) / (1 - (1 - x))) := by rw [one_div_div]; ring
    have ub0 : 0 < b / (x - b) := div_pos b0 (by linarith)
    -- a common factor of the second derivatives
    have fact : ∀ {v ub uc Fb Fc : ℝ}, 0 < v → 0 < 1 + v ^ γ → wn γ (1 / v) * (1 + v ^ γ) = 1 := by
      intro v _ _ _ _ hv hV
      have := (rpow_pos_of_pos hv γ).ne'
      rw [wn, div_rpow zero_le_one hv.le, one_rpow]; field_simp; ring
    have final : wn γ (c / (1 - x - c)) ≤ wn γ (b / (x - b)) →
        (S γ ((1 - x) / (1 - (1 - x))) ≤ S γ (c / (1 - x - c)) ∨
          ((1 - x) / (1 - (1 - x)) ≤ c / (1 - x - c) ∧ c / (1 - x - c) < 1)) → False := by
      intro hw hh
      have sp := sum_pos (γ := γ) h0 h1 u0 v0 ub0 v1 hh
      apply hcon
      have w0 := wn_pos (γ := γ) u0
      have w1 := wn_pos (γ := γ) ub0
      rw [inv] at Fb
      have ex : x = 1 / (1 + (1 - x) / (1 - (1 - x))) := by field_simp; ring
      have ey : 1 - x = (1 - x) / (1 - (1 - x)) / (1 + (1 - x) / (1 - (1 - x))) := by field_simp; ring
      have hV := one_add_pow_pos (γ := γ) v0
      have f1 := fact (ub := 0) (uc := 0) (Fb := 0) (Fc := 0) v0 hV
      have f2 : wn γ ((1 - x) / (1 - (1 - x))) * (1 + ((1 - x) / (1 - (1 - x))) ^ γ) = ((1 - x) / (1 - (1 - x))) ^ γ := by
        rw [wn]; field_simp
      have i1 : 1 / x ^ 2 = (1 + (1 - x) / (1 - (1 - x))) ^ 2 := by field_simp; ring
      have i2 : 1 / (1 - x) ^ 2 = (1 + (1 - x) / (1 - (1 - x))) ^ 2 / ((1 - x) / (1 - (1 - x))) ^ 2 := by field_simp; ring
      have r1 : pd2 γ b x + pd2 γ c (1 - x) = γ * (wn γ (b / (x - b)) * wn γ (1 / ((1 - x) / (1 - (1 - x)))) *
          FF γ (S γ (1 / ((1 - x) / (1 - (1 - x))))) (S γ (b / (x - b))) (1 / ((1 - x) / (1 - (1 - x)))) (b / (x - b)) * (1 / x ^ 2)
          + wn γ (c / (1 - x - c)) * wn γ ((1 - x) / (1 - (1 - x))) *
          FF γ (S γ ((1 - x) / (1 - (1 - x)))) (S γ (c / (1 - x - c))) ((1 - x) / (1 - (1 - x))) (c / (1 - x - c)) * (1 / (1 - x) ^ 2)) := by
        rw [pd2, pd2, pd, pd, inv]; ring
      rw [r1, i1, i2]
      generalize FF γ (S γ (1 / ((1 - x) / (1 - (1 - x))))) (S γ (b / (x - b))) (1 / ((1 - x) / (1 - (1 - x)))) (b / (x - b)) = A at *
      generalize FF γ (S γ ((1 - x) / (1 - (1 - x)))) (S γ (c / (1 - x - c))) ((1 - x) / (1 - (1 - x))) (c / (1 - x - c)) = B at *
      generalize wn γ (1 / ((1 - x) / (1 - (1 - x)))) = P at *
      generalize wn γ ((1 - x) / (1 - (1 - x))) = Q at *
      generalize ((1 - x) / (1 - (1 - x))) ^ γ = V at *
      generalize (1 - x) / (1 - (1 - x)) = v at *
      generalize wn γ (b / (x - b)) = wb at *
      generalize wn γ (c / (1 - x - c)) = wc at *
      have P0 : 0 < P := by by_contra hP; nlinarith
      have eQ : Q = P * V := by
        have : Q * (1 + V) = P * V * (1 + V) := by linear_combination f2 - V * f1
        exact mul_right_cancel₀ hV.ne' this
      have : γ * (wb * P * A * (1 + v) ^ 2 + wc * Q * B * ((1 + v) ^ 2 / v ^ 2))
          = γ * P * (1 + v) ^ 2 * ((wb - wc) * A + wc * (A + V / v ^ 2 * B)) := by rw [eQ]; ring
      rw [this]
      have : 0 ≤ (wb - wc) * A := mul_nonneg (by linarith) Fb.le
      have : 0 < wc * (A + V / v ^ 2 * B) := mul_pos w0 sp
      have : 0 < (1 + v) ^ 2 := by positivity
      positivity
    rcases le_or_gt c ((1 - x) ^ 2) with hs | hs
    · -- the smaller side has passed its symmetric point
      refine final (wn_mono h0 u0 ?_) (Or.inl ?_)
      · rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith [sq_nonneg (x - 1 / 2), mul_nonneg (by linarith : 0 ≤ x) (sub_nonneg.2 hs), mul_nonneg (by linarith : 0 ≤ 1 - x) (by nlinarith [sq_nonneg (x - 1 / 2)] : 0 ≤ b - x * (1 - x))]
      · rcases hs.eq_or_lt with e1 | e1
        · rw [eqd e1]
        · exact (o1 e1).le
    · have hS := o2 hs
      have huv := (ratio_gt hc yc y1).2 hs
      have u1 : c / (1 - x - c) < 1 := by
        by_contra hu
        have : 1 ≤ S γ (c / (1 - x - c)) := by
          rcases (not_lt.1 hu).eq_or_lt with e1 | e1
          · rw [← e1, S_one]
          · exact (one_lt_S h1 e1).le
        linarith [S_lt_one h1 v0 v1]
      rcases le_or_gt (b / (x - b)) 1 with ub1 | ub1
      · -- no critical division here
        have ub3 : 1 / 3 ≤ b / (x - b) := by rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
        have nn := no_crit h0 h1 v0 huv.le hS v1 ub3 ub1
        have hV := one_add_pow_pos (γ := γ) v0
        have f1 := fact (ub := 0) (uc := 0) (Fb := 0) (Fc := 0) v0 hV
        have f2 : wn γ ((1 - x) / (1 - (1 - x))) * (1 + ((1 - x) / (1 - (1 - x))) ^ γ) = ((1 - x) / (1 - (1 - x))) ^ γ := by
          rw [wn]; field_simp
        have i1 : 1 / x = 1 + (1 - x) / (1 - (1 - x)) := by field_simp; ring
        have i2 : 1 / (1 - x) = (1 + (1 - x) / (1 - (1 - x))) / ((1 - x) / (1 - (1 - x))) := by field_simp; ring
        have r1 : pd1 γ b x - pd1 γ c (1 - x) = γ * (wn γ (b / (x - b)) * wn γ (1 / ((1 - x) / (1 - (1 - x)))) *
            (S γ (1 / ((1 - x) / (1 - (1 - x)))) - S γ (b / (x - b))) * (1 / x)
            - wn γ (c / (1 - x - c)) * wn γ ((1 - x) / (1 - (1 - x))) *
            (S γ ((1 - x) / (1 - (1 - x))) - S γ (c / (1 - x - c))) * (1 / (1 - x))) := by
          rw [pd1, pd1, pd, pd, inv]; ring
        rw [r1, i1, i2] at e
        generalize S γ (1 / ((1 - x) / (1 - (1 - x)))) = A at *
        generalize S γ ((1 - x) / (1 - (1 - x))) = B at *
        generalize wn γ (1 / ((1 - x) / (1 - (1 - x)))) = P at *
        generalize wn γ ((1 - x) / (1 - (1 - x))) = Q at *
        generalize ((1 - x) / (1 - (1 - x))) ^ γ = V at *
        generalize (1 - x) / (1 - (1 - x)) = v at *
        generalize wn γ (b / (x - b)) = wb at *
        generalize wn γ (c / (1 - x - c)) = wc at *
        have P0 : 0 < P := by by_contra hP; nlinarith
        have eQ : Q = P * V := by
          have : Q * (1 + V) = P * V * (1 + V) := by linear_combination f2 - V * f1
          exact mul_right_cancel₀ hV.ne' this
        have : γ * (wb * P * (A - S γ (b / (x - b))) * (1 + v) - wc * Q * (B - S γ (c / (1 - x - c))) * ((1 + v) / v))
            = γ * P * (1 + v) * (wb * (A - S γ (b / (x - b))) - wc * (V / v * (B - S γ (c / (1 - x - c))))) := by rw [eQ]; ring
        rw [this] at e
        have : 0 < γ * P * (1 + v) * (wb * (A - S γ (b / (x - b))) - wc * (V / v * (B - S γ (c / (1 - x - c))))) :=
          mul_pos (by positivity) (by linarith)
        linarith
      · exact final (wn_mono h0 u0 (u1.trans ub1).le) (Or.inr ⟨huv.le, u1⟩)

end SR04
