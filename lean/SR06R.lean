/- SR06R: **no best attack**, with the conditions written as finitely many strict inequalities, so that they survive small changes of all armies. -/
import SR05Y

open Filter Topology

set_option linter.unusedSectionVars false

namespace SR06

open Real SR03 SR04 SR05
open SR01 hiding stk
open Set (Icc)

variable {γ : ℝ}

/-- The conditions. `A`, `C` are the payoffs just beyond the jump at `x0`; before it they are at most `A'`, `C'`. `P`, `Q`, `F`, `μ` are fixed numbers. -/
structure Win (γ : ℝ) (w : Bool) (L P Q F μ δ U S x0 A C A' C' V : ℝ) : Prop where
  pd : 0 < δ
  pu : 0 < U
  ps : 0 < S
  px : 0 < x0
  px' : x0 < δ
  pa : 0 < A
  pc : 0 < C
  pa' : 0 < A'
  pc' : 0 < C'
  slope : L * δ * (1 / U ^ γ + 1 / S ^ γ) + (A * (γ * (x0 / δ) ^ (γ - 1)) / U ^ γ - C * (γ * ((δ - x0) / δ) ^ (γ - 1)) * S ^ γ / (δ ^ γ + S ^ γ) ^ 2 +
    |V - A - C| * δ ^ γ * (((x0 / δ) ^ (γ - 1) + ((δ - x0) / δ) ^ (γ - 1)) / (U ^ γ * S ^ γ))) < 0
  level : δ ^ γ * (|A' / U ^ γ - P| + |C' / S ^ γ - Q| + V * δ ^ γ / (U ^ γ * S ^ γ) + (F - μ)) < vl γ U S x0 (δ - x0) A C V
  one : δ < vl γ U S x0 (δ - x0) A C V
  two : win (tullock γ) δ (bif w then U else S) < vl γ U S x0 (δ - x0) A C V
  three : win (tullock γ) δ (bif w then S else U) * win (tullock γ) ((bif w then S else U) + δ) (bif w then U else S) < vl γ U S x0 (δ - x0) A C V

section
variable (h0 : 0 < γ) (h1 : γ < 1)
include h0 h1

set_option maxHeartbeats 1000000 in
theorem Win.none {w : Bool} {L P Q F μ δ U S x0 A C A' C' V : ℝ} (hL : 0 ≤ L) (v0 : 0 ≤ V) (hF : ∀ t ∈ Icc (0:ℝ) 1, P * t ^ γ + Q * (1 - t) ^ γ + μ ≤ F) (h : Win γ w L P Q F μ δ U S x0 A C A' C' V) :
    ∀ x v1 v2 v3, 0 ≤ x → x ≤ δ → v3 ≤ V → (x ≤ x0 → v1 ≤ A' ∧ v2 ≤ C') → (x0 < x → v1 ≤ A + L * (x - x0) ∧ v2 ≤ C + L * (x - x0)) →
      vl γ U S x (δ - x) v1 v2 v3 < vl γ U S x0 (δ - x0) A C V := by
  obtain ⟨δ0, U0, S0, x00, x01, a0, c0, a1, c1, H1, H2, -, -, -⟩ := h
  intro x v1 v2 v3 hx0 hx1 e3 lowc hic
  have dp := rpow_pos_of_pos δ0 γ
  have up := rpow_pos_of_pos U0 γ
  have sp := rpow_pos_of_pos S0 γ
  have zp : 0 ≤ x ^ γ := rpow_nonneg hx0 γ
  have wp : 0 ≤ (δ - x) ^ γ := rpow_nonneg (by linarith) γ
  have zd : x ^ γ ≤ δ ^ γ := rpow_le_rpow hx0 hx1 h0.le
  have wd : (δ - x) ^ γ ≤ δ ^ γ := rpow_le_rpow (by linarith) (by linarith) h0.le
  rcases le_or_gt x x0 with hx | hx
  · obtain ⟨e1, e2⟩ := lowc hx
    set t := x / δ with ht
    have tm : t ∈ Icc (0:ℝ) 1 := ⟨by positivity, (div_le_one δ0).2 hx1⟩
    have xt : x = t * δ := by rw [ht]; field_simp
    have z1 : x ^ γ = t ^ γ * δ ^ γ := by rw [xt]; exact mul_rpow tm.1 δ0.le
    have w1 : (δ - x) ^ γ = (1 - t) ^ γ * δ ^ γ := by rw [xt, show δ - t * δ = (1 - t) * δ by ring]; exact mul_rpow (by linarith [tm.2]) δ0.le
    have t0 := rpow_nonneg tm.1 γ
    have t1 : t ^ γ ≤ 1 := rpow_le_one tm.1 tm.2 h0.le
    have t2 := rpow_nonneg (by linarith [tm.2] : 0 ≤ 1 - t) γ
    have t3 : (1 - t) ^ γ ≤ 1 := rpow_le_one (by linarith [tm.2]) (by linarith [tm.1]) h0.le
    set p := win (tullock γ) x U with hp
    set q := win (tullock γ) (δ - x) S with hq
    have p0 : 0 ≤ p := win_nonneg hx0 U0.le
    have p1 : p ≤ 1 := win_le_one hx0 U0
    have q0 : 0 ≤ q := win_nonneg (by linarith) S0.le
    have q1 : q ≤ 1 := win_le_one (by linarith) S0
    have pu : p ≤ δ ^ γ * (t ^ γ / U ^ γ) := by
      rw [hp, twin, z1, mul_div_assoc', mul_comm (δ ^ γ)]; exact div_le_div_of_nonneg_left (by positivity) up (by have := mul_nonneg t0 dp.le; linarith)
    have qu : q ≤ δ ^ γ * ((1 - t) ^ γ / S ^ γ) := by
      rw [hq, twin, w1, mul_div_assoc', mul_comm (δ ^ γ)]; exact div_le_div_of_nonneg_left (by positivity) sp (by have := mul_nonneg t2 dp.le; linarith)
    have pu' : p ≤ δ ^ γ / U ^ γ := pu.trans (by rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (mul_le_of_le_one_right dp.le t1) up.le)
    have qu' : q ≤ δ ^ γ / S ^ γ := qu.trans (by rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (mul_le_of_le_one_right dp.le t3) sp.le)
    have b1 : p * (1 - q) * v1 ≤ p * A' := by
      have a1' := mul_le_mul_of_nonneg_left e1 (mul_nonneg p0 (by linarith : 0 ≤ 1 - q))
      have a2 : p * (1 - q) * A' ≤ p * A' := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right p0 (by linarith)) a1.le
      linarith
    have b2 : (1 - p) * q * v2 ≤ q * C' := by
      have a1' := mul_le_mul_of_nonneg_left e2 (mul_nonneg (by linarith : 0 ≤ 1 - p) q0)
      have a2 : (1 - p) * q * C' ≤ q * C' := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left q0 (by linarith)) c1.le
      linarith
    have b3 : p * q * v3 ≤ δ ^ γ / U ^ γ * (δ ^ γ / S ^ γ) * V := by
      have a1' := mul_le_mul_of_nonneg_left e3 (mul_nonneg p0 q0)
      have a2 := mul_le_mul_of_nonneg_right (mul_le_mul pu' qu' q0 (by positivity)) v0
      linarith
    have k1 := mul_le_mul_of_nonneg_right pu a1.le
    have k2 := mul_le_mul_of_nonneg_right qu c1.le
    have f := hF t tm
    have g1 : t ^ γ * (A' / U ^ γ) ≤ P * t ^ γ + |A' / U ^ γ - P| := by
      have a1' := le_abs_self (A' / U ^ γ - P)
      have a2 := mul_le_mul_of_nonneg_left a1' t0
      have a3 : t ^ γ * |A' / U ^ γ - P| ≤ |A' / U ^ γ - P| := mul_le_of_le_one_left (abs_nonneg _) t1
      linarith
    have g2 : (1 - t) ^ γ * (C' / S ^ γ) ≤ Q * (1 - t) ^ γ + |C' / S ^ γ - Q| := by
      have a1' := le_abs_self (C' / S ^ γ - Q)
      have a2 := mul_le_mul_of_nonneg_left a1' t2
      have a3 : (1 - t) ^ γ * |C' / S ^ γ - Q| ≤ |C' / S ^ γ - Q| := mul_le_of_le_one_left (abs_nonneg _) t3
      linarith
    have g3 : t ^ γ * (A' / U ^ γ) + (1 - t) ^ γ * (C' / S ^ γ) + V * δ ^ γ / (U ^ γ * S ^ γ) ≤
      |A' / U ^ γ - P| + |C' / S ^ γ - Q| + V * δ ^ γ / (U ^ γ * S ^ γ) + (F - μ) := by linarith
    have g4 := mul_le_mul_of_nonneg_left g3 dp.le
    have i1 : δ ^ γ * (t ^ γ / U ^ γ) * A' = δ ^ γ * (t ^ γ * (A' / U ^ γ)) := by ring
    have i2 : δ ^ γ * ((1 - t) ^ γ / S ^ γ) * C' = δ ^ γ * ((1 - t) ^ γ * (C' / S ^ γ)) := by ring
    have i3 : δ ^ γ / U ^ γ * (δ ^ γ / S ^ γ) * V = δ ^ γ * (V * δ ^ γ / (U ^ γ * S ^ γ)) := by field_simp
    rw [i1] at k1; rw [i2] at k2; rw [i3] at b3
    refine lt_of_le_of_lt ?_ H2
    unfold vl
    linarith only [b1, b2, b3, k1, k2, g4]
  · obtain ⟨e1, e2⟩ := hic hx
    set D := x - x0 with hD
    have D0 : 0 < D := by linarith
    have E0 : 0 < δ ^ γ * D / δ := by positivity
    have y00 : 0 < δ - x0 := by linarith
    set α := (x0 / δ) ^ (γ - 1) with hα
    set β := ((δ - x0) / δ) ^ (γ - 1) with hβ
    have α0 : 0 < α := rpow_pos_of_pos (by positivity) _
    have β0 : 0 < β := rpow_pos_of_pos (by positivity) _
    have k1 : x0 ^ (γ - 1) = α * (δ ^ γ / δ) := by
      rw [hα, div_rpow x00.le δ0.le, ← rpow_sub_one δ0.ne']; have := rpow_pos_of_pos δ0 (γ - 1); field_simp
    have k2 : (δ - x0) ^ (γ - 1) = β * (δ ^ γ / δ) := by
      rw [hβ, div_rpow y00.le δ0.le, ← rpow_sub_one δ0.ne']; have := rpow_pos_of_pos δ0 (γ - 1); field_simp
    have y1 : x ^ γ ≤ x0 ^ γ + γ * α * (δ ^ γ * D / δ) := by
      have := pow_tan h0 h1 hx0 x00
      rw [k1] at this
      refine this.trans (le_of_eq ?_); rw [hD]; ring
    have y2 : (δ - x) ^ γ ≤ (δ - x0) ^ γ - γ * β * (δ ^ γ * D / δ) := by
      have := pow_tan h0 h1 (by linarith : 0 ≤ δ - x) y00
      rw [k2] at this
      refine this.trans (le_of_eq ?_); rw [hD]; ring
    have y3 : (δ - x0) ^ γ - β * (δ ^ γ * D / δ) ≤ (δ - x) ^ γ := by
      have r1 : (δ - x) / (δ - x0) ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (by linarith) y00.le, (div_le_one y00).2 (by linarith)⟩
      have r2 : (δ - x) / (δ - x0) ≤ ((δ - x) / (δ - x0)) ^ γ := by
        rcases r1.1.eq_or_lt with e | e
        · rw [← e, zero_rpow h0.ne']
        · have := rpow_le_rpow_of_exponent_ge e r1.2 h1.le; rwa [rpow_one] at this
      have r3 : (δ - x) ^ γ = ((δ - x) / (δ - x0)) ^ γ * (δ - x0) ^ γ := by
        rw [← mul_rpow r1.1 y00.le]; congr 1; field_simp
      have r5 : (δ - x0) ^ γ = (δ - x0) * (β * (δ ^ γ / δ)) := by
        rw [← k2, rpow_sub_one y00.ne']; field_simp
      have r4 := mul_le_mul_of_nonneg_right r2 (rpow_nonneg y00.le γ)
      rw [r3]
      refine le_trans (le_of_eq ?_) r4
      nth_rewrite 2 [r5]
      nth_rewrite 1 [r5]
      rw [hD]; field_simp; ring
    have y4 : (δ - x0) ^ γ ≤ δ ^ γ := rpow_le_rpow y00.le (by linarith) h0.le
    have B1 : L * D * δ ^ γ * (1 / U ^ γ + 1 / S ^ γ) + δ ^ γ * D / δ * (A * (γ * α) / U ^ γ - C * (γ * β) * S ^ γ / (δ ^ γ + S ^ γ) ^ 2 +
        |V - A - C| * δ ^ γ * ((α + β) / (U ^ γ * S ^ γ))) < 0 := by
      have := mul_neg_of_pos_of_neg E0 H1
      refine lt_of_eq_of_lt ?_ this
      field_simp
    have := beyond dp up sp E0 α0 β0 h0 h1 (rpow_nonneg x00.le γ) wp zd y4 (rpow_le_rpow x00.le hx.le h0.le) y1 y2 y3 a0 c0 (by positivity : 0 ≤ L * D) e1 e2 e3 B1
    unfold vl; simp only [twin]
    exact this

/-- All the numbers. -/
abbrev P9 := (ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ × ℝ)

/-- The conditions are open in all the numbers. -/
theorem Win.open {w : Bool} {L P Q F μ δ U S x0 A C A' C' V : ℝ} (h : Win γ w L P Q F μ δ U S x0 A C A' C' V) :
    ∀ᶠ q : P9 in 𝓝 ((δ, U, S, x0), (A, C, A', C', V)), Win γ w L P Q F μ q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 := by
  obtain ⟨pd, pu, ps, px, px', pa, pc, pa', pc', H1, H2, H3, H4, H5⟩ := h
  set b : P9 := ((δ, U, S, x0), (A, C, A', C', V)) with hb
  have dp := rpow_pos_of_pos pd γ
  have up := rpow_pos_of_pos pu γ
  have sp := rpow_pos_of_pos ps γ
  have c1 : ContinuousAt (fun q : P9 => q.1.1) b := by fun_prop
  have c2 : ContinuousAt (fun q : P9 => q.1.2.1) b := by fun_prop
  have c3 : ContinuousAt (fun q : P9 => q.1.2.2.1) b := by fun_prop
  have c4 : ContinuousAt (fun q : P9 => q.1.2.2.2) b := by fun_prop
  have c5 : ContinuousAt (fun q : P9 => q.2.1) b := by fun_prop
  have c6 : ContinuousAt (fun q : P9 => q.2.2.1) b := by fun_prop
  have c7 : ContinuousAt (fun q : P9 => q.2.2.2.1) b := by fun_prop
  have c8 : ContinuousAt (fun q : P9 => q.2.2.2.2.1) b := by fun_prop
  have c9 : ContinuousAt (fun q : P9 => q.2.2.2.2.2) b := by fun_prop
  have wi : ∀ {f g : P9 → ℝ}, ContinuousAt f b → ContinuousAt g b → 0 < f b → 0 < g b → ContinuousAt (fun q => win (tullock γ) (f q) (g q)) b := fun {f g} hf hg a a' => by
    simp only [twin]
    have x1 := hf.rpow_const (p := γ) (Or.inr h0.le); have x2 := hg.rpow_const (p := γ) (Or.inr h0.le)
    exact x1.div (x1.add x2) (by have := rpow_pos_of_pos a γ; have := rpow_pos_of_pos a' γ; positivity)
  have cv : ContinuousAt (fun q : P9 => vl γ q.1.2.1 q.1.2.2.1 q.1.2.2.2 (q.1.1 - q.1.2.2.2) q.2.1 q.2.2.1 q.2.2.2.2.2) b := by
    have w1 := wi c4 c2 px pu
    have w2 := wi (c1.sub c4) c3 (by change 0 < δ - x0; linarith) ps
    unfold vl
    exact (((w1.mul (continuousAt_const.sub w2)).mul c5).add (((continuousAt_const.sub w1).mul w2).mul c6)).add ((w1.mul w2).mul c9)
  have d1 := c1.rpow_const (p := γ) (Or.inr h0.le); have d2 := c2.rpow_const (p := γ) (Or.inr h0.le); have d3 := c3.rpow_const (p := γ) (Or.inr h0.le)
  have r1 : ContinuousAt (fun q : P9 => (q.1.2.2.2 / q.1.1) ^ (γ - 1)) b := (c4.div c1 pd.ne').rpow_const (Or.inl (by change x0 / δ ≠ 0; positivity))
  have r2 : ContinuousAt (fun q : P9 => ((q.1.1 - q.1.2.2.2) / q.1.1) ^ (γ - 1)) b := ((c1.sub c4).div c1 pd.ne').rpow_const (Or.inl (by
    change (δ - x0) / δ ≠ 0; have : 0 < δ - x0 := by linarith
    positivity))
  have k := @continuousAt_const P9 ℝ _ _ b
  have e1 : ContinuousAt (fun q : P9 => L * q.1.1 * (1 / q.1.2.1 ^ γ + 1 / q.1.2.2.1 ^ γ) + (q.2.1 * (γ * (q.1.2.2.2 / q.1.1) ^ (γ - 1)) / q.1.2.1 ^ γ -
      q.2.2.1 * (γ * ((q.1.1 - q.1.2.2.2) / q.1.1) ^ (γ - 1)) * q.1.2.2.1 ^ γ / (q.1.1 ^ γ + q.1.2.2.1 ^ γ) ^ 2 + |q.2.2.2.2.2 - q.2.1 - q.2.2.1| * q.1.1 ^ γ *
      (((q.1.2.2.2 / q.1.1) ^ (γ - 1) + ((q.1.1 - q.1.2.2.2) / q.1.1) ^ (γ - 1)) / (q.1.2.1 ^ γ * q.1.2.2.1 ^ γ)))) b :=
    ((k.mul c1).mul ((k.div d2 up.ne').add (k.div d3 sp.ne'))).add ((((c5.mul (k.mul r1)).div d2 up.ne').sub (((c6.mul (k.mul r2)).mul d3).div ((d1.add d3).pow 2) (by
      change (δ ^ γ + S ^ γ) ^ 2 ≠ 0; positivity))).add ((((c9.sub c5).sub c6).abs.mul d1).mul ((r1.add r2).div (d2.mul d3) (mul_pos up sp).ne')))
  have e2 : ContinuousAt (fun q : P9 => q.1.1 ^ γ * (|q.2.2.2.1 / q.1.2.1 ^ γ - P| + |q.2.2.2.2.1 / q.1.2.2.1 ^ γ - Q| + q.2.2.2.2.2 * q.1.1 ^ γ / (q.1.2.1 ^ γ * q.1.2.2.1 ^ γ) + (F - μ))) b :=
    d1.mul (((((c7.div d2 up.ne').sub k).abs.add ((c8.div d3 sp.ne').sub k).abs).add ((c9.mul d1).div (d2.mul d3) (mul_pos up sp).ne')).add k)
  have e4 : ContinuousAt (fun q : P9 => win (tullock γ) q.1.1 (bif w then q.1.2.1 else q.1.2.2.1)) b := by
    cases w
    · exact wi c1 c3 pd ps
    · exact wi c1 c2 pd pu
  have e5 : ContinuousAt (fun q : P9 => win (tullock γ) q.1.1 (bif w then q.1.2.2.1 else q.1.2.1) * win (tullock γ) ((bif w then q.1.2.2.1 else q.1.2.1) + q.1.1) (bif w then q.1.2.1 else q.1.2.2.1)) b := by
    cases w
    · exact (wi c1 c2 pd pu).mul (wi (c2.add c1) c3 (by change 0 < U + δ; linarith) ps)
    · exact (wi c1 c3 pd ps).mul (wi (c3.add c1) c2 (by change 0 < S + δ; linarith) pu)
  filter_upwards [k.eventually_lt c1 pd, k.eventually_lt c2 pu, k.eventually_lt c3 ps, k.eventually_lt c4 px, c4.eventually_lt c1 px', k.eventually_lt c5 pa, k.eventually_lt c6 pc,
    k.eventually_lt c7 pa', k.eventually_lt c8 pc', e1.eventually_lt k H1, e2.eventually_lt cv H2, c1.eventually_lt cv H3, e4.eventually_lt cv H4, e5.eventually_lt cv H5] with q
    a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 b3 b4 b5
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5⟩

end

end SR06
