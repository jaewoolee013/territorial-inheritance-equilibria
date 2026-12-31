/- SR05Y: an attack without a best size, second part: the resources for which the highest payoff is a limit that no plan reaches. -/
import SR05X
import SR05B

open Finset

set_option linter.unusedSectionVars false

namespace SR05

open Real SR03 SR04 Filter Topology
open SR01 hiding stk
open Set (Icc)

variable {γ : ℝ}

theorem twin (x y : ℝ) : win (tullock γ) x y = x ^ γ / (x ^ γ + y ^ γ) := rfl

set_option maxHeartbeats 2000000 in
/-- The upper bound beyond the jump, in numbers. -/
theorem beyond {d u s z0 w0 z w E α β A1 C0 V LD v1 v2 v3 G : ℝ} (hd : 0 < d) (hu : 0 < u) (hs : 0 < s) (hE : 0 < E) (hα : 0 < α) (hβ : 0 < β) (h0 : 0 < G) (h1 : G < 1)
    (z00 : 0 ≤ z0) (w1 : 0 ≤ w) (zd : z ≤ d) (wd : w0 ≤ d) (a1 : z0 ≤ z) (a2 : z ≤ z0 + G * α * E) (b1 : w ≤ w0 - G * β * E) (b2 : w0 - β * E ≤ w)
    (hA : 0 < A1) (hC : 0 < C0) (hL : 0 ≤ LD) (e1 : v1 ≤ A1 + LD) (e2 : v2 ≤ C0 + LD) (e3 : v3 ≤ V)
    (hB : LD * d * (1 / u + 1 / s) + E * (A1 * (G * α) / u - C0 * (G * β) * s / (d + s) ^ 2 + |V - A1 - C0| * d * ((α + β) / (u * s))) < 0) :
    z / (z + u) * (1 - w / (w + s)) * v1 + (1 - z / (z + u)) * (w / (w + s)) * v2 + z / (z + u) * (w / (w + s)) * v3 <
      z0 / (z0 + u) * (1 - w0 / (w0 + s)) * A1 + (1 - z0 / (z0 + u)) * (w0 / (w0 + s)) * C0 + z0 / (z0 + u) * (w0 / (w0 + s)) * V := by
  have zz : 0 ≤ z := z00.trans a1
  have ww : w ≤ w0 := by have : 0 < G * β * E := by positivity
                         linarith
  have w00 : 0 ≤ w0 := w1.trans ww
  set p := z / (z + u) with hp
  set q := w / (w + s) with hq
  set p0 := z0 / (z0 + u) with hp0
  set q0 := w0 / (w0 + s) with hq0
  have r1 : 0 ≤ p := by positivity
  have r2 : p ≤ 1 := by rw [hp, div_le_one (by positivity)]; linarith
  have r3 : 0 ≤ q := by positivity
  have r4 : q ≤ 1 := by rw [hq, div_le_one (by positivity)]; linarith
  have r5 : 0 ≤ p0 := by positivity
  have pd : p ≤ d / u := by rw [hp]; exact div_le_div₀ hd.le zd hu (by linarith)
  have pd0 : p0 ≤ d / u := by rw [hp0]; exact div_le_div₀ hd.le (a1.trans zd) hu (by linarith)
  have qd : q ≤ d / s := by rw [hq]; exact div_le_div₀ hd.le (ww.trans wd) hs (by linarith)
  have dp : p - p0 = u * (z - z0) / ((z + u) * (z0 + u)) := by rw [hp, hp0]; field_simp; ring
  have dq : q0 - q = s * (w0 - w) / ((w + s) * (w0 + s)) := by rw [hq, hq0]; field_simp; ring
  have p1 : 0 ≤ p - p0 := by rw [dp]; have : 0 ≤ z - z0 := by linarith
                             positivity
  have p2 : p - p0 ≤ G * α * E / u := by
    rw [dp, div_le_div_iff₀ (by positivity) hu]
    have : u * u ≤ (z + u) * (z0 + u) := by nlinarith [mul_nonneg zz z00, mul_nonneg zz hu.le, mul_nonneg z00 hu.le]
    have x1 := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ G * α * E)
    have x2 := mul_le_mul_of_nonneg_right (by linarith : z - z0 ≤ G * α * E) (mul_nonneg hu.le hu.le)
    linarith
  have q1 : G * β * E * s / (d + s) ^ 2 ≤ q0 - q := by
    rw [dq]
    refine div_le_div₀ (mul_nonneg hs.le (by linarith)) (by nlinarith) (by positivity) ?_
    have : (w + s) * (w0 + s) ≤ (d + s) * (d + s) := mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    linarith
  have q2 : q0 - q ≤ β * E / s := by
    rw [dq, div_le_div_iff₀ (by positivity) hs]
    have : s * s ≤ (w + s) * (w0 + s) := by nlinarith [mul_nonneg w1 w00, mul_nonneg w1 hs.le, mul_nonneg w00 hs.le]
    have x1 := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ β * E)
    have x2 := mul_le_mul_of_nonneg_right (by linarith : w0 - w ≤ β * E) (mul_nonneg hs.le hs.le)
    linarith
  have q3 : 0 ≤ q0 - q := le_trans (by positivity) q1
  -- the upper bounds of the three payoffs
  have t1 : p * (1 - q) * v1 ≤ p * (1 - q) * (A1 + LD) := mul_le_mul_of_nonneg_left e1 (mul_nonneg r1 (by linarith))
  have t2 : (1 - p) * q * v2 ≤ (1 - p) * q * (C0 + LD) := mul_le_mul_of_nonneg_left e2 (mul_nonneg (by linarith) r3)
  have t3 : p * q * v3 ≤ p * q * V := mul_le_mul_of_nonneg_left e3 (mul_nonneg r1 r3)
  have t4 : p * (1 - q) + (1 - p) * q ≤ d * (1 / u + 1 / s) := by
    have : d * (1 / u + 1 / s) = d / u + d / s := by ring
    rw [this]; nlinarith [mul_nonneg r1 r3]
  have t5 := mul_le_mul_of_nonneg_left t4 hL
  -- the products
  have c1 : |p * q - p0 * q0| ≤ E * d * ((α + β) / (u * s)) := by
    have x1 : (p - p0) * q ≤ G * α * E / u * (d / s) := mul_le_mul p2 qd r3 (by positivity)
    have x2 : p0 * (q0 - q) ≤ d / u * (β * E / s) := mul_le_mul pd0 q2 q3 (by positivity)
    have x3 : 0 ≤ (p - p0) * q := mul_nonneg p1 r3
    have x4 : 0 ≤ p0 * (q0 - q) := mul_nonneg r5 q3
    have x5 : G * α * E / u * (d / s) ≤ α * E / u * (d / s) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine div_le_div_of_nonneg_right ?_ hu.le
      have : 0 < α * E := by positivity
      nlinarith
    have x6 : α * E / u * (d / s) + d / u * (β * E / s) = E * d * ((α + β) / (u * s)) := by field_simp
    have x7 : p * q - p0 * q0 = (p - p0) * q - p0 * (q0 - q) := by ring
    rw [x7, abs_le]; constructor <;> linarith
  have c2 : (V - A1 - C0) * (p * q - p0 * q0) ≤ |V - A1 - C0| * (E * d * ((α + β) / (u * s))) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left c1 (abs_nonneg _)
  have c3 := mul_le_mul_of_nonneg_left p2 hA.le
  have c4 := mul_le_mul_of_nonneg_left q1 hC.le
  have f1 : A1 * (G * α * E / u) = E * (A1 * (G * α) / u) := by ring
  have f2 : C0 * (G * β * E * s / (d + s) ^ 2) = E * (C0 * (G * β) * s / (d + s) ^ 2) := by ring
  have f3 : |V - A1 - C0| * (E * d * ((α + β) / (u * s))) = E * (|V - A1 - C0| * d * ((α + β) / (u * s))) := by ring
  rw [f1] at c3; rw [f2] at c4; rw [f3] at c2
  have g1 : p * (1 - q) * (A1 + LD) + (1 - p) * q * (C0 + LD) + p * q * V - (p0 * (1 - q0) * A1 + (1 - p0) * q0 * C0 + p0 * q0 * V) =
    A1 * (p - p0) - C0 * (q0 - q) + (V - A1 - C0) * (p * q - p0 * q0) + LD * (p * (1 - q) + (1 - p) * q) := by ring
  linarith only [t1, t2, t3, t5, c2, c3, c4, g1, hB]

section
variable (h0 : 0 < γ) (h1 : γ < 1)
include h0 h1

/-- Sizes just beyond the jump come as close to the highest value as one likes. -/
theorem near_best {U S x0 δ A1 C0 V T : ℝ} (hU : 0 < U) (hS : 0 < S) (hx : 0 < x0) (hx' : x0 < δ) (hT : T < vl γ U S x0 (δ - x0) A1 C0 V) :
    ∃ ζ > 0, ∀ x, x0 < x → x < x0 + ζ → x < δ ∧ ∀ v1 v2 v3, A1 - ζ ≤ v1 → C0 - ζ ≤ v2 → V ≤ v3 → T < vl γ U S x (δ - x) v1 v2 v3 := by
  have u0 := rpow_pos_of_pos hU γ; have s0 := rpow_pos_of_pos hS γ
  have c1 : ContinuousAt (fun x : ℝ => win (tullock γ) x U) x0 := by
    simp only [twin]
    have a : ContinuousAt (fun x : ℝ => x ^ γ) x0 := Real.continuousAt_rpow_const _ _ (Or.inr h0.le)
    exact a.div (a.add continuousAt_const) (by have := rpow_nonneg hx.le γ; positivity)
  have c2 : ContinuousAt (fun x : ℝ => win (tullock γ) (δ - x) S) x0 := by
    simp only [twin]
    have a : ContinuousAt (fun x : ℝ => (δ - x) ^ γ) x0 := ContinuousAt.rpow_const (by fun_prop) (Or.inr h0.le)
    exact a.div (a.add continuousAt_const) (by have := rpow_nonneg (by linarith : 0 ≤ δ - x0) γ; positivity)
  have c : ContinuousAt (fun x => vl γ U S x (δ - x) A1 C0 V) x0 := by
    unfold vl
    exact ((((c1.mul (continuousAt_const.sub c2)).mul continuousAt_const)).add (((continuousAt_const.sub c1).mul c2).mul continuousAt_const)).add ((c1.mul c2).mul continuousAt_const)
  set g := vl γ U S x0 (δ - x0) A1 C0 V - T with hg
  have g0 : 0 < g := by linarith
  obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff.1 (ContinuousAt.eventually_lt continuousAt_const c (by linarith : T + g / 2 < vl γ U S x0 (δ - x0) A1 C0 V))
  refine ⟨min (min r (δ - x0)) (g / 4), by have : 0 < δ - x0 := by linarith
                                           positivity, fun x h2 h3 => ?_⟩
  have m1 := (min_le_left (min r (δ - x0)) (g / 4)).trans (min_le_left _ _); have m2 := (min_le_left (min r (δ - x0)) (g / 4)).trans (min_le_right _ _)
  have m3 := min_le_right (min r (δ - x0)) (g / 4)
  refine ⟨by linarith, fun v1 v2 v3 e1 e2 e3 => ?_⟩
  have h := H (y := x) (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
  unfold vl at h ⊢
  have p0 := win_nonneg (γ := γ) (by linarith : 0 ≤ x) hU.le
  have p1 := win_le_one (γ := γ) (by linarith : 0 ≤ x) hU
  have q0 := win_nonneg (γ := γ) (by linarith : 0 ≤ δ - x) hS.le
  have q1 := win_le_one (γ := γ) (by linarith : 0 ≤ δ - x) hS
  set p := win (tullock γ) x U
  set q := win (tullock γ) (δ - x) S
  have r1 : 0 ≤ 1 - p := by linarith
  have r2 : 0 ≤ 1 - q := by linarith
  have a1 := mul_le_mul_of_nonneg_left (by linarith : A1 - g / 4 ≤ v1) (mul_nonneg p0 r2)
  have a2 := mul_le_mul_of_nonneg_left (by linarith : C0 - g / 4 ≤ v2) (mul_nonneg r1 q0)
  have a3 := mul_le_mul_of_nonneg_left e3 (mul_nonneg p0 q0)
  have b1 : p * (1 - q) + (1 - p) * q ≤ 1 := by nlinarith [mul_nonneg p0 q0, mul_nonneg r1 r2]
  have b2 := mul_le_mul_of_nonneg_right b1 (by linarith : 0 ≤ g / 4)
  linarith only [h, a1, a2, a3, b2, g0]

end

end SR05
