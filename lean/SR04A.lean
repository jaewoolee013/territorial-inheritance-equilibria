/- SR04A: three neighbouring rulers, inequalities behind the uniqueness of the best division.
Notation: `U = u ^ γ`, `V = v ^ γ`, `S = (1 + v) / (1 + V)`. -/
import SR03Z
import SR03T
import SR02Exist4
import SR01Line
import SR01Cont
import SR01Tullock
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import SR01Asym
import SR01Claims
import SR02Fav
import SR02Four
import Mathlib.Topology.Order.OrderClosed
import SR02Lift

open Real

namespace SR04

variable {γ : ℝ}

/-- `(1 - γ)(r ^ (1 + γ) - 1) > (1 + γ)(r - r ^ γ)` for `r > 1`. -/
theorem key_pow (h0 : 0 < γ) (h1 : γ < 1) {r : ℝ} (hr : 1 < r) :
    (1 + γ) * (r - r ^ γ) < (1 - γ) * (r ^ γ * r - 1) := by
  set φ : ℝ → ℝ := fun x => (1 - γ) * (x ^ γ * x - 1) - (1 + γ) * (x - x ^ γ) with hφ
  have hd : ∀ x : ℝ, 0 < x → HasDerivAt φ ((1 + γ) * ((1 - γ) * x ^ γ + γ * x ^ (γ - 1) - 1)) x := by
    intro x hx
    have p := hasDerivAt_rpow_const (x := x) (p := γ) (Or.inl hx.ne')
    have e : x ^ γ = x ^ (γ - 1) * x := by rw [← rpow_add_one hx.ne']; ring_nf
    have := (((p.mul (hasDerivAt_id x)).sub_const 1).const_mul (1 - γ)).sub (((hasDerivAt_id x).sub p).const_mul (1 + γ))
    refine this.congr_deriv ?_
    simp only [id]
    linear_combination (1 - γ) * γ * (- e)
  have mono : StrictMonoOn φ (Set.Ici 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 1) (fun x hx => (hd x (by have : (1:ℝ) ≤ x := hx; linarith)).continuousAt.continuousWithinAt) ?_
    intro x hx
    rw [interior_Ici] at hx
    have hx' : (1:ℝ) < x := hx
    have x0 : 0 < x := by linarith
    rw [(hd x x0).deriv]
    have b := rpow_one_add_lt_one_add_mul_self (s := x - 1) (p := 1 - γ) (by linarith) (by linarith) (by linarith) (by linarith)
    rw [show 1 + (x - 1) = x by ring] at b
    have e : x ^ γ = x ^ (γ - 1) * x := by rw [← rpow_add_one x0.ne']; ring_nf
    have e2 : x ^ (γ - 1) * x ^ (1 - γ) = 1 := by rw [← rpow_add x0]; simp
    have p1 : 0 < x ^ (γ - 1) := rpow_pos_of_pos x0 _
    have : 0 < x ^ (γ - 1) * (1 + (1 - γ) * (x - 1) - x ^ (1 - γ)) := mul_pos p1 (by linarith)
    have e3 : (1 - γ) * x ^ γ + γ * x ^ (γ - 1) - 1 = x ^ (γ - 1) * (1 + (1 - γ) * (x - 1) - x ^ (1 - γ)) := by
      rw [e]; linear_combination e2
    rw [e3]; exact mul_pos (by linarith) this
  have := mono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hr.le) hr
  simp only [hφ, one_rpow] at this
  linarith

theorem pow_lt_self (h1 : γ < 1) {r : ℝ} (hr : 1 < r) : r ^ γ < r := by
  simpa using rpow_lt_rpow_of_exponent_lt hr h1

theorem self_lt_pow (h1 : γ < 1) {r : ℝ} (h : 0 < r) (hr : r < 1) : r < r ^ γ := by
  simpa using rpow_lt_rpow_of_exponent_gt h hr h1

/-- `(1 - γ)(1 + u)(1 + U) > 2 γ (U - u)`. -/
theorem key_two (h0 : 0 < γ) (h1 : γ < 1) {u : ℝ} (hu : 0 < u) :
    2 * γ * (u ^ γ - u) < (1 - γ) * ((1 + u) * (1 + u ^ γ)) := by
  have hU := rpow_pos_of_pos hu γ
  rcases le_or_gt 1 u with h | h
  · have : u ^ γ ≤ u := by simpa using rpow_le_rpow_of_exponent_le h h1.le
    nlinarith [mul_pos hu hU, mul_pos (sub_pos.2 h1) (mul_pos (by linarith : 0 < 1 + u) (by linarith : 0 < 1 + u ^ γ))]
  · set t := - log u with ht
    have t0 : 0 < t := by have := log_neg hu h; linarith
    have eU : u ^ γ = exp (- (γ * t)) := by rw [rpow_def_of_pos hu, ht]; congr 1; ring
    have eu : u = u ^ γ * exp (- ((1 - γ) * t)) := by
      rw [eU, ← exp_add]; conv_lhs => rw [← exp_log hu]
      congr 1; rw [ht]; ring
    have b1 : 1 - (1 - γ) * t ≤ exp (- ((1 - γ) * t)) := by have := add_one_le_exp (-((1 - γ) * t)); linarith
    have b2 : 2 * (γ * t) * u ^ γ < 1 := by
      rw [eU]
      have q := quadratic_le_exp_of_nonneg (x := γ * t) (by positivity)
      have : 2 * (γ * t) < exp (γ * t) := by nlinarith [sq_nonneg (γ * t - 1)]
      rw [exp_neg]
      have e0 := exp_pos (γ * t)
      rw [mul_inv_lt_iff₀ e0]; linarith
    have b3 : u ^ γ - u ≤ u ^ γ * ((1 - γ) * t) := by
      conv_lhs => rw [eu]
      have : u ^ γ * exp (-((1 - γ) * t)) ≥ u ^ γ * (1 - (1 - γ) * t) := mul_le_mul_of_nonneg_left b1 hU.le
      have e1 : (u ^ γ * exp (-((1 - γ) * t))) ^ γ = u ^ γ := by rw [← eu]
      rw [e1]; linarith
    have b4 : (1 - γ) * (2 * (γ * t) * u ^ γ) < (1 - γ) * 1 := mul_lt_mul_of_pos_left b2 (by linarith)
    have b5 : 2 * γ * (u ^ γ - u) ≤ 2 * γ * (u ^ γ * ((1 - γ) * t)) := mul_le_mul_of_nonneg_left b3 (by linarith)
    have b6 : (1 - γ) * 1 < (1 - γ) * ((1 + u) * (1 + u ^ γ)) := mul_lt_mul_of_pos_left (by nlinarith [mul_pos hu hU]) (by linarith)
    nlinarith

/-- The share function. -/
noncomputable def S (γ v : ℝ) : ℝ := (1 + v) / (1 + v ^ γ)

/-- The scaled second derivative. -/
def FF (γ s r v u : ℝ) : ℝ := 2 * γ * (s ^ 2 - s * r + r ^ 2) + (1 - γ) * (s * (1 + v) + r * (1 + u)) - 2 * s

section
variable {u v : ℝ}

theorem one_add_pow_pos (hv : 0 < v) : 0 < 1 + v ^ γ := by have := rpow_pos_of_pos hv γ; linarith

theorem S_pos (hv : 0 < v) : 0 < S γ v := div_pos (by linarith) (one_add_pow_pos hv)

theorem S_mul (hv : 0 < v) : S γ v * (1 + v ^ γ) = 1 + v := div_mul_cancel₀ _ (one_add_pow_pos hv).ne'

theorem S_one : S γ 1 = 1 := by simp [S]

theorem S_lt_one (h1 : γ < 1) (h : 0 < v) (hv : v < 1) : S γ v < 1 := by
  rw [S, div_lt_one (one_add_pow_pos h)]; linarith [self_lt_pow h1 h hv]

theorem one_lt_S (h1 : γ < 1) (hv : 1 < v) : 1 < S γ v := by
  rw [S, one_lt_div (one_add_pow_pos (by linarith))]; linarith [pow_lt_self h1 hv]

theorem half_le_S (h0 : 0 < γ) (h1 : γ < 1) (hv : 0 < v) : 1 / 2 ≤ S γ v := by
  rw [S, le_div_iff₀ (one_add_pow_pos hv)]
  rcases le_or_gt v 1 with h | h
  · have : v ^ γ ≤ 1 := rpow_le_one hv.le h h0.le
    linarith
  · linarith [pow_lt_self h1 h]

/-- `S` increases on `[1, ∞)`. -/
theorem S_mono (h0 : 0 < γ) (h1 : γ < 1) (hu : 1 ≤ u) (huv : u < v) : S γ u < S γ v := by
  have u0 : 0 < u := by linarith
  have v0 : 0 < v := by linarith
  have hr : 1 < v / u := (one_lt_div u0).2 huv
  have eV : v ^ γ = (v / u) ^ γ * u ^ γ := by rw [← mul_rpow (by positivity) u0.le, div_mul_cancel₀ _ u0.ne']
  have ev : v = v / u * u := (div_mul_cancel₀ _ u0.ne').symm
  have a1 := pow_lt_self h1 hr
  have a2 : 1 < (v / u) ^ γ := one_lt_rpow hr h0
  have a3 : u ^ γ ≤ u := by simpa using rpow_le_rpow_of_exponent_le hu h1.le
  have a4 := rpow_pos_of_pos u0 γ
  rw [S, S, div_lt_div_iff₀ (one_add_pow_pos u0) (one_add_pow_pos v0), eV]
  generalize (v / u) ^ γ = R at *
  generalize v / u = r at *
  rw [ev]
  generalize u ^ γ = U at *
  have b1 : U * (R - 1) ≤ u * (R - 1) := mul_le_mul_of_nonneg_right a3 (by linarith)
  have b2 : u * (R - 1) < u * (r - 1) := mul_lt_mul_of_pos_left (by linarith) u0
  have b3 : 0 < u * U * (r - R) := mul_pos (mul_pos u0 a4) (by linarith)
  nlinarith

/-- `S (1 / v) = v ^ (γ - 1) S v`. -/
theorem S_inv (hv : 0 < v) : S γ (1 / v) = v ^ γ / v * S γ v := by
  have hV := rpow_pos_of_pos hv γ
  rw [S, S, div_rpow zero_le_one hv.le, one_rpow]
  field_simp
  ring

/-- **The scaled second derivative is positive wherever the first one points outwards.** -/
theorem FF_pos (h0 : 0 < γ) (h1 : γ < 1) (hu : 0 < u) (huv : u < v) (hS : S γ u ≤ S γ v) :
    0 < FF γ (S γ v) (S γ u) v u := by
  have v0 : 0 < v := hu.trans huv
  have hr : 1 < v / u := (one_lt_div hu).2 huv
  have eV : v ^ γ = (v / u) ^ γ * u ^ γ := by rw [← mul_rpow (by positivity) hu.le, div_mul_cancel₀ _ hu.ne']
  have ev : v = v / u * u := (div_mul_cancel₀ _ hu.ne').symm
  have a1 := pow_lt_self h1 hr
  have a2 : 1 < (v / u) ^ γ := one_lt_rpow hr h0
  have a3 := key_pow h0 h1 hr
  have a4 := rpow_pos_of_pos hu γ
  have e1 := S_mul (γ := γ) v0
  have e2 := S_mul (γ := γ) hu
  have s0 := S_pos (γ := γ) v0
  have r0 := S_pos (γ := γ) hu
  rw [eV] at e1
  generalize (v / u) ^ γ = R at *
  generalize S γ v = σ at *
  generalize S γ u = ρ at *
  generalize u ^ γ = U at *
  generalize v / u = r at *
  subst ev
  set l := ρ / σ with hl
  have el : ρ = l * σ := (div_mul_cancel₀ _ s0.ne').symm
  have l0 : 0 < l := div_pos r0 s0
  have l1 : l ≤ 1 := (div_le_one s0).2 hS
  clear_value l
  subst el
  have M0 : 0 < l * σ := r0
  -- the relation between the two points
  have rel : σ * U * (r * l - R) = r - 1 + σ * (1 - r * l) := by linear_combination r * e2 - e1
  have goal : 0 < σ * ((1 + γ) * (1 + l ^ 2) - 2 * γ * l + (1 - γ) * (R + l ^ 2) * U) - 2 := by
    have sq : 0 ≤ γ * (1 - l) ^ 2 := by positivity
    have sU : 0 < σ * U := mul_pos s0 a4
    have big : 0 < (1 - γ) * (R + l ^ 2) * (σ * U) := by
      have : 0 < R + l ^ 2 := by positivity
      have : 0 < 1 - γ := by linarith
      positivity
    rcases le_or_gt (r * l) R with h | h
    · have t1 : r - 1 ≤ σ * (r * l - 1) := by nlinarith [mul_nonneg sU.le (sub_nonneg.2 h)]
      have t2 : 0 < r * l - 1 := by
        by_contra hc
        have := mul_nonneg s0.le (sub_nonneg.2 (not_lt.1 hc)); linarith
      have t3 : 2 * (r * l - 1) ≤ (1 + l ^ 2) * (r - 1) := by nlinarith [mul_nonneg (by linarith : 0 ≤ r) (sq_nonneg (1 - l)), sq_nonneg l]
      have t4 : 2 * (r * l - 1) ≤ σ * (1 + l ^ 2) * (r * l - 1) := by
        have := mul_le_mul_of_nonneg_left t1 (by positivity : 0 ≤ 1 + l ^ 2); nlinarith
      have t5 : 2 ≤ σ * (1 + l ^ 2) := le_of_mul_le_mul_right t4 t2
      nlinarith [mul_nonneg s0.le sq]
    · have d0 : 0 < r * l - R := by linarith
      have E0 : 0 < (1 - γ) * (R + l ^ 2) * (r - 1) - 2 * (r * l - R) := by
        have : 0 ≤ (1 - l) * (2 * r - (1 - γ) * (1 + l) * (r - 1)) := by
          refine mul_nonneg (by linarith) ?_
          have : (1 - γ) * (1 + l) * (r - 1) ≤ 1 * 2 * (r - 1) := by
            refine mul_le_mul_of_nonneg_right ?_ (by linarith)
            exact mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
          linarith
        nlinarith
      have t1 : σ * (r * l - 1) < r - 1 := by nlinarith [mul_pos sU d0]
      have t3 : 2 * (r * l - 1) ≤ (1 + l ^ 2) * (r - 1) := by nlinarith [mul_nonneg (by linarith : 0 ≤ r) (sq_nonneg (1 - l)), sq_nonneg l]
      have r1 : 0 < r - 1 := by linarith
      have key : 0 < (r - 1) * ((r * l - R) * (σ * ((1 + γ) * (1 + l ^ 2) - 2 * γ * l + (1 - γ) * (R + l ^ 2) * U) - 2)) := by
        have t6 := mul_pos (sub_pos.2 t1) E0
        have t7 : 0 ≤ σ * (r * l - R) * ((1 + l ^ 2) * (r - 1) - 2 * (r * l - 1)) := mul_nonneg (by positivity) (by linarith)
        have t8 : 0 ≤ σ * (r * l - R) * (γ * (1 - l) ^ 2 * (r - 1)) := by positivity
        have : (r - 1) * ((r * l - R) * (σ * ((1 + γ) * (1 + l ^ 2) - 2 * γ * l + (1 - γ) * (R + l ^ 2) * U) - 2))
            = (r - 1 - σ * (r * l - 1)) * ((1 - γ) * (R + l ^ 2) * (r - 1) - 2 * (r * l - R))
              + σ * (r * l - R) * ((1 + l ^ 2) * (r - 1) - 2 * (r * l - 1)) + σ * (r * l - R) * (γ * (1 - l) ^ 2 * (r - 1)) := by
          linear_combination (r - 1) * (1 - γ) * (R + l ^ 2) * rel
        rw [this]; linarith
      exact (mul_pos_iff_of_pos_left d0).1 ((mul_pos_iff_of_pos_left r1).1 key)
  have : FF γ σ (l * σ) (r * u) u = σ * (σ * ((1 + γ) * (1 + l ^ 2) - 2 * γ * l + (1 - γ) * (R + l ^ 2) * U) - 2) := by
    unfold FF; rw [← e1, ← e2]; ring
  rw [this]; exact mul_pos s0 goal

theorem FF_swap (s r v u : ℝ) : FF γ s r v u = FF γ r s u v + 2 * (r - s) := by unfold FF; ring

theorem FF_pos' (h0 : 0 < γ) (h1 : γ < 1) (hv : 0 < v) (huv : v < u) (hS : S γ v ≤ S γ u) :
    0 < FF γ (S γ v) (S γ u) v u := by
  rw [FF_swap]; have := FF_pos h0 h1 hv huv hS; linarith

end

end SR04
