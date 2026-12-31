/- SR01Tullock: the Tullock contest function `x ^ γ`, `0 < γ < 1`. -/
import SR01Rich
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Finset

namespace SR01

theorem rpow_lt_affine {γ x : ℝ} (h0 : 0 < γ) (h1 : γ < 1) (hx : 0 < x) (hx1 : x ≠ 1) :
    x ^ γ < (1 - γ) + γ * x := by
  have := rpow_one_add_lt_one_add_mul_self (s := x - 1) (by linarith) (sub_ne_zero.2 hx1) h0 h1
  have e : 1 + (x - 1) = x := by ring
  rw [e] at this; linarith

theorem win_tullock {γ x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    win (fun z => z ^ γ) x y = 1 / (1 + (y / x) ^ γ) := by
  have h1 := Real.rpow_pos_of_pos hx γ
  have h2 := Real.rpow_pos_of_pos hy γ
  unfold win
  rw [Real.div_rpow hy.le hx.le]
  field_simp

theorem tullock_poor {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) : PoorRewarding (fun x : ℝ => x ^ γ) where
  pos x hx := Real.rpow_pos_of_pos hx γ
  mono x y hx hxy := Real.rpow_lt_rpow hx.le hxy h0
  poor x y hx hxy := by
    have hy : 0 < y := hx.trans hxy
    rw [win_tullock hx hy]
    have hr : 1 < y / x := (one_lt_div hx).2 hxy
    have h2 := rpow_lt_affine h0 h1 (div_pos hy hx) hr.ne'
    have h3 : (y / x) ^ γ < y / x := by nlinarith
    have h4 := Real.rpow_pos_of_pos (div_pos hy hx) γ
    rw [mul_one_div, lt_div_iff₀ (by positivity)]
    have e : x * (y / x) = y := by field_simp
    nlinarith

end SR01
