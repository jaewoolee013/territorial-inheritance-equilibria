/- SR05P: four rulers, one in the middle: a plan that loses little divides the army into two nearly equal halves. -/
import SR05N
import SR05F

open Finset

set_option linter.unusedSectionVars false

namespace SR05

open Real SR03 SR04
open SR01 hiding stk
open Set (Icc)

variable {γ B C X Y Z ε : ℝ}

section
variable (h0 : 0 < γ) (h1 : γ < 1)
include h0 h1

/-- A lower bound for the loss between two dust rulers. -/
theorem cut_low {β d : ℝ} (hβ : 0 < β) (hd : 0 < d) : ∃ r > 0, ∀ Y Z : ℝ, 0 < Y → Y < r → 0 < Z → Z < r → β * (Y ^ γ + Z ^ γ) ≤ Y ^ γ → β * (Y ^ γ + Z ^ γ) ≤ Z ^ γ →
    kk γ * (1 - d) * (Y ^ γ + Z ^ γ) ≤ cut γ Y Z (us γ Y Z) := by
  obtain ⟨r1, hr1, H1⟩ := dust_near h0 h1 hβ (ρ := 1 / 4) (by norm_num)
  obtain ⟨r2, hr2, H2⟩ := dust_small h0 h1 (d := d / 4) (by positivity)
  have k0 := kk_pos (γ := γ)
  refine ⟨min r1 (min r2 (1 / 16)), by positivity, fun Y Z hY hYr hZ hZr b1 b2 => ?_⟩
  have m1 := min_le_left r1 (min r2 (1 / 16)); have m2 := (min_le_right r1 (min r2 (1 / 16))).trans (min_le_left _ _); have m3 := (min_le_right r1 (min r2 (1 / 16))).trans (min_le_right _ _)
  obtain ⟨a1, a2⟩ := abs_lt.1 (H1 Y Z hY (by linarith) hZ (by linarith) b1 b2)
  set u := us γ Y Z
  have gen : ∀ {Y u : ℝ}, 0 < Y → Y < 1 / 16 → Y ^ γ < d / 4 → 1 / 4 < u → 1 - d ≤ Ph γ (Y / u) := by
    intro Y u hY hY' hd' hu
    have e : Y / u ≤ 4 * Y := by rw [div_le_iff₀ (by linarith)]; nlinarith
    have q0 : 0 ≤ Y / u := by positivity
    have p : (Y / u) ^ γ ≤ 4 * Y ^ γ := by
      refine (rpow_le_rpow q0 e h0.le).trans ?_
      rw [mul_rpow (by norm_num) hY.le]
      have : (4:ℝ) ^ γ ≤ 4 ^ (1:ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) h1.le
      rw [rpow_one] at this
      exact mul_le_mul_of_nonneg_right this (rpow_nonneg hY.le _)
    have p1 : (1 - Y / u) ^ γ ≤ 1 := rpow_le_one (by linarith) (by linarith) h0.le
    have g := gg_pos h0 h1 (u := Y / u) ⟨q0, by linarith⟩
    have : gg γ (Y / u) ≤ 1 + d := by unfold gg; linarith
    unfold Ph
    rw [le_div_iff₀ g]
    rcases le_total 1 d with h | h
    · nlinarith
    · nlinarith
  have g1 := gen hY (by linarith) (H2 Y hY (by linarith)).1 (by linarith : 1 / 4 < u)
  have g2 := gen hZ (by linarith) (H2 Z hZ (by linarith)).1 (by linarith : 1 / 4 < 1 - u)
  have p1 := Ph_ge h0 h1 (u := u) ⟨by linarith, by linarith⟩
  have y0 := rpow_pos_of_pos hY γ; have z0 := rpow_pos_of_pos hZ γ
  have q1 := Ph_pos h0 h1 (u := Y / u) ⟨by have : 0 < u := by linarith
                                           positivity, by rw [div_le_one (by linarith)]; linarith⟩
  have q2 := Ph_pos h0 h1 (u := Z / (1 - u)) ⟨div_nonneg hZ.le (by linarith), by rw [div_le_one (by linarith)]; linarith⟩
  have t1 : kk γ * (1 - d) ≤ Ph γ (Y / u) * Ph γ u := by nlinarith
  have t2 : kk γ * (1 - d) ≤ Ph γ (Z / (1 - u)) * Ph γ u := by nlinarith
  unfold cut lo; rw [Ph_symm]
  have := mul_le_mul_of_nonneg_left t1 y0.le; have := mul_le_mul_of_nonneg_left t2 z0.le
  linarith

/-- A dust army against the rest. -/
theorem win_dust {d : ℝ} (d1 : d ≤ 1) (hY : 0 < Y) (hX : 0 < X) (hX' : X ≤ 1) (hd : Y ^ γ < d) : Y ^ γ * (1 - d) ≤ win (tullock γ) Y X := by
  have y0 := rpow_pos_of_pos hY γ; have x0 := rpow_pos_of_pos hX γ
  have x1 : X ^ γ ≤ 1 := rpow_le_one hX.le hX' h0.le
  unfold win; simp only [tullock_app]
  rw [le_div_iff₀ (by positivity)]
  have : (1 - d) * (Y ^ γ + X ^ γ) ≤ 1 := by nlinarith
  nlinarith

end

end SR05
