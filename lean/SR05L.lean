/- SR05L: three rulers in a row with a dust ruler between two halves, and with two dust rulers of comparable size at the ends. -/
import SR05K

open Finset

set_option linter.unusedSectionVars false

namespace SR05

open Real SR01 SR03 SR04
open Set (Icc)
open Filter Topology

variable {γ B C X Y Z : ℝ}

section
variable (h0 : 0 < γ) (h1 : γ < 1)
include h0 h1

/-! ### Dust in the middle of two equal halves -/

theorem ph_one_sub (hC : C ∈ Icc (0:ℝ) 1) : ph γ (1 - C) = 1 - ph γ C := by
  have := gg_pos h0 h1 hC
  unfold ph; rw [Ph_symm]; unfold Ph gg at *; field_simp; ring

theorem us_half (hB : 0 < B) (h : B + B < 1) : us γ B B = 1 / 2 := by have := us_symm h0 h1 hB hB h; linarith

theorem cut_half (hC : 0 < C) (hC' : C < 1) : cut γ ((1 - C) / 2) ((1 - C) / 2) (1 / 2) = 1 - ph γ C ∧ lo γ ((1 - C) / 2) (1 / 2) = (1 - ph γ C) / 2 := by
  have k0 := kk_pos (γ := γ)
  have e : lo γ ((1 - C) / 2) (1 / 2) = (1 - ph γ C) / 2 := by
    rw [← ph_one_sub h0 h1 ⟨hC.le, hC'.le⟩]
    unfold lo ph
    rw [show (1 - C) / 2 / (1 / 2) = 1 - C by ring, Ph_half, show (1 - C) / 2 = (1 - C) * (1 / 2) by ring, mul_rpow (by linarith) (by norm_num), half_pow]
    field_simp
  refine ⟨?_, e⟩
  unfold cut; rw [show (1:ℝ) - 1 / 2 = 1 / 2 by norm_num, e]; ring

theorem num1 {τ G b : ℝ} (t0 : 0 < τ) (t1 : τ < 1 / 32) (g1 : G ≤ 1) (b0 : 1 / 3 ≤ b) : (τ + b) * (τ + G) ≤ 2 * b := by
  have : (τ + b) * (τ + G) ≤ (τ + b) * (33 / 32) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

theorem num2 {k d C τ G : ℝ} (k0 : 0 < k) (k1 : k < 1) (d0 : 0 < d) (d2 : 32 * d ≤ 1 - k) (c0 : 0 < C) (cd : C ≤ d) (t0 : 0 < τ) (td : τ < d)
    (g0 : 31 / 32 ≤ G) (g1 : G ≤ 1) : (1 / 2 + C) * (τ + G) * (2 * k) < G := by
  have d1 : d ≤ 1 / 32 := by linarith
  have e : (1 / 2 + C) * (τ + G) ≤ G / 2 + τ / 2 + C * (33 / 32) := by nlinarith
  have : (1 / 2 + C) * (τ + G) * (2 * k) ≤ (G / 2 + 2 * d) * (2 * k) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have : 4 * d * k ≤ 4 * d := by nlinarith
  have : (1 - k) * (31 / 32) ≤ (1 - k) * G := mul_le_mul_of_nonneg_left g0 (by linarith)
  nlinarith

/-- The size of the dust: `C` is small against `C^γ`. -/
theorem dust_small {d : ℝ} (d0 : 0 < d) : ∃ r > 0, ∀ C : ℝ, 0 < C → C < r → C ^ γ < d ∧ C ≤ d * C ^ γ := by
  refine ⟨min (d ^ (1 / γ)) (d ^ (1 / (1 - γ))), by positivity, fun C hC hCr => ?_⟩
  have m1 := min_le_left (d ^ (1 / γ)) (d ^ (1 / (1 - γ))); have m2 := min_le_right (d ^ (1 / γ)) (d ^ (1 / (1 - γ)))
  have h2 : 0 < 1 - γ := by linarith
  have τd : C ^ γ < d := by
    have : C ^ γ < (d ^ (1 / γ)) ^ γ := rpow_lt_rpow hC.le (by linarith) h0
    rwa [← rpow_mul d0.le, one_div_mul_cancel h0.ne', rpow_one] at this
  have Cd : C ^ (1 - γ) < d := by
    have : C ^ (1 - γ) < (d ^ (1 / (1 - γ))) ^ (1 - γ) := rpow_lt_rpow hC.le (by linarith) h2
    rwa [← rpow_mul d0.le, one_div_mul_cancel h2.ne', rpow_one] at this
  have τ0 := rpow_pos_of_pos hC γ
  have CC : C = C ^ γ * C ^ (1 - γ) := by rw [← rpow_add hC]; simp
  exact ⟨τd, by have := mul_le_mul_of_nonneg_left Cd.le τ0.le; rw [← CC] at this; linarith⟩

/-- Powers of numbers near one. -/
theorem near_one (hC : 0 < C) (hC' : C < 1) : 1 - C ≤ (1 - C) ^ γ ∧ (1 - C) ^ γ ≤ 1 := by
  refine ⟨?_, rpow_le_one (by linarith) (by linarith) h0.le⟩
  have := rpow_le_rpow_of_exponent_ge (by linarith : 0 < 1 - C) (by linarith) h1.le
  rwa [rpow_one] at this

/-- The dust ruler attacks, the halves wait. -/
theorem mid_Cl : ∃ r > 0, ∀ C : ℝ, 0 < C → C < r →
    Cl (tullock γ) C ((1 - C) / 2) ((1 - C) / 2) (ph γ C) ((1 - ph γ C) / 2) ((1 - ph γ C) / 2) := by
  have k0 := kk_pos (γ := γ); have k1 := kk_lt h1; have k2 := kk_half h0
  set d := min ((2 * kk γ - 1) / 32) ((1 - kk γ) / 32) with hd
  have d0 : 0 < d := lt_min (by linarith) (by linarith)
  have d1 : d ≤ (2 * kk γ - 1) / 32 := min_le_left _ _
  have d2 : d ≤ (1 - kk γ) / 32 := min_le_right _ _
  obtain ⟨r, hr, H⟩ := dust_small h0 h1 d0
  refine ⟨r, hr, fun C hC hCr => ?_⟩
  obtain ⟨τd, Cτ⟩ := H C hC hCr
  have τ0 := rpow_pos_of_pos hC γ
  have Cd : C ≤ d := Cτ.trans (mul_le_of_le_one_right d0.le (by linarith))
  obtain ⟨p2, p1⟩ := near_one h0 h1 hC (by linarith)
  set τ := C ^ γ with hτ
  set B := (1 - C) / 2 with hB
  have B0 : 0 < B := by rw [hB]; linarith
  have T : C + B + B = 1 := by rw [hB]; ring
  set G := (1 - C) ^ γ with hG
  have G0 : 0 < G := by linarith
  have bg : 0 < B ^ γ := rpow_pos_of_pos B0 γ
  have BG : B ^ γ * (2 * kk γ) = G := by
    rw [hB, show (1 - C) / 2 = (1 - C) * (1 / 2) by ring, mul_rpow (by linarith) (by norm_num), half_pow, ← hG]; field_simp
  have phv : ph γ C = τ / (τ + G) := by unfold ph Ph gg; ring
  have ph0 : 0 < ph γ C := by rw [phv]; positivity
  set b := B ^ γ with hb
  have b3 : 1 / 3 ≤ b := by nlinarith
  -- `win C B` is larger than `ph C`
  set q := τ / (τ + b) with hq
  have e1 : win (tullock γ) C B = q := by unfold win; simp only [tullock_app]; rfl
  have e2 : win (tullock γ) B C = 1 - q := by rw [win_flip γ B0 hC, e1]
  have gap : ph γ C + 16 * d * τ ≤ q := by
    have e : q - ph γ C = τ * (G - b) / ((τ + b) * (τ + G)) := by rw [phv, hq]; field_simp; ring
    have g1 : 32 * d * b ≤ G - b := by rw [← BG]; nlinarith
    have g3 := num1 h0 h1 τ0 (by linarith) p1 b3
    have : 16 * d * τ ≤ q - ph γ C := by
      rw [e, le_div_iff₀ (by positivity)]
      calc 16 * d * τ * ((τ + b) * (τ + G)) ≤ 16 * d * τ * (2 * b) := mul_le_mul_of_nonneg_left g3 (by positivity)
        _ = τ * (32 * d * b) := by ring
        _ ≤ τ * (G - b) := mul_le_mul_of_nonneg_left g1 τ0.le
    linarith
  have q1 : q < 1 := by rw [hq, div_lt_one (by positivity)]; linarith
  have q0 : 0 < q := by rw [hq]; positivity
  -- the duel of a half with the other half and the dust
  set s := win (tullock γ) (B + C) B with hs
  have s1 : s ≤ 1 / 2 + C := by
    have b1 : (B + C) ^ γ ≤ b * (1 + 4 * C) := by
      have : (B + C) ^ γ = b * (1 + C / B) ^ γ := by rw [hb, ← mul_rpow B0.le (by positivity)]; congr 1; field_simp
      rw [this]
      refine mul_le_mul_of_nonneg_left ?_ bg.le
      have a := rpow_one_add_le_one_add_mul_self (s := C / B) (p := γ) (by have := div_pos hC B0; linarith) h0.le h1.le
      have b : C / B ≤ 4 * C := by rw [div_le_iff₀ B0, hB]; nlinarith
      have c := mul_le_of_le_one_left (div_pos hC B0).le h1.le
      linarith
    have e : s = (B + C) ^ γ / ((B + C) ^ γ + b) := by rw [hs]; unfold win; simp only [tullock_app]; rfl
    have pp : 0 < (B + C) ^ γ := rpow_pos_of_pos (by linarith) γ
    rw [e, div_le_iff₀ (by positivity)]
    have : (1 / 2 - C) * (B + C) ^ γ ≤ (1 / 2 - C) * (b * (1 + 4 * C)) := mul_le_mul_of_nonneg_left b1 (by linarith)
    have : (1 / 2 - C) * (b * (1 + 4 * C)) ≤ (1 / 2 + C) * b := by
      have : (1 / 2 + C) * b - (1 / 2 - C) * (b * (1 + 4 * C)) = b * (4 * C ^ 2) := by ring
      nlinarith [mul_nonneg bg.le (by positivity : 0 ≤ 4 * C ^ 2)]
    linarith
  have s0 : 0 ≤ s := win_nonneg (by linarith) B0.le
  have outer : ae (tullock γ) C B B < (1 - ph γ C) / 2 := by
    unfold ae; rw [e2, ← hs]
    have a1 : (1 - q) * s ≤ (1 - q) * (1 / 2 + C) := mul_le_mul_of_nonneg_left s1 (by linarith)
    have a2 : (1 - q) * C ≤ C := mul_le_of_le_one_left hC.le (by linarith)
    have a3 := mul_pos d0 τ0
    linarith
  have inner : am (tullock γ) C B B < ph γ C := by
    unfold am; rw [e2, sub_sub_cancel, add_comm C B, ← hs]
    have a1 : q ≤ τ / b := div_le_div_of_nonneg_left τ0.le bg (by linarith)
    have a2 : q * s ≤ τ / b * (1 / 2 + C) := mul_le_mul a1 s1 s0 (by positivity)
    have a3 : τ / b * (1 / 2 + C) < τ / (τ + G) := by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ bg (by positivity), mul_assoc]
      refine mul_lt_mul_of_pos_left ?_ τ0
      have := num2 h0 h1 k0 k1 d0 (by linarith) hC Cd τ0 τd (by linarith) p1
      rw [← BG] at this ⊢
      exact lt_of_mul_lt_mul_right this (by linarith)
    rw [phv]; linarith
  obtain ⟨ex, b⟩ := us_row h0 h1 hC B0 B0 T
  rw [us_half h0 h1 B0 (by linarith), show (1:ℝ) - 1 / 2 = 1 / 2 by norm_num, (cut_half h0 h1 hC (by linarith)).1, (cut_half h0 h1 hC (by linarith)).2,
    sub_sub_cancel] at b
  have m0 : C < ph γ C := by
    rw [phv, lt_div_iff₀ (by positivity)]; nlinarith
  exact ⟨⟨T, ex, b, inner, inner⟩, m0, outer, outer⟩

end

end SR05
