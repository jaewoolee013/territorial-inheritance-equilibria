/- SR05W: the payoffs of the third neighbour and of the middle ruler on both sides of the tie. -/
import SR05V

open Finset

set_option linter.unusedSectionVars false

namespace SR05

open Real SR03 SR04
open SR01 hiding stk
open Set (Icc)

variable {γ B C X Y Z ε J : ℝ}

section
variable (h0 : 0 < γ) (h1 : γ < 1)
include h0 h1

theorem win_up {t J : ℝ} (ht : 0 < t) (hJ : 0 < J) : win (tullock γ) t J ≤ t ^ γ / J ^ γ := by
  have a := rpow_pos_of_pos ht γ; have b := rpow_pos_of_pos hJ γ
  unfold win; simp only [tullock_app]
  exact div_le_div_of_nonneg_left a.le b (by linarith)

theorem cut_dust {Y Z : ℝ} (hY : 0 < Y) (hZ : 0 < Z) (h : Y + Z < 1) : cut γ Y Z (us γ Y Z) ≤ Y ^ γ + Z ^ γ ∧ 0 ≤ lo γ Y (us γ Y Z) := by
  obtain ⟨a1, a2⟩ := us_mem h0 h1 hY hZ h
  have b1 := lo_le h0 h1 hY a1.le (by linarith)
  have b2 := lo_le h0 h1 (u := 1 - us γ Y Z) hZ (by linarith) (by linarith)
  have f : ∀ {Y : ℝ}, 0 < Y → Y < 1 → ph γ Y ≤ Y ^ γ := fun hY hY' =>
    mul_le_of_le_one_right (rpow_nonneg hY.le γ) (Ph_le h0 h1 ⟨hY.le, hY'.le⟩)
  refine ⟨by unfold cut; linarith [f hY (by linarith), f hZ (by linarith)], ?_⟩
  have m1 := Ph_pos h0 h1 (u := Y / us γ Y Z) ⟨div_nonneg hY.le (by linarith), (div_le_one (by linarith)).2 a1.le⟩
  have m2 := Ph_pos h0 h1 (u := us γ Y Z) ⟨by linarith, by linarith⟩
  have m3 := rpow_nonneg hY.le γ
  unfold lo; positivity

theorem am_low {X Y Z d : ℝ} (hX : 1 / 2 ≤ X) (hY : 0 < Y) (hZ : 0 < Z) (y : Y ^ γ ≤ d) (z : Z ^ γ ≤ d) : 1 - 4 * d ≤ am (tullock γ) X Y Z := by
  have hf : (1:ℝ) / 2 ≤ (1 / 2) ^ γ := by
    have := rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ) < 1 / 2) (by norm_num) h1.le; rwa [rpow_one] at this
  have g : ∀ {Y X : ℝ}, 0 < Y → 1 / 2 ≤ X → Y ^ γ ≤ d → win (tullock γ) Y X ≤ 2 * d := by
    intro Y X hY hX y
    refine (win_up h0 h1 hY (by linarith)).trans ?_
    have p : (1:ℝ) / 2 ≤ X ^ γ := hf.trans (rpow_le_rpow (by norm_num) hX h0.le)
    rw [div_le_iff₀ (by linarith)]
    have := rpow_nonneg hY.le γ
    nlinarith
  have a1 := g hY hX y
  have a2 := g hZ (by linarith : 1 / 2 ≤ X + Y) z
  have a3 := win_nonneg (γ := γ) hY.le (by linarith : 0 ≤ X)
  have a4 : win (tullock γ) (X + Y) Z = 1 - win (tullock γ) Z (X + Y) := win_flip γ (by linarith) hZ
  have a5 := win_nonneg (γ := γ) hZ.le (by linarith : 0 ≤ X + Y)
  unfold am; rw [a4]
  nlinarith

/-- The sizes of what the outer rulers bring. -/
theorem g_size {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1 / 16) : ∃ r > 0, ∀ ε J : ℝ, 0 < ε → ε < r → 0 < J → J < r →
    4 / 5 * J ^ γ ≤ gi γ ε J ∧ 3 - 20 * d ≤ gj γ ε J := by
  obtain ⟨r, hr, D⟩ := dust_small h0 h1 hd
  refine ⟨min r (1 / 16), by positivity, fun ε J hε hεr hJ hJr => ?_⟩
  have m1 := min_le_left r (1 / 16); have m2 := min_le_right r (1 / 16)
  obtain ⟨e1, -⟩ := D ε hε (by linarith)
  obtain ⟨j1, -⟩ := D J hJ (by linarith)
  have eps := rpow_pos_of_pos hε γ; have tau := rpow_pos_of_pos hJ γ
  obtain ⟨c1, c2⟩ := cut_dust h0 h1 hε hε (by linarith)
  obtain ⟨c3, c4⟩ := cut_dust h0 h1 hJ hε (by linarith)
  have wl := win_dust h0 h1 (d := d) (by linarith) hJ (by linarith : 0 < 1 - J - ε - ε) (by linarith) j1
  have hf : (1:ℝ) / 2 ≤ (1 / 2) ^ γ := by
    have := rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ) < 1 / 2) (by norm_num) h1.le; rwa [rpow_one] at this
  have wu : ∀ {Y : ℝ}, 0 < Y → Y ^ γ < d → win (tullock γ) Y (1 - J - ε - ε) ≤ 2 * d := by
    intro Y hY y
    refine (win_up h0 h1 hY (by linarith)).trans ?_
    have p : (1:ℝ) / 2 ≤ (1 - J - ε - ε) ^ γ := hf.trans (rpow_le_rpow (by norm_num) (by linarith) h0.le)
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have w1 := wu hJ j1; have w2 := wu hε e1
  have w3 := win_nonneg (γ := γ) hε.le (by linarith : 0 ≤ 1 - J - ε - ε)
  have w4 := win_nonneg (γ := γ) hJ.le (by linarith : 0 ≤ 1 - J - ε - ε)
  constructor
  · have v : 0 ≤ vK γ ε J := by
      unfold vK wK
      have b1 : 0 ≤ ae (tullock γ) (1 - J - ε) J ε := by
        unfold ae; exact mul_nonneg (win_nonneg hJ.le (by linarith)) (win_nonneg (by linarith) hε.le)
      have b2 : 0 ≤ ah (tullock γ) (1 - J - ε) ε J := by unfold ah; exact win_nonneg hJ.le (by linarith)
      have : 0 ≤ 1 - win (tullock γ) ε (1 - J - ε - ε) := by linarith
      positivity
    have : J ^ γ * (1 - d) * (1 - 2 * d) ≤ wI γ ε J * Eme γ ε := mul_le_mul wl (by unfold Eme; linarith) (by linarith) w4
    have : 4 / 5 * J ^ γ ≤ J ^ γ * (1 - d) * (1 - 2 * d) := by
      have : (4:ℝ) / 5 ≤ (1 - d) * (1 - 2 * d) := by nlinarith
      have := mul_le_mul_of_nonneg_left this tau.le; linarith
    unfold gi; linarith
  · have a1 := am_low h0 h1 (X := 1 - ε - ε) (by linarith) hε hε e1.le e1.le
    have a2 := am_low h0 h1 (X := 1 - J - ε) (by linarith) hJ hε j1.le e1.le
    have a3 := am_low h0 h1 (X := 1 - J - ε) (by linarith) hε hJ e1.le j1.le
    have b1 : 1 - 4 * d ≤ mE γ ε := by unfold mE Eme; linarith
    have b2 : 1 - 4 * d ≤ mJ γ ε J := by unfold mJ; linarith
    have d1 : (1 - 2 * d) * (1 - 4 * d) ≤ (1 - wI γ ε J) * mE γ ε := mul_le_mul (by unfold wI; linarith) b1 (by linarith) (by unfold wI; linarith)
    have d2 : (1 - 2 * d) * (1 - 4 * d) ≤ (1 - wK γ ε J) * mJ γ ε J := mul_le_mul (by unfold wK; linarith) b2 (by linarith) (by unfold wK; linarith)
    unfold gj; nlinarith

end

end SR05
