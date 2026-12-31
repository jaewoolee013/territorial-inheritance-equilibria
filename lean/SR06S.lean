/- SR06S: the sizes of the payoffs in the star with two equal leaves. The heir gains. -/
import SR06Q
import SR05W

open Filter Topology

set_option linter.unusedSectionVars false

namespace SR06

open Real SR03 SR04 SR05
open SR01 hiding stk
open Set (Icc)

variable {γ : ℝ}

section
variable (h0 : 0 < γ) (h1 : γ < 1)
include h0 h1

/-- The loss `aa` stays below one half. -/
theorem aa_size : ∃ m > 0, ∃ r > 0, ∀ B C : ℝ, |B - 1 / 2| < r → 0 < C → C < r → aa γ B (us γ B C) C (C ^ γ) < 1 / 2 - m ∧ 1 / 4 ≤ aa γ B (us γ B C) C (C ^ γ) := by
  have h2 := cc_half; have h3 := cc_lt; have h4 := cc_pos
  have k0 := kk_pos (γ := γ)
  have bp := b0_pos h0 h1
  have cd : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ => aa γ (1 / 2 + p.1) p.2.1 p.2.2.1 p.2.2.2) (0, cc, 0, 0) := by
    refine (aa_cd (γ := γ) (f := fun p : ℝ × ℝ × ℝ × ℝ => 1 / 2 + p.1) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) ?_ ?_ ?_ ?_ ?_).continuousAt <;> simp <;> linarith
  have v : aa γ (1 / 2 + 0) cc 0 0 = 1 / 2 - b0 γ / (4 * kk γ) := by
    have b := base_val (γ := γ) (B := 1 / 2) (u := cc) (by norm_num) h2 (by linarith)
    have p : pr γ (1 / 2) 0 0 = 2 * kk γ := by unfold pr; rw [sub_zero, zero_add, SR05.half_pow]; field_simp
    rw [p, half_div, Ph_half] at b
    rw [add_zero]
    have : aa γ (1 / 2) cc 0 0 = (Ph γ cc * Ph γ cc + kk γ) / 2 / (2 * kk γ) := by rw [← b]; field_simp
    rw [this]; unfold b0; field_simp; ring
  have pP : 0 < Ph γ cc := Ph_pos h0 h1 cc_mem
  have bk : b0 γ < kk γ := by unfold b0; have := pow_pos pP 2; linarith
  have q1 : 0 < b0 γ / (4 * kk γ) := by positivity
  have q2 : b0 γ / (4 * kk γ) < 1 / 4 := by rw [div_lt_iff₀ (by positivity)]; linarith
  have ev := (cd.eventually_lt continuousAt_const (by change aa γ (1 / 2 + 0) cc 0 0 < 1 / 2 - b0 γ / (4 * kk γ) / 2; rw [v]; linarith)).and
    (continuousAt_const.eventually_lt cd (by change 1 / 4 < aa γ (1 / 2 + 0) cc 0 0; rw [v]; linarith))
  obtain ⟨r1, hr1, H⟩ := Metric.eventually_nhds_iff.1 ev
  obtain ⟨r2, hr2, N⟩ := half_near h0 h1 hr1
  obtain ⟨r3, hr3, D⟩ := dust_small h0 h1 hr1
  refine ⟨b0 γ / (4 * kk γ) / 2, by positivity, min r1 (min r2 r3), by positivity, fun B C hB hC hCr => ?_⟩
  have m1 := min_le_left r1 (min r2 r3); have m2 := (min_le_right r1 (min r2 r3)).trans (min_le_left _ _); have m3 := (min_le_right r1 (min r2 r3)).trans (min_le_right _ _)
  obtain ⟨a1, a2⟩ := H (y := (B - 1 / 2, us γ B C, C, C ^ γ)) (by
    rw [dist_eq_norm, Prod.mk_sub_mk, Prod.mk_sub_mk, Prod.mk_sub_mk, nE4, sub_zero, sub_zero, sub_zero]
    refine max_lt (by linarith) (max_lt (N B C (by linarith) hC (by linarith)) (max_lt (by rw [abs_of_pos hC]; linarith) ?_))
    rw [abs_of_pos (rpow_pos_of_pos hC γ)]; exact (D C hC (by linarith)).1)
  simp only [show 1 / 2 + (B - 1 / 2) = B by ring] at a1 a2
  exact ⟨a1, a2.le⟩

theorem win01 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) : 0 ≤ win (tullock γ) x y ∧ win (tullock γ) x y ≤ 1 := ⟨win_nonneg hx hy.le, win_le_one hx hy⟩

theorem lo_nonneg {Y u : ℝ} (hY : 0 < Y) (hu : Y ≤ u) (hu' : u ≤ 1) : 0 ≤ SR05.lo γ Y u := by
  have u0 : 0 < u := by linarith
  have m1 := Ph_pos h0 h1 (u := Y / u) ⟨by positivity, (div_le_one u0).2 hu⟩
  have m2 := Ph_pos h0 h1 (u := u) ⟨u0.le, hu'⟩
  unfold SR05.lo; positivity

theorem oth_nonneg {I Q S : ℝ} (hI : 0 < I) (hQ : 0 < Q) (hS : 0 < S) (h : I + Q + S < 1) : 0 ≤ oth γ I Q S := by
  obtain ⟨u1, u2⟩ := us_mem h0 h1 hQ hS (by linarith)
  have l := lo_nonneg h0 h1 hQ u1.le (by linarith)
  obtain ⟨w1, w2⟩ := win01 h0 h1 (x := I) (y := 1 - I - Q - S) hI.le (by linarith)
  have X0 : 0 < 1 - Q - S := by linarith
  have a1 : 0 ≤ ae (tullock γ) (1 - Q - S) Q S := mul_nonneg (win_nonneg hQ.le X0.le) (win_nonneg (by linarith) hS.le)
  have a2 : 0 ≤ ah (tullock γ) (1 - Q - S) S Q := win_nonneg hQ.le (by linarith)
  unfold oth Lw
  have : 0 ≤ 1 - win (tullock γ) I (1 - I - Q - S) := by linarith
  positivity

set_option maxHeartbeats 1000000 in
/-- **The numbers of the symmetric star.** -/
theorem star_nums {ρ : ℝ} (hρ : 0 < ρ) : ∃ r > 0, ∀ ε J : ℝ, 0 < ε → ε < r → 0 < J → J < r → L0 γ ε J ≤ ρ →
    0 ≤ WN γ (ε, ε, J, 0) ∧ WN γ (ε, ε, J, 0) < WH γ (ε, ε, J, 0) ∧ 4 / 5 * ε ^ γ ≤ WH γ (ε, ε, J, 0) ∧ 4 - 2 * ρ ≤ WM γ (ε, ε, J, 0) := by
  obtain ⟨m, hm, r1, hr1, A⟩ := aa_size h0 h1
  set d := min (1 / 40) (ρ / 20) with hd
  have d0 : 0 < d := by positivity
  have d1 : d ≤ 1 / 40 := min_le_left _ _
  have d2 : d ≤ ρ / 20 := min_le_right _ _
  obtain ⟨r2, hr2, G⟩ := g_size h0 h1 d0 (by linarith)
  obtain ⟨r3, hr3, D⟩ := dust_small h0 h1 d0
  obtain ⟨r4, hr4, XU⟩ := xq_ub h0 h1 (d := 1) (by norm_num)
  refine ⟨min (min r1 r2) (min r3 (min r4 (1 / 16))), by positivity, fun ε J hε hεr hJ hJr hL => ?_⟩
  have m1 := (min_le_left (min r1 r2) (min r3 (min r4 (1 / 16)))).trans (min_le_left _ _); have m2 := (min_le_left (min r1 r2) (min r3 (min r4 (1 / 16)))).trans (min_le_right _ _)
  have m3 := (min_le_right (min r1 r2) (min r3 (min r4 (1 / 16)))).trans (min_le_left _ _)
  have m4 := (min_le_right (min r1 r2) (min r3 (min r4 (1 / 16)))).trans ((min_le_right _ _).trans (min_le_left _ _))
  have m5 := (min_le_right (min r1 r2) (min r3 (min r4 (1 / 16)))).trans ((min_le_right _ _).trans (min_le_right _ _))
  have e0 := rpow_pos_of_pos hε γ; have j0 := rpow_pos_of_pos hJ γ
  have ed := (D ε hε (by linarith)).1; have jd := (D J hJ (by linarith)).1
  have eB : (1:ℝ) / 2 - J / 2 + 0 = 1 / 2 - J / 2 := by ring
  have eB' : (1:ℝ) / 2 - J / 2 - 0 = 1 / 2 - J / 2 := by ring
  have dB : |1 / 2 - J / 2 - 1 / 2| = J / 2 := by rw [show 1 / 2 - J / 2 - 1 / 2 = -(J / 2) by ring, abs_neg, abs_of_pos (by linarith)]
  obtain ⟨a1, a2⟩ := A (1 / 2 - J / 2) J (by rw [dB]; linarith) hJ (by linarith)
  obtain ⟨q0, -⟩ := XU (1 / 2 - J / 2) ε (by rw [dB]; linarith) hε (by linarith)
  obtain ⟨u1, u2⟩ := us_mem h0 h1 (B := 1 / 2 - J / 2) (C := J) (by linarith) hJ (by linarith)
  have i1 := lo_le h0 h1 (u := 1 - us γ (1 / 2 - J / 2) J) hJ (by linarith) (by linarith)
  have i2 := lo_nonneg h0 h1 (u := 1 - us γ (1 / 2 - J / 2) J) hJ (by linarith) (by linarith)
  have i3 := ph_le_pow h0 h1 hJ (by linarith : J < 1)
  have i4 := (ph_mem h0 h1 (y := J) ⟨hJ.le, by linarith⟩).1
  have iv0 : 0 ≤ iv γ (1 / 2 - J / 2) J := by unfold iv; linarith
  have iv1 : iv γ (1 / 2 - J / 2) J ≤ 1 / 40 := by unfold iv; linarith
  have hv0 : 0 < hv γ (1 / 2 - J / 2) J := by unfold hv; linarith
  have o1 := oth_nonneg h0 h1 hJ hε hε (by linarith : J + ε + ε < 1)
  have o2 := oth_nonneg h0 h1 hε hε hJ (by linarith : ε + ε + J < 1)
  have ow : 4 / 5 * ε ^ γ ≤ own γ ε J ε := by
    have w := win_dust h0 h1 (d := d) (by linarith) hε (by linarith : 0 < 1 - ε - J - ε) (by linarith) ed
    have c := (cut_dust h0 h1 hJ hε (by linarith)).1
    have : (1 - d) * (1 - 2 * d) ≤ Ev γ J ε * (1 - d) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by unfold Ev; linarith) (by linarith)
    have b : ε ^ γ * (1 - d) * (1 - 2 * d) ≤ own γ ε J ε := mul_le_mul w (by unfold Ev; linarith) (by linarith) (win01 h0 h1 hε.le (by linarith)).1
    have : ε ^ γ * (4 / 5) ≤ ε ^ γ * ((1 - d) * (1 - 2 * d)) := mul_le_mul_of_nonneg_left (by nlinarith) e0.le
    linarith
  set q := xq γ (1 / 2 - J / 2) ε (ε ^ γ) with hq
  have qh : 0 < q * hv γ (1 / 2 - J / 2) J := mul_pos q0 hv0
  have dif : CkH γ (1 / 2 - J / 2) (1 / 2 - J / 2) ε ε J - CkN γ (1 / 2 - J / 2) ε J = q ^ 2 * (1 - 2 * aa γ (1 / 2 - J / 2) (us γ (1 / 2 - J / 2) J) J (J ^ γ) + iv γ (1 / 2 - J / 2) J) := by
    unfold CkH CkN hv; rw [← hq]; ring
  have dif0 : 0 < q ^ 2 * (1 - 2 * aa γ (1 / 2 - J / 2) (us γ (1 / 2 - J / 2) J) J (J ^ γ) + iv γ (1 / 2 - J / 2) J) := mul_pos (pow_pos q0 2) (by linarith)
  have n0 : 0 ≤ CkN γ (1 / 2 - J / 2) ε J := qh.le
  simp only [WN, WH, WM, eB, eB']
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  have g := (G ε J hε (by linarith) hJ (by linarith)).2
  have gm : mid γ J ε ε + mid γ ε J ε + mid γ ε J ε = gj γ ε J := by
    unfold mid gj wI wK mE mJ Eme Lw Ev
    rw [show 1 - ε - J - ε = 1 - J - ε - ε by ring]; ring
  rw [Nt_L0, gm]; linarith

end

end SR06
