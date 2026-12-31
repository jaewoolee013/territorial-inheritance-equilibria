/- SR05G: second differences of smooth functions, uniformly near a point. -/
import SR05A
import SR04BQ
import Mathlib.Analysis.Convex.Deriv

open Set Real Filter Topology

namespace SR05

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℝ} {a : E}

/-- Second differences near a point are nearly the second derivative there. -/
theorem sd (hF : ContDiffAt ℝ 2 F a) {η : ℝ} (hη : 0 < η) : ∃ r > 0, ∀ p h k : E, ‖p - a‖ < r → ‖h‖ < r → ‖k‖ < r →
    |F (p + h + k) - F (p + h) - F (p + k) + F p - fderiv ℝ (fderiv ℝ F) a h k| ≤ η * ‖h‖ * ‖k‖ := by
  have c1 : ContDiffAt ℝ 1 (fderiv ℝ F) a := hF.fderiv_right (by norm_num)
  have st : HasStrictFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) a) a := c1.hasStrictFDerivAt_fderiv one_ne_zero
  have dd : ∀ᶠ x in 𝓝 a, DifferentiableAt ℝ F x := (hF.eventually (by simp)).mono fun x hx => hx.differentiableAt (by norm_num)
  have b := st.isLittleO.def hη
  rw [nhds_prod_eq] at b
  obtain ⟨r1, r1p, h1⟩ := Metric.eventually_nhds_iff_ball.1 (by rwa [← nhds_prod_eq] at b : ∀ᶠ p : E × E in 𝓝 (a, a), _)
  obtain ⟨r2, r2p, h2⟩ := Metric.eventually_nhds_iff_ball.1 dd
  refine ⟨min r1 r2 / 3, by positivity, fun p h k hp hh hk => ?_⟩
  have m1 := min_le_left r1 r2; have m2 := min_le_right r1 r2
  have near : ∀ s ∈ Icc (0:ℝ) 1, ‖p + s • k - a‖ < min r1 r2 ∧ ‖p + h + s • k - a‖ < min r1 r2 := by
    intro s hs
    have n : ‖s • k‖ ≤ ‖k‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]; exact mul_le_of_le_one_left (norm_nonneg _) hs.2
    constructor
    · calc ‖p + s • k - a‖ = ‖(p - a) + s • k‖ := by congr 1; abel
        _ ≤ ‖p - a‖ + ‖s • k‖ := norm_add_le _ _
        _ < _ := by linarith [norm_nonneg h]
    · calc ‖p + h + s • k - a‖ = ‖(p - a) + h + s • k‖ := by congr 1; abel
        _ ≤ ‖p - a‖ + ‖h‖ + ‖s • k‖ := norm_add₃_le
        _ < _ := by linarith
  have D : ∀ s ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun s : ℝ => F (p + h + s • k) - F (p + s • k) - s * fderiv ℝ (fderiv ℝ F) a h k)
      (fderiv ℝ F (p + h + s • k) k - fderiv ℝ F (p + s • k) k - fderiv ℝ (fderiv ℝ F) a h k) (Icc 0 1) s := by
    intro s hs
    obtain ⟨n1, n2⟩ := near s hs
    have l : ∀ q : E, HasDerivAt (fun s : ℝ => q + s • k) k s := fun q => by simpa using ((hasDerivAt_id s).smul_const k).const_add q
    have d1 := (h2 (p + h + s • k) (by rw [Metric.mem_ball, dist_eq_norm]; linarith)).hasFDerivAt.comp_hasDerivAt s (l (p + h))
    have d2 := (h2 (p + s • k) (by rw [Metric.mem_ball, dist_eq_norm]; linarith)).hasFDerivAt.comp_hasDerivAt s (l p)
    have d3 : HasDerivAt (fun s : ℝ => s * fderiv ℝ (fderiv ℝ F) a h k) (fderiv ℝ (fderiv ℝ F) a h k) s := by simpa using (hasDerivAt_id s).mul_const (fderiv ℝ (fderiv ℝ F) a h k)
    exact ((d1.sub d2).sub d3).hasDerivWithinAt
  have B : ∀ s ∈ Ico (0:ℝ) 1, ‖fderiv ℝ F (p + h + s • k) k - fderiv ℝ F (p + s • k) k - fderiv ℝ (fderiv ℝ F) a h k‖ ≤ η * ‖h‖ * ‖k‖ := by
    intro s hs
    obtain ⟨n1, n2⟩ := near s ⟨hs.1, hs.2.le⟩
    have := h1 (p + h + s • k, p + s • k) (by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]; exact ⟨by linarith, by linarith⟩)
    simp only [show p + h + s • k - (p + s • k) = h by abel] at this
    calc _ = ‖(fderiv ℝ F (p + h + s • k) - fderiv ℝ F (p + s • k) - fderiv ℝ (fderiv ℝ F) a h) k‖ := by simp
      _ ≤ ‖fderiv ℝ F (p + h + s • k) - fderiv ℝ F (p + s • k) - fderiv ℝ (fderiv ℝ F) a h‖ * ‖k‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
  have := norm_image_sub_le_of_norm_deriv_le_segment_01' D B
  simp only [one_smul, one_mul, zero_smul, zero_mul, add_zero, sub_zero, Real.norm_eq_abs] at this
  convert this using 2; ring

/-- Second differences are bounded. -/
theorem sd_bound (hF : ContDiffAt ℝ 2 F a) : ∃ C > 0, ∃ r > 0, ∀ p h k : E, ‖p - a‖ < r → ‖h‖ < r → ‖k‖ < r →
    |F (p + h + k) - F (p + h) - F (p + k) + F p| ≤ C * ‖h‖ * ‖k‖ := by
  obtain ⟨r, hr, H⟩ := sd hF one_pos
  refine ⟨‖fderiv ℝ (fderiv ℝ F) a‖ + 1, by positivity, r, hr, fun p h k hp hh hk => ?_⟩
  have h1 := H p h k hp hh hk
  have h2 : |fderiv ℝ (fderiv ℝ F) a h k| ≤ ‖fderiv ℝ (fderiv ℝ F) a‖ * ‖h‖ * ‖k‖ := by
    rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm₂ _ _ _
  have := abs_sub_abs_le_abs_sub (F (p + h + k) - F (p + h) - F (p + k) + F p) (fderiv ℝ (fderiv ℝ F) a h k)
  linarith

/-- **Strong convexity spreads** from a point to a neighbourhood, along the directions `D`. -/
theorem convex_near (hF : ContDiffAt ℝ 2 F a) {D : Set E} (hD : ∀ h ∈ D, ∀ s : ℝ, s • h ∈ D) {c r0 : ℝ} (hc : 0 < c) (hr0 : 0 < r0)
    (h : ∀ h ∈ D, ‖h‖ < r0 → c * ‖h‖ ^ 2 ≤ F (a + h) + F (a - h) - 2 * F a) :
    ∃ r > 0, ∀ p, ‖p - a‖ < r → ∀ h ∈ D, ‖h‖ < r → c / 2 * ‖h‖ ^ 2 ≤ F (p + h) + F (p - h) - 2 * F p := by
  obtain ⟨r, hr, H⟩ := sd hF (by positivity : 0 < c / 4)
  have L : ∀ h ∈ D, 3 * c / 4 * ‖h‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ F) a h h := by
    intro v hv
    set s := min r r0 / (2 * (‖v‖ + 1)) with hs
    have n := norm_nonneg v
    have s0 : 0 < s := by positivity
    have sv : ‖s • v‖ < min r r0 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos s0, hs]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      have : 0 < min r r0 := by positivity
      nlinarith
    have m1 := min_le_left r r0; have m2 := min_le_right r r0
    have g1 := h (s • v) (hD v hv s) (by linarith)
    have g2 := H (a - s • v) (s • v) (s • v) (by rw [show a - s • v - a = -(s • v) by abel, norm_neg]; linarith) (by linarith) (by linarith)
    rw [show a - s • v + s • v + s • v = a + s • v by abel, show a - s • v + s • v = a by abel] at g2
    simp [norm_smul, abs_of_pos s0] at g1 g2
    have g3 := (abs_le.1 g2).2
    have : s ^ 2 * (3 * c / 4 * ‖v‖ ^ 2) ≤ s ^ 2 * fderiv ℝ (fderiv ℝ F) a v v := by nlinarith
    exact le_of_mul_le_mul_left this (by positivity)
  refine ⟨r / 2, by positivity, fun p hp v hv hh => ?_⟩
  have g2 := H (p - v) v v (by
    calc ‖p - v - a‖ = ‖(p - a) - v‖ := by congr 1; abel
      _ ≤ ‖p - a‖ + ‖v‖ := norm_sub_le _ _
      _ < r := by linarith) (by linarith) (by linarith)
  rw [show p - v + v + v = p + v by abel, show p - v + v = p by abel] at g2
  have := (abs_le.1 g2).1; have := L v hv
  nlinarith

/-- Lipschitz near the point. -/
theorem lip_near (hF : ContDiffAt ℝ 2 F a) : ∃ C > 0, ∃ r > 0, ∀ p q : E, ‖p - a‖ < r → ‖q - a‖ < r → |F p - F q| ≤ C * ‖p - q‖ := by
  obtain ⟨K, t, ht, hK⟩ := (hF.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).exists_lipschitzOnWith
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.1 ht
  refine ⟨K + 1, by positivity, r, hr, fun p q hp hq => ?_⟩
  have := hK.dist_le_mul p (h (by rwa [Metric.mem_ball, dist_eq_norm])) q (h (by rwa [Metric.mem_ball, dist_eq_norm]))
  rw [Real.dist_eq, dist_eq_norm] at this
  nlinarith [norm_nonneg (p - q)]

/-! ### `gg` near one half -/

theorem gg_growth {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) {y : ℝ} (hy : |y| ≤ 1 / 2) : gg γ (1 / 2 + y) ≤ gg γ (1 / 2) - γ * (1 - γ) * y ^ 2 := by
  have k : 0 < γ * (1 - γ) := mul_pos h0 (by linarith)
  have cv : ConcaveOn ℝ (Icc (0:ℝ) 1) fun x => x ^ γ + γ * (1 - γ) / 2 * x ^ 2 := by
    have D1 : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (fun x => x ^ γ + γ * (1 - γ) / 2 * x ^ 2) (γ * x ^ (γ - 1) + γ * (1 - γ) * x) x := fun x hx => by
      have d1 := (hasDerivAt_rpow_const (x := x) (p := γ) (Or.inl hx.1.ne'))
      have d2 := ((hasDerivAt_pow 2 x).const_mul (γ * (1 - γ) / 2))
      refine (d1.add d2).congr_deriv ?_
      push_cast; ring
    have D2 : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (fun x => γ * x ^ (γ - 1) + γ * (1 - γ) * x) (γ * ((γ - 1) * x ^ (γ - 1 - 1)) + γ * (1 - γ)) x := fun x hx => by
      have d1 := ((hasDerivAt_rpow_const (x := x) (p := γ - 1) (Or.inl hx.1.ne')).const_mul γ)
      have d2 := ((hasDerivAt_id x).const_mul (γ * (1 - γ)))
      refine (d1.add d2).congr_deriv ?_
      ring
    have D3 : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (deriv fun x => x ^ γ + γ * (1 - γ) / 2 * x ^ 2) (γ * ((γ - 1) * x ^ (γ - 1 - 1)) + γ * (1 - γ)) x := fun x hx =>
      (D2 x hx).congr_of_eventuallyEq ((Ioo_mem_nhds hx.1 hx.2 |> fun h => Filter.mem_of_superset h fun y hy => (D1 y hy).deriv : ∀ᶠ y in 𝓝 x, _))
    refine concaveOn_of_deriv2_nonpos (convex_Icc 0 1) ?_ ?_ ?_ ?_
    · exact ((continuous_rpow_const h0.le).add (by fun_prop)).continuousOn
    · rw [interior_Icc]; exact fun x hx => (D1 x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; exact fun x hx => (D3 x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      show deriv (deriv fun x => x ^ γ + γ * (1 - γ) / 2 * x ^ 2) x ≤ 0
      rw [(D3 x hx).deriv]
      have : 1 ≤ x ^ (γ - 1 - 1) := one_le_rpow_of_pos_of_le_one_of_nonpos hx.1 hx.2.le (by linarith)
      nlinarith
  obtain ⟨a1, a2⟩ := abs_le.1 hy
  have := cv.2 (x := 1 / 2 + y) (y := 1 / 2 - y) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at this
  rw [show 1 / 2 * (1 / 2 + y) + 1 / 2 * (1 / 2 - y) = (1:ℝ) / 2 by ring] at this
  unfold gg
  rw [show (1:ℝ) - (1 / 2 + y) = 1 / 2 - y by ring, show (1:ℝ) - 1 / 2 = 1 / 2 by norm_num]
  nlinarith

theorem Ph_growth {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) {y : ℝ} (hy : |y| ≤ 1 / 2) : kk γ + γ * (1 - γ) / 4 * y ^ 2 ≤ Ph γ (1 / 2 + y) := by
  obtain ⟨a1, a2⟩ := abs_le.1 hy
  have g := gg_growth h0 h1 hy
  have p := gg_pos h0 h1 (⟨by linarith, by linarith⟩ : 1 / 2 + y ∈ Icc (0:ℝ) 1)
  have k0 := kk_pos (γ := γ); have k2 := kk_half h0; have k1 := kk_lt h1
  have hh : gg γ (1 / 2) * kk γ = 1 := by
    rw [← Ph_half, Ph]; have := gg_pos h0 h1 (⟨by norm_num, by norm_num⟩ : (1:ℝ) / 2 ∈ Icc (0:ℝ) 1); field_simp
  unfold Ph
  rw [le_div_iff₀ p]
  have q : 0 ≤ γ * (1 - γ) * y ^ 2 := mul_nonneg (mul_nonneg h0.le (by linarith)) (sq_nonneg _)
  have g2 : gg γ (1 / 2) < 2 := by nlinarith [gg_pos h0 h1 (⟨by norm_num, by norm_num⟩ : (1:ℝ) / 2 ∈ Icc (0:ℝ) 1)]
  calc _ ≤ (kk γ + γ * (1 - γ) / 4 * y ^ 2) * (gg γ (1 / 2) - γ * (1 - γ) * y ^ 2) := mul_le_mul_of_nonneg_left g (by positivity)
    _ ≤ 1 := by nlinarith

end SR05
