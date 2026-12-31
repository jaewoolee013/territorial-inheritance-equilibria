/- SR06H: two leaves with different armies: the smaller leaf meets the larger army, and the best plan moves in proportion to the difference. -/
import SR06G

open Set Real Filter Topology

set_option linter.unusedSectionVars false

namespace SR06

open SR05

variable {γ : ℝ}

theorem near5 {y ua ub C τ r : ℝ} (hy : |y| < r) (ha : |ua - cc| < r) (hb : |ub - cc| < r) (hC : |C| < r) (hτ : |τ| < r) : ‖((y, ua, ub, C, τ) : E5) - a5‖ < r := by
  have : ((y, ua, ub, C, τ) : E5) - a5 = (y, ua - cc, ub - cc, C, τ) := by simp [a5]
  rw [this, nE5]; exact max_lt hy (max_lt ha (max_lt hb (max_lt hC hτ)))

theorem near4 {ε1 e1 ε2 e2 r : ℝ} (h1 : |ε1| < r) (h2 : |e1| < r) (h3 : |ε2| < r) (h4 : |e2| < r) : ‖((ε1, e1, ε2, e2) : E4)‖ < r := by
  rw [nE4]; exact max_lt h1 (max_lt h2 (max_lt h3 h4))

theorem near9 {h : E5} {k : E4} {r : ℝ} (h1 : ‖h - a5‖ < r) (h2 : ‖k‖ < r) : ‖((h, k) : E5 × E4) - (a5, 0)‖ < r := by
  have : ((h, k) : E5 × E4) - (a5, 0) = (h - a5, k) := by simp
  rw [this, nPr]; exact max_lt h1 h2

theorem dP (s ua ub C τ : ℝ) : ((s, ua, ub, C, τ) : E5) - (-s, ub, ua, C, τ) = (2 * s, ua - ub, ub - ua, 0, 0) := by
  ext <;> simp; ring

/-- The mixed differences of a smooth function of two groups of variables. -/
theorem mixed {F : E5 × E4 → ℝ} (hF : ContDiffAt ℝ 2 F (a5, 0)) : ∃ C > 0, ∃ r > 0, ∀ h h' : E5, ∀ k k' : E4, ‖h - a5‖ < r → ‖h' - a5‖ < r → ‖k‖ < r → ‖k'‖ < r →
    |F (h', k') - F (h', k) - (F (h, k') - F (h, k))| ≤ C * ‖h' - h‖ * ‖k' - k‖ := by
  obtain ⟨C, hC, r, hr, H⟩ := sd_bound hF
  refine ⟨C, hC, r / 2, by positivity, fun h h' k k' a1 a2 a3 a4 => ?_⟩
  have n1 : ‖((h' - h, 0) : E5 × E4)‖ = ‖h' - h‖ := by rw [nPr, norm_zero]; exact max_eq_left (norm_nonneg _)
  have n2 : ‖((0, k' - k) : E5 × E4)‖ = ‖k' - k‖ := by rw [nPr, norm_zero]; exact max_eq_right (norm_nonneg _)
  have := H (h, k) (h' - h, 0) (0, k' - k) (by have := near9 a1 a3; linarith) (by
    rw [n1]
    calc ‖h' - h‖ = ‖(h' - a5) - (h - a5)‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
      _ < r := by linarith) (by rw [n2]; exact (norm_sub_le _ _).trans_lt (by linarith))
  rw [n1, n2] at this
  have e1 : ((h, k) : E5 × E4) + (h' - h, 0) + (0, k' - k) = (h', k') := by simp
  have e2 : ((h, k) : E5 × E4) + (h' - h, 0) = (h', k) := by simp
  have e3 : ((h, k) : E5 × E4) + (0, k' - k) = (h, k') := by simp
  rw [e1, e2, e3] at this
  convert this using 2; ring

section
variable (h0 : 0 < γ) (h1 : γ < 1)
include h0 h1

/-- **The larger army belongs on the smaller leaf.** -/
theorem sign_two {L : ℝ} (hL : 0 < L) : ∃ g > 0, ∃ r > 0, ∀ s ua ub C τ ε1 e1 ε1' e1' ε2 e2 : ℝ, 0 ≤ s → s < r → |ua - cc| < r → |ub - cc| < r → |ua - ub| ≤ L * s →
    |C| < r → |τ| < r → |ε1| < r → 0 ≤ e1 → e1 ≤ e1' → e1' < r → |ε1'| < r → |ε1' - ε1| ≤ e1' - e1 → |ε2| < r → |e2| < r →
    g * s * (e1' - e1) ≤ FF γ (1 / 2 - C / 2 + s) ua (1 / 2 - C / 2 - s) ub ε1' e1' ε2 e2 C τ - FF γ (1 / 2 - C / 2 + s) ua (1 / 2 - C / 2 - s) ub ε1 e1 ε2 e2 C τ -
      (FF γ (1 / 2 - C / 2 - s) ub (1 / 2 - C / 2 + s) ua ε1' e1' ε2 e2 C τ - FF γ (1 / 2 - C / 2 - s) ub (1 / 2 - C / 2 + s) ua ε1 e1 ε2 e2 C τ) := by
  obtain ⟨g, hg, G⟩ := A2_der h0 h1
  obtain ⟨-, cA⟩ := both_cd (γ := γ)
  obtain ⟨C0, hC0, r1, hr1, X⟩ := mixed cA
  set Λ := 2 + L with hΛ
  have Λ0 : 0 < Λ := by positivity
  have st := (cA.hasStrictFDerivAt_fderiv (by norm_num)).isLittleO.def (by positivity : 0 < g / (2 * Λ))
  rw [nhds_prod_eq] at st
  obtain ⟨r2, r2p, S⟩ := Metric.eventually_nhds_iff_ball.1 (by rwa [← nhds_prod_eq] at st : ∀ᶠ p : (E5 × E4) × (E5 × E4) in 𝓝 ((a5, 0), (a5, 0)), _)
  refine ⟨g, hg, min (min r1 r2) (g / (2 * C0 * Λ)), by positivity, fun s ua ub C τ ε1 e1 ε1' e1' ε2 e2 s0 sr ha hb hab hC hτ hε1 he1 hee he1' hε1' hd hε2 he2 => ?_⟩
  have m1 := (min_le_left (min r1 r2) (g / (2 * C0 * Λ))).trans (min_le_left _ _); have m2 := (min_le_left (min r1 r2) (g / (2 * C0 * Λ))).trans (min_le_right _ _)
  have m3 := min_le_right (min r1 r2) (g / (2 * C0 * Λ))
  have np : ‖((s, ua, ub, C, τ) : E5) - a5‖ < min (min r1 r2) (g / (2 * C0 * Λ)) := near5 (by rwa [abs_of_nonneg s0]) ha hb hC hτ
  have nm : ‖((-s, ub, ua, C, τ) : E5) - a5‖ < min (min r1 r2) (g / (2 * C0 * Λ)) := near5 (by rwa [abs_neg, abs_of_nonneg s0]) hb ha hC hτ
  have nk : ‖((ε1, e1, ε2, e2) : E4)‖ < min (min r1 r2) (g / (2 * C0 * Λ)) := near4 hε1 (by rw [abs_of_nonneg he1]; linarith) hε2 he2
  have nk' : ‖((ε1', e1', ε2, e2) : E4)‖ < min (min r1 r2) (g / (2 * C0 * Λ)) := near4 hε1' (by rw [abs_of_nonneg (he1.trans hee)]; linarith) hε2 he2
  have dh : ‖((s, ua, ub, C, τ) : E5) - (-s, ub, ua, C, τ)‖ ≤ Λ * s := by
    rw [dP, nE5, abs_zero, abs_of_nonneg (by linarith : 0 ≤ 2 * s), abs_sub_comm ub ua]
    have : 0 ≤ L * s := by positivity
    have e : Λ * s = 2 * s + L * s := by rw [hΛ]; ring
    rw [e]
    exact max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (by linarith))))
  have dk : ‖((ε1', e1', ε2, e2) : E4) - (ε1, e1, ε2, e2)‖ ≤ e1' - e1 := by
    have : ((ε1', e1', ε2, e2) : E4) - (ε1, e1, ε2, e2) = (ε1' - ε1, e1' - e1, 0, 0) := by simp; rfl
    rw [this, nE4, abs_zero, abs_of_nonneg (by linarith : 0 ≤ e1' - e1)]
    exact max_le hd (max_le le_rfl (max_le (by linarith) (by linarith)))
  have x := X (-s, ub, ua, C, τ) (s, ua, ub, C, τ) (ε1, e1, ε2, e2) (ε1', e1', ε2, e2) (by linarith) (by linarith) (by linarith) (by linarith)
  have st := S (((s, ua, ub, C, τ), (ε1, e1, ε2, e2)), ((-s, ub, ua, C, τ), (ε1, e1, ε2, e2))) (by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
    exact ⟨(near9 np nk).trans_le m2, (near9 nm nk).trans_le m2⟩)
  have e9 : (((s, ua, ub, C, τ), (ε1, e1, ε2, e2)) : E5 × E4) - ((-s, ub, ua, C, τ), (ε1, e1, ε2, e2)) = ((2 * s, ua - ub, ub - ua, 0, 0), 0) := by
    rw [Prod.mk_sub_mk, dP, sub_self]
  have n9 : ‖(((2 * s, ua - ub, ub - ua, 0, 0), 0) : E5 × E4)‖ ≤ Λ * s := by
    rw [nPr, norm_zero]
    rw [← dP s ua ub C τ]; exact max_le dh (by positivity)
  simp only [e9, G] at st
  rw [Real.norm_eq_abs] at st
  have st2 := (abs_le.1 st).1
  have b1 : g / (2 * Λ) * ‖(((2 * s, ua - ub, ub - ua, 0, 0), 0) : E5 × E4)‖ ≤ g / 2 * s := by
    have := mul_le_mul_of_nonneg_left n9 (by positivity : 0 ≤ g / (2 * Λ))
    rwa [show g / (2 * Λ) * (Λ * s) = g / 2 * s by field_simp] at this
  set P := ((s, ua, ub, C, τ) : E5); set Q := ((-s, ub, ua, C, τ) : E5)
  set k := ((ε1, e1, ε2, e2) : E4); set k' := ((ε1', e1', ε2, e2) : E4)
  have x1 := (abs_le.1 x).1
  have b2 : e1' * (C0 * ‖P - Q‖ * ‖k' - k‖) ≤ g / 2 * s * (e1' - e1) := by
    have a1 : C0 * ‖P - Q‖ * ‖k' - k‖ ≤ C0 * (Λ * s) * (e1' - e1) := mul_le_mul (mul_le_mul_of_nonneg_left dh hC0.le) dk (norm_nonneg _) (by positivity)
    have a2 : e1' ≤ g / (2 * C0 * Λ) := by linarith
    calc _ ≤ g / (2 * C0 * Λ) * (C0 * (Λ * s) * (e1' - e1)) := mul_le_mul a2 a1 (by positivity) (by positivity)
      _ = _ := by field_simp
  have f1 : A2 γ (P, k) - A2 γ (Q, k) ≥ g * (2 * s) - g / 2 * s := by linarith
  have f2 := mul_le_mul_of_nonneg_left f1 (by linarith : 0 ≤ e1' - e1)
  have f3 := mul_le_mul_of_nonneg_left x1 (he1.trans hee)
  have dec : ∀ a b : ℝ, ∀ (y ua ub : ℝ), FF γ (1 / 2 - C / 2 + y) ua (1 / 2 - C / 2 - y) ub a b ε2 e2 C τ = b * A2 γ ((y, ua, ub, C, τ), (a, b, ε2, e2)) +
      (xq γ (1 / 2 - C / 2 - y) ε2 e2 * aa γ (1 / 2 - C / 2 - y) ub C τ - fC γ C τ * xq γ (1 / 2 - C / 2 - y) ε2 e2) := fun a b y ua ub => by rw [FF_AF]; rfl
  have d1 := dec ε1' e1' s ua ub; have d2 := dec ε1 e1 s ua ub
  have d3 := dec ε1' e1' (-s) ub ua; have d4 := dec ε1 e1 (-s) ub ua
  rw [sub_neg_eq_add, ← sub_eq_add_neg] at d3 d4
  rw [d1, d2, d3, d4]
  have q0 : 0 ≤ g * s * (e1' - e1) := mul_nonneg (by positivity) (by linarith)
  change _ ≤ e1' * A2 γ (P, k') + _ - (e1 * A2 γ (P, k) + _) - (e1' * A2 γ (Q, k') + _ - (e1 * A2 γ (Q, k) + _))
  nlinarith

/-- The chances to lose a front. -/
theorem xq_mem {B ε r : ℝ} (hε : 0 < ε) (hB : ε < B) (_ : B < r) : 0 < xq γ B ε (ε ^ γ) ∧ xq γ B ε (ε ^ γ) < 1 := by
  have e0 := rpow_pos_of_pos hε γ
  have b0 := rpow_pos_of_pos (sub_pos.2 hB) γ
  unfold xq pr
  exact ⟨by positivity, by rw [mul_one_div, div_lt_one (by positivity)]; linarith⟩

theorem aa_min {B u C : ℝ} (hB : 0 < B) (hC : 0 < C) (h : B + C < 1) (hu : B ≤ u) (hu' : u ≤ 1 - C) : aa γ B (us γ B C) C (C ^ γ) ≤ aa γ B u C (C ^ γ) := by
  obtain ⟨v1, v2⟩ := us_mem h0 h1 hB hC h
  have mn := us_min h0 h1 hB hC h hu hu'
  unfold aa
  rw [cutl_eq h0 hB hC v1.le v2.le, cutl_eq h0 hB hC hu hu']
  linarith

omit h0 h1 in
theorem FF_mono {Ba ua ua' Bb ub ub' ε1 e1 ε2 e2 C τ : ℝ} (x0 : 0 ≤ xq γ Ba ε1 e1) (x1 : xq γ Ba ε1 e1 ≤ 1) (z0 : 0 ≤ xq γ Bb ε2 e2) (z1 : xq γ Bb ε2 e2 ≤ 1)
    (ha : aa γ Ba ua C τ ≤ aa γ Ba ua' C τ) (hb : aa γ Bb ub C τ ≤ aa γ Bb ub' C τ) : FF γ Ba ua Bb ub ε1 e1 ε2 e2 C τ ≤ FF γ Ba ua' Bb ub' ε1 e1 ε2 e2 C τ := by
  have a := mul_le_mul_of_nonneg_left ha (mul_nonneg x0 (by linarith : 0 ≤ 1 - xq γ Bb ε2 e2))
  have b := mul_le_mul_of_nonneg_left hb (mul_nonneg z0 (by linarith : 0 ≤ 1 - xq γ Ba ε1 e1))
  unfold FF; linarith

end

end SR06
