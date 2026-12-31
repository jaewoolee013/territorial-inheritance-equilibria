/- SR06G: two leaves with different armies: the loss of the middle ruler near two halves, and on which leaf he puts the larger army. -/
import SR05Q

open Set Real Filter Topology

set_option linter.unusedSectionVars false

namespace SR06

open SR05

variable {γ : ℝ}

/-- The chance to lose a front against `ε` when the army there is `B` at the end; `e = ε^γ`. -/
noncomputable def xq (γ B ε e : ℝ) : ℝ := e * pr γ B ε e

/-- The loss with two leaves `ε1`, `ε2`, without an attack on the third neighbour and apart from the duel at the end. -/
noncomputable def FF (γ Ba ua Bb ub ε1 e1 ε2 e2 C τ : ℝ) : ℝ :=
  xq γ Ba ε1 e1 * aa γ Ba ua C τ + xq γ Bb ε2 e2 * aa γ Bb ub C τ - fC γ C τ * (xq γ Ba ε1 e1 + xq γ Bb ε2 e2) + (1 + fC γ C τ) * (xq γ Ba ε1 e1 * xq γ Bb ε2 e2) -
    xq γ Ba ε1 e1 * xq γ Bb ε2 e2 * (aa γ Ba ua C τ + aa γ Bb ub C τ)

/-- The factor of the first leaf in `FF`. -/
noncomputable def AF (γ Ba ua Bb ub ε1 e1 ε2 e2 C τ : ℝ) : ℝ :=
  pr γ Ba ε1 e1 * (aa γ Ba ua C τ - fC γ C τ + (1 + fC γ C τ) * xq γ Bb ε2 e2 - xq γ Bb ε2 e2 * (aa γ Ba ua C τ + aa γ Bb ub C τ))

theorem FF_AF (Ba ua Bb ub ε1 e1 ε2 e2 C τ : ℝ) :
    FF γ Ba ua Bb ub ε1 e1 ε2 e2 C τ = e1 * AF γ Ba ua Bb ub ε1 e1 ε2 e2 C τ + (xq γ Bb ε2 e2 * aa γ Bb ub C τ - fC γ C τ * xq γ Bb ε2 e2) := by
  unfold FF AF xq; ring

theorem FF_symm (Ba ua Bb ub ε1 e1 ε2 e2 C τ : ℝ) : FF γ Ba ua Bb ub ε1 e1 ε2 e2 C τ = FF γ Bb ub Ba ua ε2 e2 ε1 e1 C τ := by unfold FF; ring

theorem FF_S0 (Ba ua Bb ub ε e C τ : ℝ) : FF γ Ba ua Bb ub ε e ε e C τ = e * S0 γ Ba ua Bb ub ε e C τ := by unfold FF S0 xq; ring

abbrev E4 := ℝ × ℝ × ℝ × ℝ

/-- `FF` in the coordinates `(y, ua, ub, C, τ), (ε1, e1, ε2, e2)`. -/
noncomputable def G2 (γ : ℝ) (p : E5 × E4) : ℝ :=
  FF γ (1 / 2 - p.1.2.2.2.1 / 2 + p.1.1) p.1.2.1 (1 / 2 - p.1.2.2.2.1 / 2 - p.1.1) p.1.2.2.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 p.1.2.2.2.1 p.1.2.2.2.2

noncomputable def A2 (γ : ℝ) (p : E5 × E4) : ℝ :=
  AF γ (1 / 2 - p.1.2.2.2.1 / 2 + p.1.1) p.1.2.1 (1 / 2 - p.1.2.2.2.1 / 2 - p.1.1) p.1.2.2.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 p.1.2.2.2.1 p.1.2.2.2.2

noncomputable def a5 : E5 := (0, cc, cc, 0, 0)

theorem both_cd : ContDiffAt ℝ 2 (G2 γ) (a5, (0 : E4)) ∧ ContDiffAt ℝ 2 (A2 γ) (a5, (0 : E4)) := by
  have h1 := cc_half; have h2 := cc_lt
  have c1 : ContDiffAt ℝ 2 (fun p : E5 × E4 => 1 / 2 - p.1.2.2.2.1 / 2 + p.1.1) (a5, 0) := by fun_prop
  have c2 : ContDiffAt ℝ 2 (fun p : E5 × E4 => 1 / 2 - p.1.2.2.2.1 / 2 - p.1.1) (a5, 0) := by fun_prop
  have c3 : ContDiffAt ℝ 2 (fun p : E5 × E4 => p.1.2.1) (a5, 0) := by fun_prop
  have c4 : ContDiffAt ℝ 2 (fun p : E5 × E4 => p.1.2.2.1) (a5, 0) := by fun_prop
  have c5 : ContDiffAt ℝ 2 (fun p : E5 × E4 => p.2.1) (a5, 0) := by fun_prop
  have c6 : ContDiffAt ℝ 2 (fun p : E5 × E4 => p.2.2.1) (a5, 0) := by fun_prop
  have c5' : ContDiffAt ℝ 2 (fun p : E5 × E4 => p.2.2.2.1) (a5, 0) := by fun_prop
  have c6' : ContDiffAt ℝ 2 (fun p : E5 × E4 => p.2.2.2.2) (a5, 0) := by fun_prop
  have c7 : ContDiffAt ℝ 2 (fun p : E5 × E4 => p.1.2.2.2.1) (a5, 0) := by fun_prop
  have c8 : ContDiffAt ℝ 2 (fun p : E5 × E4 => p.1.2.2.2.2) (a5, 0) := by fun_prop
  have pa := pr_cd (γ := γ) c1 c5 c6 (by simp [a5]) (by simp)
  have pb := pr_cd (γ := γ) c2 c5' c6' (by simp [a5]) (by simp)
  have aa1 := aa_cd (γ := γ) c1 c3 c7 c8 (by simp [a5]) (by simp only [a5]; norm_num; linarith) (by simp only [a5]; norm_num; linarith) (by simp [a5]) (by simp [a5])
  have ab := aa_cd (γ := γ) c2 c4 c7 c8 (by simp [a5]) (by simp only [a5]; norm_num; linarith) (by simp only [a5]; norm_num; linarith) (by simp [a5]) (by simp [a5])
  have f := fC_cd (γ := γ) c7 c8 (by simp [a5]) (by simp [a5])
  have x := c6.mul pa
  have z := c6'.mul pb
  constructor
  · unfold G2 FF xq
    exact ((((x.mul aa1).add (z.mul ab)).sub (f.mul (x.add z))).add ((contDiffAt_const.add f).mul (x.mul z))).sub ((x.mul z).mul (aa1.add ab))
  · unfold A2 AF xq
    exact pa.mul (((aa1.sub f).add ((contDiffAt_const.add f).mul z)).sub (z.mul (aa1.add ab)))

theorem G2_zero (h : E5) : G2 γ (h, 0) = 0 := by unfold G2 FF xq; simp

theorem A2_base {y ua ub : ℝ} (h : 0 < 1 / 2 + y) (hu : 1 / 2 + y < ua) (hu' : ua < 1) :
    A2 γ ((y, ua, ub, 0, 0), 0) = (Ph γ ((1 / 2 + y) / ua) * Ph γ ua + Ph γ (1 / 2 + y)) / 2 := by
  rw [← base_val h hu hu']
  unfold A2 AF xq fC; simp

theorem nE5 (y ua ub C τ : ℝ) : ‖((y, ua, ub, C, τ) : E5)‖ = max |y| (max |ua| (max |ub| (max |C| |τ|))) := by simp [Prod.norm_def]
theorem nE4 (y ua ub C : ℝ) : ‖((y, ua, ub, C) : E4)‖ = max |y| (max |ua| (max |ub| |C|)) := by simp [Prod.norm_def]
theorem nPr (p : E5) (q : E4) : ‖((p, q) : E5 × E4)‖ = max ‖p‖ ‖q‖ := Prod.norm_def _

section
variable (h0 : 0 < γ) (h1 : γ < 1)
include h0 h1

/-- `Ph` grows at `cc`. -/
theorem Ph_der : ∃ d > 0, HasDerivAt (Ph γ) d cc := by
  have c1 := cc_half; have c2 := cc_lt; have c3 := cc_pos
  have a : HasDerivAt (fun x : ℝ => x ^ γ) (γ * cc ^ (γ - 1)) cc := hasDerivAt_rpow_const (Or.inl c3.ne')
  have b : HasDerivAt (fun x : ℝ => (1 - x) ^ γ) (γ * (1 - cc) ^ (γ - 1) * (-1)) cc := by
    have b1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) cc := by simpa using (hasDerivAt_id cc).const_sub 1
    have b2 : HasDerivAt (fun x : ℝ => x ^ γ) (γ * (1 - cc) ^ (γ - 1)) (1 - cc) := hasDerivAt_rpow_const (Or.inl (by linarith))
    exact b2.comp cc b1
  have g := gg_pos h0 h1 cc_mem
  have m : cc ^ (γ - 1) < (1 - cc) ^ (γ - 1) := rpow_lt_rpow_of_neg (by linarith) (by linarith) (by linarith)
  have e : HasDerivAt (Ph γ) (-(γ * cc ^ (γ - 1) + γ * (1 - cc) ^ (γ - 1) * (-1)) / gg γ cc ^ 2) cc := by
    have := (a.add b).inv (by simpa [gg] using g.ne')
    refine (this.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)).congr_deriv ?_
    · simp [Ph, gg]
    · simp [gg]
  refine ⟨_, ?_, e⟩
  apply div_pos _ (by positivity)
  have := mul_lt_mul_of_pos_left m h0; linarith

/-- The derivative of `A2` at the base point. -/
theorem A2_der : ∃ g > 0, ∀ s u u' : ℝ, fderiv ℝ (A2 γ) (a5, 0) ((s, u, u', 0, 0), 0) = g * s := by
  have c1 := cc_half; have c2 := cc_lt; have c3 := cc_pos
  obtain ⟨d, hd, D⟩ := Ph_der h0 h1
  have P := Ph_pos h0 h1 cc_mem
  have F : HasFDerivAt (A2 γ) (fderiv ℝ (A2 γ) (a5, 0)) (a5, 0) := ((both_cd (γ := γ)).2.differentiableAt (by norm_num)).hasFDerivAt
  have line : ∀ v : E5 × E4, HasDerivAt (fun t : ℝ => A2 γ ((a5, 0) + t • v)) (fderiv ℝ (A2 γ) (a5, 0) v) 0 := by
    intro v
    have l : HasDerivAt (fun t : ℝ => ((a5, 0) : E5 × E4) + t • v) v 0 := by simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add ((a5, 0) : E5 × E4)
    have F' : HasFDerivAt (A2 γ) (fderiv ℝ (A2 γ) (a5, 0)) (((a5, 0) : E5 × E4) + (0:ℝ) • v) := by simpa using F
    exact F'.comp_hasDerivAt 0 l
  have near : ∀ {r : ℝ}, 0 < r → ∀ᶠ t : ℝ in 𝓝 0, |t| < r := fun {r} hr => by
    have := Metric.ball_mem_nhds (0:ℝ) hr
    filter_upwards [this] with t ht; simpa [Metric.mem_ball, Real.dist_eq] using ht
  -- along the first coordinate
  have half : HasDerivAt (fun y : ℝ => Ph γ (1 / 2 + y)) 0 0 := by
    have dd : DifferentiableAt ℝ (fun y : ℝ => Ph γ (1 / 2 + y)) 0 :=
      (Ph_cd (γ := γ) (f := fun y : ℝ => 1 / 2 + y) (a := 0) (by fun_prop) (by norm_num) (by norm_num)).differentiableAt (by norm_num)
    have mn : IsLocalMin (fun y : ℝ => Ph γ (1 / 2 + y)) 0 := by
      filter_upwards [near (by norm_num : (0:ℝ) < 1 / 2)] with y hy
      have := Ph_growth h0 h1 (y := y) hy.le
      rw [add_zero, Ph_half]
      have : 0 ≤ γ * (1 - γ) / 4 * y ^ 2 := mul_nonneg (div_nonneg (mul_nonneg h0.le (by linarith)) (by norm_num)) (sq_nonneg _)
      linarith
    have := dd.hasDerivAt; rwa [mn.deriv_eq_zero] at this
  have e1 : fderiv ℝ (A2 γ) (a5, 0) ((1, 0, 0, 0, 0), 0) = (d * (1 / cc) * Ph γ cc + 0) / 2 := by
    have L := line ((1, 0, 0, 0, 0), 0)
    have i : HasDerivAt (fun y : ℝ => (1 / 2 + y) / cc) (1 / cc) 0 := ((hasDerivAt_id (0:ℝ)).const_add (1 / 2)).div_const cc
    have D' : HasDerivAt (Ph γ) d ((1 / 2 + (0:ℝ)) / cc) := by rw [add_zero, half_div]; exact D
    have R := (((D'.comp 0 i).mul_const (Ph γ cc)).add half).div_const 2
    refine (L.unique (R.congr_of_eventuallyEq ?_))
    filter_upwards [near (lt_min (by norm_num) (by linarith) : 0 < min (1 / 8) (cc - 1 / 2))] with y hy
    have m1 := min_le_left (1 / 8) (cc - 1 / 2); have m2 := min_le_right (1 / 8) (cc - 1 / 2)
    obtain ⟨y1, y2⟩ := abs_lt.1 hy
    have : ((a5, 0) : E5 × E4) + y • ((1, 0, 0, 0, 0), 0) = ((y, cc, cc, 0, 0), 0) := by simp [a5]
    rw [this, A2_base (by linarith) (by linarith) (by linarith)]; rfl
  have e2 : fderiv ℝ (A2 γ) (a5, 0) ((0, 1, 0, 0, 0), 0) = 0 := by
    have L := line ((0, 1, 0, 0, 0), 0)
    have mn : IsLocalMin (fun t : ℝ => A2 γ ((a5, 0) + t • ((0, 1, 0, 0, 0), 0))) 0 := by
      filter_upwards [near (lt_min (by norm_num) (by linarith) : 0 < min (1 / 8) (cc - 1 / 2))] with y hy
      have m1 := min_le_left (1 / 8) (cc - 1 / 2); have m2 := min_le_right (1 / 8) (cc - 1 / 2)
      obtain ⟨y1, y2⟩ := abs_lt.1 hy
      have : ∀ y : ℝ, ((a5, 0) : E5 × E4) + y • ((0, 1, 0, 0, 0), 0) = ((0, cc + y, cc, 0, 0), 0) := fun y => by simp [a5]
      rw [this, this, A2_base (by norm_num) (by linarith) (by linarith), A2_base (by norm_num) (by linarith) (by linarith)]
      simp only [add_zero, half_div]
      have cy : 0 < cc + y := by linarith
      have o := one_front h0 h1 (a := cc + y) (b := 1 / 2 / (cc + y)) ⟨by linarith, by linarith⟩ ⟨by positivity, by rw [div_le_one cy]; linarith⟩
        (by field_simp)
      have : 0 ≤ Ph γ cc ^ 2 * tt γ * (cc + y - 1 / 2 / (cc + y)) ^ 2 := mul_nonneg (mul_nonneg (sq_nonneg _) (tt_pos h0 h1).le) (sq_nonneg _)
      nlinarith
    exact L.deriv ▸ mn.deriv_eq_zero
  have e3 : fderiv ℝ (A2 γ) (a5, 0) ((0, 0, 1, 0, 0), 0) = 0 := by
    have L := line ((0, 0, 1, 0, 0), 0)
    refine L.unique ((hasDerivAt_const (0:ℝ) (A2 γ (a5, 0))).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_))
    have : ((a5, 0) : E5 × E4) + y • ((0, 0, 1, 0, 0), 0) = ((0, cc, cc + y, 0, 0), 0) := by simp [a5]
    simp only [this]
    rw [show ((a5, 0) : E5 × E4) = ((0, cc, cc, 0, 0), 0) from rfl, A2_base (by norm_num) (by linarith) (by linarith), A2_base (by norm_num) (by linarith) (by linarith)]
  refine ⟨(d * (1 / cc) * Ph γ cc + 0) / 2, by positivity, fun s u u' => ?_⟩
  have : (((s, u, u', 0, 0), 0) : E5 × E4) = s • ((1, 0, 0, 0, 0), 0) + u • ((0, 1, 0, 0, 0), 0) + u' • ((0, 0, 1, 0, 0), 0) := by simp
  rw [this, map_add, map_add, map_smul, map_smul, map_smul, e1, e2, e3]; simp; ring

end

end SR06
