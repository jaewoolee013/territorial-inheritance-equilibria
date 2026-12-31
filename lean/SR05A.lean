/- SR05A: the function `Ph u = 1/(u^γ+(1-u)^γ)`, its least value, and the inequality behind the best plan of a large ruler who has two equal
small neighbours. -/
import SR04BR
import SR04BC

open Real Set Filter Topology

namespace SR05

variable {γ u a b a' b' : ℝ}

noncomputable def gg (γ u : ℝ) : ℝ := u ^ γ + (1 - u) ^ γ
noncomputable def Ph (γ u : ℝ) : ℝ := 1 / gg γ u
/-- Half of `2^γ`. -/
noncomputable def kk (γ : ℝ) : ℝ := (2:ℝ) ^ (γ - 1)
/-- The square root of one half. -/
noncomputable def cc : ℝ := Real.sqrt (1 / 2)

theorem cc_sq : cc ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
theorem cc_pos : 0 < cc := Real.sqrt_pos.2 (by norm_num)
theorem cc_half : 1 / 2 < cc := by nlinarith [cc_sq, cc_pos]
theorem cc_lt : cc < 3 / 4 := by nlinarith [cc_sq, cc_pos]
theorem cc_mul : cc * cc = 1 / 2 := by rw [← sq, cc_sq]

theorem kk_pos : 0 < kk γ := rpow_pos_of_pos (by norm_num) _
theorem kk_lt (h1 : γ < 1) : kk γ < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
theorem kk_half (h0 : 0 < γ) : 1 / 2 < kk γ := by
  have : (2:ℝ) ^ (-1:ℝ) < kk γ := rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  rwa [rpow_neg_one, ← one_div] at this
theorem kk_eq : (2:ℝ) ^ γ = 2 * kk γ := by
  rw [kk, rpow_sub (by norm_num), rpow_one]; ring

theorem half_pow : (1 / 2 : ℝ) ^ γ = 1 / (2 * kk γ) := by
  rw [← kk_eq, div_rpow (by norm_num) (by norm_num), one_rpow]

section
variable (h0 : 0 < γ) (h1 : γ < 1)

theorem gg_symm : gg γ (1 - u) = gg γ u := by unfold gg; rw [sub_sub_cancel, add_comm]
theorem Ph_symm : Ph γ (1 - u) = Ph γ u := by unfold Ph; rw [gg_symm]

include h0 in
theorem gg_zero : gg γ 0 = 1 := by simp [gg, zero_rpow h0.ne']
include h0 in
theorem gg_one : gg γ 1 = 1 := by simp [gg, zero_rpow h0.ne']
include h0 in
theorem Ph_zero : Ph γ 0 = 1 := by simp [Ph, gg_zero h0]
include h0 in
theorem Ph_one : Ph γ 1 = 1 := by simp [Ph, gg_one h0]

include h0 h1 in
theorem gg_ge (hu : u ∈ Icc (0:ℝ) 1) : 1 ≤ gg γ u := by
  have e : ∀ x ∈ Icc (0:ℝ) 1, x ≤ x ^ γ := fun x hx => by
    rcases hx.1.eq_or_lt with rfl | h
    · rw [zero_rpow h0.ne']
    · simpa using rpow_le_rpow_of_exponent_ge h hx.2 h1.le
  have := e u hu; have := e (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
  unfold gg; linarith

include h0 h1 in
theorem gg_pos (hu : u ∈ Icc (0:ℝ) 1) : 0 < gg γ u := by linarith [gg_ge h0 h1 hu]

include h0 h1 in
theorem Ph_pos (hu : u ∈ Icc (0:ℝ) 1) : 0 < Ph γ u := one_div_pos.2 (gg_pos h0 h1 hu)

include h0 h1 in
theorem Ph_le (hu : u ∈ Icc (0:ℝ) 1) : Ph γ u ≤ 1 := by
  unfold Ph; rw [div_le_one (gg_pos h0 h1 hu)]; exact gg_ge h0 h1 hu

theorem gg_half : gg γ (1 / 2) = 1 / kk γ := by
  have : (1:ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [gg, this, half_pow]
  have := kk_pos (γ := γ); field_simp; norm_num
theorem Ph_half : Ph γ (1 / 2) = kk γ := by rw [Ph, gg_half, one_div_one_div]

include h0 h1 in
/-- Strict concavity gives the least value of `Ph`. -/
theorem gg_lt (hu : u ∈ Icc (0:ℝ) 1) (hn : u ≠ 1 / 2) : gg γ u < 1 / kk γ := by
  have t1 := SR04.pow_tan h0 h1 (x := 1 / 2) (y := u) (by norm_num) hu.1 hn
  have t2 := SR04.pow_tan h0 h1 (x := 1 / 2) (y := 1 - u) (by norm_num) (by linarith [hu.2]) (by intro e; apply hn; linarith)
  have t3 : u ^ γ + (1 - u) ^ γ < 2 * (1 / 2 : ℝ) ^ γ := by nlinarith
  rw [half_pow] at t3
  have : 1 / kk γ = 2 * (1 / (2 * kk γ)) := by have := kk_pos (γ := γ); field_simp
  rw [this]; unfold gg; linarith

include h0 h1 in
theorem Ph_lt (hu : u ∈ Icc (0:ℝ) 1) (hn : u ≠ 1 / 2) : kk γ < Ph γ u := by
  have := gg_lt h0 h1 hu hn
  unfold Ph
  rw [lt_div_iff₀ (gg_pos h0 h1 hu)]
  rwa [lt_div_iff₀ kk_pos, mul_comm] at this

include h0 h1 in
theorem Ph_ge (hu : u ∈ Icc (0:ℝ) 1) : kk γ ≤ Ph γ u := by
  by_cases h : u = 1 / 2
  · rw [h, Ph_half]
  · exact (Ph_lt h0 h1 hu h).le

include h0 in
theorem gg_cont : Continuous (gg γ) :=
  (continuous_id.rpow_const fun _ => Or.inr h0.le).add ((continuous_const.sub continuous_id).rpow_const fun _ => Or.inr h0.le)

include h0 h1 in
theorem Ph_cont (hu : u ∈ Icc (0:ℝ) 1) : ContinuousAt (Ph γ) u :=
  continuousAt_const.div (gg_cont h0).continuousAt (gg_pos h0 h1 hu).ne'

/-! ### The tangent at `cc` -/

noncomputable def g1 (γ u : ℝ) : ℝ := γ * (u ^ (γ - 1) - (1 - u) ^ (γ - 1))

theorem gg_deriv (h : 0 < u) (h' : u < 1) : HasDerivAt (gg γ) (g1 γ u) u := by
  have a1 : HasDerivAt (fun x : ℝ => x ^ γ) (γ * u ^ (γ - 1)) u := hasDerivAt_rpow_const (Or.inl h.ne')
  have a2 : HasDerivAt (fun x : ℝ => (1 - x) ^ γ) (-1 * γ * (1 - u) ^ (γ - 1)) u :=
    ((hasDerivAt_id u).const_sub 1).rpow_const (Or.inl (by simp; linarith))
  have := a1.add a2
  refine this.congr_deriv ?_
  unfold g1; ring

/-- `g1/(u gg)`, decreasing on `[1/2,1)`. -/
noncomputable def mm (γ u : ℝ) : ℝ := g1 γ u / (u * gg γ u)

include h0 h1 in
theorem mm_anti : StrictAntiOn (mm γ) (Ico (1 / 2) 1) := by
  have d1 : ∀ u ∈ Ico (1 / 2 : ℝ) 1, HasDerivAt (g1 γ) (γ * ((γ - 1) * u ^ (γ - 2) + (γ - 1) * (1 - u) ^ (γ - 2))) u := fun u hu => by
    have p : 0 < u := by linarith [hu.1]
    have q : 0 < 1 - u := by linarith [hu.2]
    have a1 : HasDerivAt (fun x : ℝ => x ^ (γ - 1)) ((γ - 1) * u ^ (γ - 1 - 1)) u := hasDerivAt_rpow_const (Or.inl p.ne')
    have a2 : HasDerivAt (fun x : ℝ => (1 - x) ^ (γ - 1)) (-1 * (γ - 1) * (1 - u) ^ (γ - 1 - 1)) u :=
      ((hasDerivAt_id u).const_sub 1).rpow_const (Or.inl (by simpa using q.ne'))
    refine ((a1.sub a2).const_mul γ).congr_deriv ?_
    rw [show γ - 1 - 1 = γ - 2 by ring]; ring
  have dd : ∀ u ∈ Ico (1 / 2 : ℝ) 1, HasDerivAt (mm γ) ((γ * ((γ - 1) * u ^ (γ - 2) + (γ - 1) * (1 - u) ^ (γ - 2)) * (u * gg γ u) -
      g1 γ u * (1 * gg γ u + u * g1 γ u)) / (u * gg γ u) ^ 2) u := fun u hu => by
    have p : 0 < u := by linarith [hu.1]
    have g := gg_pos h0 h1 (u := u) ⟨p.le, hu.2.le⟩
    exact (d1 u hu).div ((hasDerivAt_id u).mul (gg_deriv p hu.2)) (mul_pos p g).ne'
  refine strictAntiOn_of_deriv_neg (convex_Ico _ _) (fun u hu => (dd u hu).continuousAt.continuousWithinAt) fun u hu => ?_
  rw [interior_Ico] at hu
  have hu' : u ∈ Ico (1 / 2 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
  rw [(dd u hu').deriv]
  have p : 0 < u := by linarith [hu.1]
  have q : 0 < 1 - u := by linarith [hu.2]
  have g := gg_pos h0 h1 (u := u) ⟨p.le, hu.2.le⟩
  apply div_neg_of_neg_of_pos _ (by positivity)
  -- the mean value theorem for `x^(γ-1)`
  have mv : (1 - u) ^ (γ - 1) - u ^ (γ - 1) ≤ (1 - γ) * (1 - u) ^ (γ - 2) * u := by
    have lt : 1 - u < u := by linarith [hu.1]
    obtain ⟨x, hx, e⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ (γ - 1)) (fun x => (γ - 1) * x ^ (γ - 1 - 1)) lt
      (fun x hx => (Real.continuousAt_rpow_const x (γ - 1) (Or.inl (lt_of_lt_of_le q hx.1).ne')).continuousWithinAt)
      (fun x hx => hasDerivAt_rpow_const (Or.inl (by linarith [hx.1] : (0:ℝ) < x).ne'))
    have x0 : 0 < x := by linarith [hx.1]
    rw [eq_div_iff (by linarith)] at e
    have m : x ^ (γ - 1 - 1) ≤ (1 - u) ^ (γ - 2) := by
      rw [show γ - 1 - 1 = γ - 2 by ring]; exact rpow_le_rpow_of_nonpos q hx.1.le (by linarith)
    have n := (rpow_pos_of_pos q (γ - 2)).le
    have n' := (rpow_pos_of_pos x0 (γ - 1 - 1)).le
    calc (1 - u) ^ (γ - 1) - u ^ (γ - 1) = (1 - γ) * x ^ (γ - 1 - 1) * (u - (1 - u)) := by linarith
      _ ≤ (1 - γ) * (1 - u) ^ (γ - 2) * u := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left m (by linarith)) (by linarith) (by linarith) (mul_nonneg (by linarith) n)
  have g1n : -g1 γ u ≤ γ * (1 - γ) * (1 - u) ^ (γ - 2) * u := by unfold g1; nlinarith
  have up : 0 < u ^ (γ - 2) := rpow_pos_of_pos p _
  have e1 : 0 < γ * (1 - γ) * u ^ (γ - 2) * u * gg γ u := by have : 0 < 1 - γ := by linarith
                                                             positivity
  have e2 := mul_le_mul_of_nonneg_right g1n g.le
  nlinarith [mul_nonneg p.le (sq_nonneg (g1 γ u))]

/-- The slope of the tangent. -/
noncomputable def tt (γ : ℝ) : ℝ := -mm γ cc / 2

include h0 h1 in
theorem tt_pos : 0 < tt γ := by
  have := mm_anti h0 h1 (a := 1 / 2) (b := cc) ⟨le_rfl, by norm_num⟩ ⟨cc_half.le, by linarith [cc_lt]⟩ cc_half
  have e : mm γ (1 / 2) = 0 := by unfold mm g1; norm_num
  unfold tt; linarith

/-- `log gg + tt u²` is largest at `cc`. -/
noncomputable def HH (γ u : ℝ) : ℝ := Real.log (gg γ u) + tt γ * u ^ 2

include h0 h1 in
theorem HH_deriv (h : 0 < u) (h' : u < 1) : HasDerivAt (HH γ) (g1 γ u / gg γ u + 2 * tt γ * u) u := by
  have g := gg_pos h0 h1 (u := u) ⟨h.le, h'.le⟩
  refine (((gg_deriv h h').log g.ne').add ((hasDerivAt_pow 2 u).const_mul (tt γ))).congr_deriv ?_
  push_cast; ring

include h0 h1 in
theorem HH_cont : ContinuousOn (HH γ) (Icc 0 1) := fun u hu =>
  (((gg_cont h0).continuousAt.log (gg_pos h0 h1 hu).ne').add (continuousAt_const.mul (continuousAt_id.pow 2))).continuousWithinAt

include h0 h1 in
theorem HH_up : StrictMonoOn (HH γ) (Icc 0 cc) := by
  have cl := cc_lt; have ch := cc_half
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ((HH_cont h0 h1).mono (Icc_subset_Icc le_rfl (by linarith))) fun u hu => ?_
  rw [interior_Icc] at hu
  have u1 : u < 1 := by linarith [hu.2]
  have g := gg_pos h0 h1 (u := u) ⟨hu.1.le, u1.le⟩
  have t := tt_pos h0 h1
  rw [(HH_deriv h0 h1 hu.1 u1).deriv]
  rcases le_or_gt u (1 / 2) with h | h
  · have : 0 ≤ g1 γ u := by
      unfold g1
      have := rpow_le_rpow_of_nonpos hu.1 (by linarith : u ≤ 1 - u) (by linarith : γ - 1 ≤ 0)
      exact mul_nonneg h0.le (by linarith)
    have := div_nonneg this g.le
    have := mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) t) hu.1
    linarith
  · have m := mm_anti h0 h1 ⟨h.le, u1⟩ ⟨ch.le, by linarith⟩ hu.2
    have e : g1 γ u / gg γ u = u * mm γ u := by unfold mm; have := hu.1.ne'; field_simp
    rw [e]
    have : 2 * tt γ = -mm γ cc := by unfold tt; ring
    rw [this]
    nlinarith [hu.1]

include h0 h1 in
theorem HH_dn : StrictAntiOn (HH γ) (Icc cc 1) := by
  have cl := cc_lt; have ch := cc_half
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ((HH_cont h0 h1).mono (Icc_subset_Icc (by linarith) le_rfl)) fun u hu => ?_
  rw [interior_Icc] at hu
  have u0 : 0 < u := by linarith [hu.1]
  have g := gg_pos h0 h1 (u := u) ⟨u0.le, hu.2.le⟩
  rw [(HH_deriv h0 h1 u0 hu.2).deriv]
  have m := mm_anti h0 h1 ⟨ch.le, by linarith⟩ ⟨by linarith [hu.1], hu.2⟩ hu.1
  have e : g1 γ u / gg γ u = u * mm γ u := by unfold mm; have := u0.ne'; field_simp
  rw [e]
  have : 2 * tt γ = -mm γ cc := by unfold tt; ring
  rw [this]
  nlinarith

include h0 h1 in
theorem HH_lt (hu : u ∈ Icc (0:ℝ) 1) (hn : u ≠ cc) : HH γ u < HH γ cc := by
  have cl := cc_lt; have ch := cc_half
  rcases lt_or_gt_of_ne hn with h | h
  · exact HH_up h0 h1 ⟨hu.1, h.le⟩ ⟨by linarith, le_rfl⟩ h
  · exact HH_dn h0 h1 ⟨le_rfl, by linarith⟩ ⟨h.le, hu.2⟩ h

include h0 h1 in
theorem HH_le (hu : u ∈ Icc (0:ℝ) 1) : HH γ u ≤ HH γ cc := by
  by_cases h : u = cc
  · rw [h]
  · exact (HH_lt h0 h1 hu h).le

theorem cc_mem : cc ∈ Icc (0:ℝ) 1 := ⟨cc_pos.le, by linarith [cc_lt]⟩

include h0 h1 in
/-- `Ph` lies above its tangent, in the exponential form. -/
theorem Ph_tan (hu : u ∈ Icc (0:ℝ) 1) : Ph γ cc * Real.exp (tt γ * (u ^ 2 - 1 / 2)) ≤ Ph γ u := by
  have g := gg_pos h0 h1 hu
  have gc := gg_pos h0 h1 cc_mem
  have h := HH_le h0 h1 hu
  unfold HH at h
  rw [cc_sq] at h
  have : Real.log (gg γ u) ≤ Real.log (gg γ cc) + -(tt γ * (u ^ 2 - 1 / 2)) := by linarith
  have h2 := Real.exp_le_exp.2 this
  rw [Real.exp_log g, Real.exp_add, Real.exp_log gc, Real.exp_neg] at h2
  unfold Ph
  have e := Real.exp_pos (tt γ * (u ^ 2 - 1 / 2))
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ gc g, one_mul]
  calc _ ≤ Real.exp (tt γ * (u ^ 2 - 1 / 2)) * (gg γ cc * (Real.exp (tt γ * (u ^ 2 - 1 / 2)))⁻¹) := mul_le_mul_of_nonneg_left h2 e.le
    _ = gg γ cc := by field_simp

include h0 h1 in
/-- **The second inequality, with its rest.** -/
theorem two_fronts (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) (ha' : a' ∈ Icc (0:ℝ) 1) (hb' : b' ∈ Icc (0:ℝ) 1) (h : a * b + a' * b' = 1) :
    2 * Ph γ cc ^ 2 + Ph γ cc ^ 2 * tt γ * ((a - b) ^ 2 + (a' - b') ^ 2) ≤ Ph γ a * Ph γ b + Ph γ a' * Ph γ b' := by
  have P := Ph_pos h0 h1 cc_mem
  have key : ∀ {a b : ℝ}, a ∈ Icc (0:ℝ) 1 → b ∈ Icc (0:ℝ) 1 → Ph γ cc ^ 2 * (1 + tt γ * (a ^ 2 + b ^ 2 - 1)) ≤ Ph γ a * Ph γ b := fun {a b} ha hb => by
    have h1' := mul_le_mul (Ph_tan h0 h1 ha) (Ph_tan h0 h1 hb) (by positivity) (Ph_pos h0 h1 ha).le
    refine le_trans ?_ h1'
    have : Ph γ cc * Real.exp (tt γ * (a ^ 2 - 1 / 2)) * (Ph γ cc * Real.exp (tt γ * (b ^ 2 - 1 / 2))) =
        Ph γ cc ^ 2 * Real.exp (tt γ * (a ^ 2 + b ^ 2 - 1)) := by
      rw [show tt γ * (a ^ 2 + b ^ 2 - 1) = tt γ * (a ^ 2 - 1 / 2) + tt γ * (b ^ 2 - 1 / 2) by ring, Real.exp_add]; ring
    rw [this]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    linarith [Real.add_one_le_exp (tt γ * (a ^ 2 + b ^ 2 - 1))]
  have k1 := key ha hb; have k2 := key ha' hb'
  have e : Ph γ cc ^ 2 * (1 + tt γ * (a ^ 2 + b ^ 2 - 1)) + Ph γ cc ^ 2 * (1 + tt γ * (a' ^ 2 + b' ^ 2 - 1)) =
      2 * Ph γ cc ^ 2 + Ph γ cc ^ 2 * tt γ * ((a - b) ^ 2 + (a' - b') ^ 2) + 2 * Ph γ cc ^ 2 * tt γ * (a * b + a' * b' - 1) := by ring
  rw [h] at e; linarith

include h0 h1 in
/-- One front alone: only the two equal factors give the least value. -/
theorem one_front (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) (h : a * b = 1 / 2) :
    Ph γ cc ^ 2 + Ph γ cc ^ 2 * tt γ * (a - b) ^ 2 ≤ Ph γ a * Ph γ b := by
  have := two_fronts h0 h1 ha hb cc_mem cc_mem (by rw [h, cc_mul]; norm_num)
  rw [sub_self] at this; nlinarith

/-! ### The number `kk - Ph cc ^2` -/

noncomputable def b0 (γ : ℝ) : ℝ := kk γ - Ph γ cc ^ 2

include h0 h1 in
theorem b0_big : 2 / 3 * kk γ * (1 - kk γ) < b0 γ := by
  set q := Real.sqrt 2 with hq
  have q2 : q ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have q0 : 0 < q := Real.sqrt_pos.2 (by norm_num)
  have q1 : 1.414 < q := by nlinarith
  have q3 : q < 1.415 := by nlinarith
  set s := q - 1 with hs
  have s0 : 0 < s := by linarith
  have ce : cc = q / 2 := by
    have : cc ^ 2 = (q / 2) ^ 2 := by rw [cc_sq, div_pow, q2]; norm_num
    exact (pow_left_inj₀ cc_pos.le (by positivity) (by norm_num)).1 this
  have ce' : 1 - cc = cc * s := by rw [ce, hs]; nlinarith
  -- `gg cc = cc^γ (1+s^γ)`
  have k0 := kk_pos (γ := γ)
  have G : gg γ cc ^ 2 = (1 + s ^ γ) ^ 2 / (2 * kk γ) := by
    rw [gg, ce', mul_rpow cc_pos.le s0.le]
    have : (cc ^ γ) ^ 2 = 1 / (2 * kk γ) := by
      rw [← half_pow, ← rpow_natCast (cc ^ γ) 2, ← rpow_mul cc_pos.le, mul_comm, rpow_mul cc_pos.le, rpow_natCast, cc_sq]
    calc (cc ^ γ + cc ^ γ * s ^ γ) ^ 2 = (cc ^ γ) ^ 2 * (1 + s ^ γ) ^ 2 := by ring
      _ = _ := by rw [this]; ring
  -- tangents at `γ = 1`
  have tang : ∀ x : ℝ, 0 < x → x * (1 + (γ - 1) * Real.log x) ≤ x ^ γ := fun x hx => by
    have : x ^ γ = x * Real.exp ((γ - 1) * Real.log x) := by
      rw [show γ = 1 + (γ - 1) by ring, rpow_add hx, rpow_one, rpow_def_of_pos hx, show 1 + (γ - 1) - 1 = γ - 1 by ring, mul_comm (Real.log x)]
    rw [this]; exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ((γ - 1) * Real.log x)]) hx.le
  have two : (2:ℝ) ^ γ = 2 * kk γ := kk_eq
  have ss : s ^ 2 = 1 - 2 * s := by rw [hs]; nlinarith
  have F : (1 + s ^ γ) ^ 2 * (1 + 2 * kk γ) = 1 + 2 ^ γ + 2 * s ^ γ + 2 * (2 * s) ^ γ + (s ^ 2) ^ γ + (2 * s ^ 2) ^ γ := by
    rw [mul_rpow (by norm_num) s0.le, mul_rpow (by norm_num) (sq_nonneg s), ← two, ← rpow_natCast s 2, ← rpow_mul s0.le, mul_comm ((2:ℕ):ℝ) γ, rpow_mul s0.le, rpow_natCast]
    ring
  have t1 := tang 2 (by norm_num); have t2 := tang s s0; have t3 := tang (2 * s) (by positivity); have t4 := tang (s ^ 2) (by positivity)
  have t5 := tang (2 * s ^ 2) (by positivity)
  rw [Real.log_mul (by norm_num) s0.ne'] at t3
  rw [Real.log_pow] at t4
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at t5
  push_cast at t4 t5
  have L2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- `log s < -(5/4) log 2`
  have Ls : 4 * Real.log s < -(5 * Real.log 2) := by
    have a1 : s ^ 4 * 2 ^ 5 < 1 := by
      have : s ^ 4 = (1 - 2 * s) ^ 2 := by rw [← ss]; ring
      rw [this]; nlinarith
    have := Real.log_lt_log (by positivity) a1
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow, Real.log_pow, Real.log_one] at this
    push_cast at this; linarith
  have big : 6 < (1 + s ^ γ) ^ 2 * (1 + 2 * kk γ) := by
    rw [F]
    have sum : 1 + 2 * (1 + (γ - 1) * Real.log 2) + 2 * (s * (1 + (γ - 1) * Real.log s)) + 2 * (2 * s * (1 + (γ - 1) * (Real.log 2 + Real.log s))) +
        s ^ 2 * (1 + (γ - 1) * (2 * Real.log s)) + 2 * s ^ 2 * (1 + (γ - 1) * (Real.log 2 + 2 * Real.log s)) =
        6 + (γ - 1) * (4 * Real.log 2 + 6 * (1 - s) * Real.log s) := by
      rw [ss]; ring
    have n : 4 * Real.log 2 + 6 * (1 - s) * Real.log s < 0 := by
      have : 6 * (1 - s) * Real.log s ≤ 6 * (1 - s) * (-(5 / 4 * Real.log 2)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith
    have := mul_pos_of_neg_of_neg (by linarith : γ - 1 < 0) n
    linarith
  have gp := gg_pos h0 h1 cc_mem
  have : Ph γ cc ^ 2 = 2 * kk γ / (1 + s ^ γ) ^ 2 := by
    rw [Ph, div_pow, G, one_pow, one_div_div]
  have sp : 0 < (1 + s ^ γ) ^ 2 := by have := rpow_pos_of_pos s0 γ; positivity
  unfold b0
  rw [this]
  have : 2 * kk γ / (1 + s ^ γ) ^ 2 < kk γ * (1 + 2 * kk γ) / 3 := by
    rw [div_lt_div_iff₀ sp (by norm_num)]; nlinarith
  linarith

include h0 h1 in
theorem b0_pos : 0 < b0 γ := by
  have := b0_big h0 h1; have := kk_pos (γ := γ); have := kk_lt h1
  nlinarith [mul_pos (kk_pos (γ := γ)) (sub_pos.2 (kk_lt h1))]

include h0 h1 in
theorem Phc_gt : kk γ < Ph γ cc := Ph_lt h0 h1 cc_mem (by linarith [cc_half] : (1 / 2 : ℝ) < cc).ne'

include h0 h1 in
theorem Phc_lt : Ph γ cc ^ 2 < kk γ := by have := b0_pos h0 h1; unfold b0 at this; linarith

end

end SR05
