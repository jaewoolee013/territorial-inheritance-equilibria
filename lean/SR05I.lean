/- SR05I: a dust ruler between two nearly equal halves. -/
import SR05H
import SR05F

open Set Real Filter Topology

namespace SR05

open SR01 (tullock)

variable {γ : ℝ}

/-- The payoff of the dust ruler `C` between `1/2-C/2+y` and `1/2-C/2-y` when he divides at `ξ`, divided by `τ = C^γ`. -/
noncomputable def Nn (P : ℝ → ℝ) (γ ξ y C τ : ℝ) : ℝ :=
  P (1 / 2 - C / 2 + y + ξ * C) * ((1 / 2 - C / 2 + y + ξ * C) ^ γ * ξ ^ γ / (ξ ^ γ * τ + (1 / 2 - C / 2 + y) ^ γ) +
    (1 - (1 / 2 - C / 2 + y + ξ * C)) ^ γ * (1 - ξ) ^ γ / ((1 - ξ) ^ γ * τ + (1 / 2 - C / 2 - y) ^ γ))

theorem Nn_symm (h : ∀ u, Ph γ (1 - u) = Ph γ u) (ξ y C τ : ℝ) : Nn (Ph γ) γ (1 - ξ) (-y) C τ = Nn (Ph γ) γ ξ y C τ := by
  unfold Nn
  rw [show 1 / 2 - C / 2 + -y + (1 - ξ) * C = 1 - (1 / 2 - C / 2 + y + ξ * C) by ring, h, sub_sub_cancel, sub_sub_cancel, ← sub_eq_add_neg, sub_neg_eq_add]
  ring

section
variable (h0 : 0 < γ) (h1 : γ < 1)

theorem Nn_half (C τ : ℝ) (hC : C < 1) (hτ : 0 ≤ τ) : Nn (Ph γ) γ (1 / 2) 0 C τ = 1 / (τ + (1 - C) ^ γ) := by
  unfold Nn
  rw [show 1 / 2 - C / 2 + 0 + 1 / 2 * C = (1:ℝ) / 2 by ring, show (1:ℝ) - 1 / 2 = 1 / 2 by norm_num, Ph_half, show 1 / 2 - C / 2 + 0 = 1 / 2 * (1 - C) by ring,
    show 1 / 2 - C / 2 - 0 = 1 / 2 * (1 - C) by ring, mul_rpow (by norm_num) (by linarith)]
  have p := rpow_pos_of_pos (by linarith : 0 < 1 - C) γ
  rw [half_pow]
  have k := kk_pos (γ := γ)
  field_simp; ring

/-- The payoff in the game. -/
theorem Nn_GG (h0 : 0 < γ) (h1 : γ < 1) {ξ y C : ℝ} (hC : 0 < C) (hx : ξ ∈ Icc (0:ℝ) 1) (ha : 0 < 1 / 2 - C / 2 + y) (hb : 0 < 1 / 2 - C / 2 - y) :
    SR04.GG (tullock γ) C (1 / 2 - C / 2 + y) (1 / 2 - C / 2 - y) (ξ * C) = C ^ γ * Nn (Ph γ) γ ξ y C (C ^ γ) := by
  set u := 1 / 2 - C / 2 + y + ξ * C with hu
  have x0 : 0 ≤ ξ * C := mul_nonneg hx.1 hC.le
  have x1 : ξ * C ≤ C := mul_le_of_le_one_left hC.le hx.2
  have u0 : 0 < u := by linarith
  have u1 : 0 < 1 - u := by linarith
  have mu : u ∈ Icc (0:ℝ) 1 := ⟨u0.le, by linarith⟩
  rw [GG_lo h0 (by ring) ha hb x0 x1, ← hu]
  have g := gg_pos h0 h1 mu
  have p1 := rpow_pos_of_pos ha γ; have p2 := rpow_pos_of_pos hb γ; have p3 := rpow_pos_of_pos u0 γ; have p4 := rpow_pos_of_pos u1 γ; have p5 := rpow_pos_of_pos hC γ
  have q1 := rpow_nonneg hx.1 γ; have q2 := rpow_nonneg (by linarith [hx.2] : 0 ≤ 1 - ξ) γ
  have L : ∀ {B v ζ : ℝ}, 0 < B → 0 < v → 0 ≤ ζ → v = B + ζ * C → lo γ B v = v ^ γ * B ^ γ / (ζ ^ γ * C ^ γ + B ^ γ) * Ph γ v := by
    intro B v ζ hB hv hz e
    have a1 := rpow_pos_of_pos hB γ; have a2 := rpow_pos_of_pos hv γ; have a3 := rpow_nonneg hz γ
    have : Ph γ (B / v) = v ^ γ / (ζ ^ γ * C ^ γ + B ^ γ) := by
      unfold Ph gg
      rw [show 1 - B / v = ζ * C / v by rw [e]; rw [e] at hv; field_simp; ring, div_rpow hB.le hv.le, div_rpow (mul_nonneg hz hC.le) hv.le, mul_rpow hz hC.le]
      have : 0 < ζ ^ γ * C ^ γ + B ^ γ := by positivity
      field_simp; ring
    unfold lo; rw [this]; ring
  rw [L ha u0 hx.1 hu, L hb u1 (by linarith [hx.2] : 0 ≤ 1 - ξ) (by rw [hu]; ring), Ph_symm]
  have one : Ph γ u * (u ^ γ + (1 - u) ^ γ) = 1 := by
    have : u ^ γ + (1 - u) ^ γ = gg γ u := rfl
    rw [this, Ph]; field_simp
  unfold Nn
  rw [← hu]
  have d1 : 0 < ξ ^ γ * C ^ γ + (1 / 2 - C / 2 + y) ^ γ := by positivity
  have d2 : 0 < (1 - ξ) ^ γ * C ^ γ + (1 / 2 - C / 2 - y) ^ γ := by positivity
  have gen : ∀ U A X T : ℝ, 0 < X * T + A → U * A / (X * T + A) = U - T * (U * X / (X * T + A)) := fun U A X T h => by field_simp; ring
  rw [gen _ _ _ _ d1, gen _ _ _ _ d2]
  linear_combination (-1 : ℝ) * one

include h0 h1 in
theorem Nn_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ => Nn (Pc γ) γ p.1 p.2.1 p.2.2.1 p.2.2.2)
    {p | (0 ≤ p.1 ∧ p.1 ≤ 1) ∧ (-(1 / 8) ≤ p.2.1 ∧ p.2.1 ≤ 1 / 8) ∧ (0 ≤ p.2.2.1 ∧ p.2.2.1 ≤ 1 / 8) ∧ 0 ≤ p.2.2.2 ∧ p.2.2.2 ≤ 1} := by
  have hP := Pc_cont h0
  have cp : Continuous fun t : ℝ => t ^ γ := continuous_rpow_const h0.le
  unfold Nn
  refine (hP.comp (by fun_prop)).continuousOn.mul (ContinuousOn.add ?_ ?_)
  · refine ContinuousOn.div ((cp.comp (by fun_prop)).mul (cp.comp (by fun_prop))).continuousOn (((cp.comp (by fun_prop)).mul (by fun_prop)).add (cp.comp (by fun_prop))).continuousOn ?_
    rintro ⟨ξ, y, C, τ⟩ ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, d1, d2⟩
    simp only at *
    exact (add_pos_of_nonneg_of_pos (mul_nonneg (rpow_nonneg a1 γ) d1) (rpow_pos_of_pos (by linarith : 0 < 1 / 2 - C / 2 + y) γ)).ne'
  · refine ContinuousOn.div ((cp.comp (by fun_prop)).mul (cp.comp (by fun_prop))).continuousOn (((cp.comp (by fun_prop)).mul (by fun_prop)).add (cp.comp (by fun_prop))).continuousOn ?_
    rintro ⟨ξ, y, C, τ⟩ ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, d1, d2⟩
    simp only at *
    exact (add_pos_of_nonneg_of_pos (mul_nonneg (rpow_nonneg (by linarith : 0 ≤ 1 - ξ) γ) d1) (rpow_pos_of_pos (by linarith : 0 < 1 / 2 - C / 2 - y) γ)).ne'

theorem Nn_cd : ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ × ℝ => -Nn (Ph γ) γ p.1 p.2.1 p.2.2.1 p.2.2.2) (1 / 2, 0, 0, 0) := by
  have c1 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ × ℝ => 1 / 2 - p.2.2.1 / 2 + p.2.1 + p.1 * p.2.2.1) (1 / 2, 0, 0, 0) := by fun_prop
  have c2 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ × ℝ => 1 - (1 / 2 - p.2.2.1 / 2 + p.2.1 + p.1 * p.2.2.1)) (1 / 2, 0, 0, 0) := by fun_prop
  have c3 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ × ℝ => p.1) (1 / 2, 0, 0, 0) := by fun_prop
  have c4 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ × ℝ => 1 - p.1) (1 / 2, 0, 0, 0) := by fun_prop
  have c5 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ × ℝ => 1 / 2 - p.2.2.1 / 2 + p.2.1) (1 / 2, 0, 0, 0) := by fun_prop
  have c6 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ × ℝ => 1 / 2 - p.2.2.1 / 2 - p.2.1) (1 / 2, 0, 0, 0) := by fun_prop
  have c7 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.2) (1 / 2, 0, 0, 0) := by fun_prop
  have P := Ph_cd (γ := γ) c1 (by norm_num) (by norm_num)
  have h : (0:ℝ) < (1 / 2) ^ γ := by positivity
  have q1 := pw_cd c1 (by norm_num) γ; have q2 := pw_cd c2 (by norm_num) γ; have q3 := pw_cd c3 (by norm_num) γ; have q4 := pw_cd c4 (by norm_num) γ
  have q5 := pw_cd c5 (by norm_num) γ; have q6 := pw_cd c6 (by norm_num) γ
  unfold Nn
  refine (P.mul (ContDiffAt.add (dv_cd (q1.mul q3) ((q3.mul c7).add q5) ?_) (dv_cd (q2.mul q4) ((q4.mul c7).add q6) ?_))).neg
  · simp only [mul_zero, zero_add, zero_div, sub_zero, add_zero]; exact h
  · simp only [mul_zero, zero_add, zero_div, sub_zero, add_zero]; exact h

theorem Nn_lim {ξ : ℝ} (hx : ξ ∈ Icc (0:ℝ) 1) : Nn (Ph γ) γ ξ 0 0 0 = kk γ * gg γ ξ := by
  have h : (0:ℝ) < (1 / 2) ^ γ := by positivity
  unfold Nn gg
  simp only [mul_zero, zero_add, zero_div, sub_zero, add_zero]
  rw [show (1:ℝ) - 1 / 2 = 1 / 2 by norm_num, Ph_half]
  field_simp

include h0 h1 in
/-- **The dust ruler between two halves** gains at most to second order when the halves differ. -/
theorem dust_mid : ∃ M > 0, ∃ r > 0, ∀ y C s : ℝ, |y| < r → 0 < C → C < r → 0 ≤ s → s ≤ C →
    SR04.GG (tullock γ) C (1 / 2 - C / 2 + y) (1 / 2 - C / 2 - y) s ≤ ph γ C + M * y ^ 2 := by
  have k : 0 < γ * (1 - γ) := mul_pos h0 (by linarith)
  have k0 := kk_pos (γ := γ)
  obtain ⟨r1, hr1, H1⟩ := convex_near (D := {h : ℝ × ℝ × ℝ × ℝ | ∃ σ : ℝ, h = (σ, 0, 0, 0)}) (c := 2 * (kk γ * (γ * (1 - γ)))) (r0 := 1 / 2) (Nn_cd (γ := γ)) (by
      rintro h ⟨σ, rfl⟩ s; exact ⟨s * σ, by simp⟩) (by positivity) (by norm_num) (by
      rintro h ⟨σ, rfl⟩ hh
      have n : ‖((σ, 0, 0, 0) : ℝ × ℝ × ℝ × ℝ)‖ = |σ| := by simp [Prod.norm_def]
      rw [n] at hh
      obtain ⟨s1, s2⟩ := abs_lt.1 hh
      have e1 : ((1 / 2, 0, 0, 0) : ℝ × ℝ × ℝ × ℝ) + (σ, 0, 0, 0) = (1 / 2 + σ, 0, 0, 0) := by simp
      have e2 : ((1 / 2, 0, 0, 0) : ℝ × ℝ × ℝ × ℝ) - (σ, 0, 0, 0) = (1 / 2 + -σ, 0, 0, 0) := by simp [sub_eq_add_neg]
      rw [e1, e2, n, sq_abs]
      simp only
      rw [Nn_lim ⟨by linarith, by linarith⟩, Nn_lim ⟨by linarith, by linarith⟩, Nn_lim ⟨by norm_num, by norm_num⟩]
      have g1 := mul_le_mul_of_nonneg_left (gg_growth h0 h1 (y := σ) hh.le) k0.le
      have g2 := mul_le_mul_of_nonneg_left (gg_growth h0 h1 (y := -σ) (by rw [abs_neg]; exact hh.le)) k0.le
      rw [neg_sq] at g2
      linarith)
  obtain ⟨C0, hC0, r2, hr2, H2⟩ := sd_bound (Nn_cd (γ := γ))
  set ρ := min r1 r2 with hρ
  have ρ0 : 0 < ρ := lt_min hr1 hr2
  -- divisions far from the middle
  have cS : IsCompact {p : ℝ × ℝ × ℝ × ℝ | (0 ≤ p.1 ∧ p.1 ≤ 1) ∧ (-(1 / 8) ≤ p.2.1 ∧ p.2.1 ≤ 1 / 8) ∧ (0 ≤ p.2.2.1 ∧ p.2.2.1 ≤ 1 / 8) ∧ 0 ≤ p.2.2.2 ∧ p.2.2.2 ≤ 1} := by
    have : {p : ℝ × ℝ × ℝ × ℝ | (0 ≤ p.1 ∧ p.1 ≤ 1) ∧ (-(1 / 8) ≤ p.2.1 ∧ p.2.1 ≤ 1 / 8) ∧ (0 ≤ p.2.2.1 ∧ p.2.2.1 ≤ 1 / 8) ∧ 0 ≤ p.2.2.2 ∧ p.2.2.2 ≤ 1} =
        Icc (0:ℝ) 1 ×ˢ (Icc (-(1 / 8) : ℝ) (1 / 8) ×ˢ (Icc (0:ℝ) (1 / 8) ×ˢ Icc (0:ℝ) 1)) := by
      ext ⟨a, b, c, d⟩; simp only [mem_ofPred_eq, mem_prod, mem_Icc]
    rw [this]; exact isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have cp : Continuous fun t : ℝ => t ^ γ := continuous_rpow_const h0.le
  obtain ⟨η, η0, H3⟩ := compact_sep (U := {p : ℝ × ℝ × ℝ × ℝ | |p.1 - 1 / 2| < ρ}) (f := fun p => 1 / (p.2.2.2 + (1 - p.2.2.1) ^ γ) - Nn (Pc γ) γ p.1 p.2.1 p.2.2.1 p.2.2.2)
      (g := fun p => |p.2.1| + |p.2.2.1| + |p.2.2.2|) cS (isOpen_lt (by fun_prop) (by fun_prop)) (by
        refine ContinuousOn.sub (ContinuousOn.div (by fun_prop) ((by fun_prop : Continuous fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.2).add (cp.comp (by fun_prop))).continuousOn ?_) (Nn_cont h0 h1)
        rintro ⟨ξ, y, C, τ⟩ ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, d1, d2⟩
        simp only at *
        have := rpow_pos_of_pos (by linarith : 0 < 1 - C) γ
        exact (by linarith : 0 < τ + (1 - C) ^ γ).ne') (by fun_prop) (fun p _ => by positivity) (by
        rintro ⟨ξ, y, C, τ⟩ ⟨⟨a1, a2⟩, -⟩ hg hf
        simp only at *
        have y0 : y = 0 := by have := abs_nonneg y; have := abs_nonneg C; have := abs_nonneg τ; exact abs_eq_zero.1 (by linarith)
        have c0 : C = 0 := by have := abs_nonneg y; have := abs_nonneg C; have := abs_nonneg τ; exact abs_eq_zero.1 (by linarith)
        have t0 : τ = 0 := by have := abs_nonneg y; have := abs_nonneg C; have := abs_nonneg τ; exact abs_eq_zero.1 (by linarith)
        subst y0; subst c0; subst t0
        have e : Nn (Pc γ) γ ξ 0 0 0 = Nn (Ph γ) γ ξ 0 0 0 := by
          unfold Nn; rw [Pc_eq h0 h1 (by constructor <;> norm_num)]
        rw [e, Nn_lim ⟨a1, a2⟩, ← Nn_half (γ := γ) 0 0 (by norm_num) le_rfl, Nn_lim ⟨by norm_num, by norm_num⟩, gg_half] at hf
        have : ξ = 1 / 2 := by
          by_contra hn
          have := mul_lt_mul_of_pos_left (gg_lt h0 h1 ⟨a1, a2⟩ hn) k0
          linarith
        rw [this]; simpa using ρ0)
  -- the constant
  set c := kk γ * (γ * (1 - γ)) with hc
  have c0 : 0 < c := by positivity
  refine ⟨C0 ^ 2 / (2 * c) + C0, by positivity, min (min ρ (1 / 8)) (min (η / 4) ((min ρ (η / 4)) ^ (1 / γ))), by positivity, fun y C s hy hC hCr hs hsC => ?_⟩
  have m1 := min_le_left (min ρ (1 / 8)) (min (η / 4) ((min ρ (η / 4)) ^ (1 / γ))); have m2 := min_le_right (min ρ (1 / 8)) (min (η / 4) ((min ρ (η / 4)) ^ (1 / γ)))
  have m3 := min_le_left ρ (1 / 8); have m4 := min_le_right ρ (1 / 8)
  have m5 := min_le_left (η / 4) ((min ρ (η / 4)) ^ (1 / γ)); have m6 := min_le_right (η / 4) ((min ρ (η / 4)) ^ (1 / γ))
  have m7 := min_le_left ρ (η / 4); have m8 := min_le_right ρ (η / 4)
  have q0 : 0 < min ρ (η / 4) := by positivity
  have τlt : C ^ γ < min ρ (η / 4) := by
    have : C ^ γ < ((min ρ (η / 4)) ^ (1 / γ)) ^ γ := rpow_lt_rpow hC.le (by linarith) h0
    rwa [← rpow_mul q0.le, one_div_mul_cancel h0.ne', rpow_one] at this
  have τ0 := rpow_pos_of_pos hC γ
  have τ1 : C ^ γ ≤ 1 := rpow_le_one hC.le (by linarith) h0.le
  obtain ⟨y1, y2⟩ := abs_lt.1 hy
  have B1 : 0 < 1 / 2 - C / 2 + y := by linarith
  have B2 : 0 < 1 / 2 - C / 2 - y := by linarith
  set ξ := s / C with hξ
  have xs : s = ξ * C := by rw [hξ]; field_simp
  have hx : ξ ∈ Icc (0:ℝ) 1 := ⟨by positivity, by rw [hξ, div_le_one hC]; exact hsC⟩
  have half := Nn_half (γ := γ) C (C ^ γ) (by linarith) τ0.le
  have val : ph γ C = C ^ γ * (1 / (C ^ γ + (1 - C) ^ γ)) := by unfold ph Ph gg; rfl
  rw [xs, Nn_GG h0 h1 hC hx B1 B2, val]
  have ups : 0 ≤ (C0 ^ 2 / (2 * c) + C0) * y ^ 2 := by positivity
  suffices Nn (Ph γ) γ ξ y C (C ^ γ) ≤ 1 / (C ^ γ + (1 - C) ^ γ) + (C0 ^ 2 / (2 * c) + C0) * y ^ 2 by
    have a1 := mul_le_mul_of_nonneg_left this τ0.le
    have a2 := mul_le_of_le_one_left ups τ1
    linarith
  by_cases far : 1 / (C ^ γ + (1 - C) ^ γ) - Nn (Ph γ) γ ξ y C (C ^ γ) < η
  swap
  · linarith
  have pc : Nn (Pc γ) γ ξ y C (C ^ γ) = Nn (Ph γ) γ ξ y C (C ^ γ) := by
    unfold Nn
    have a1 := mul_nonneg hx.1 hC.le; have a2 := mul_le_of_le_one_left hC.le hx.2
    rw [Pc_eq h0 h1 ⟨by linarith, by linarith⟩]
  have near := H3 (ξ, y, C, C ^ γ) ⟨⟨hx.1, hx.2⟩, ⟨by linarith, by linarith⟩, ⟨hC.le, by linarith⟩, τ0.le, τ1⟩ (by
    simp only [abs_of_pos hC, abs_of_pos τ0]; linarith) (by simp only [pc]; exact far)
  have near : |ξ - 1 / 2| < ρ := near
  have ρ1 : ρ ≤ r1 := min_le_left _ _
  have ρ2 : ρ ≤ r2 := min_le_right _ _
  set p0 : ℝ × ℝ × ℝ × ℝ := (1 / 2, 0, C, C ^ γ) with hp0
  have np : ‖p0 - (1 / 2, 0, 0, 0)‖ < ρ := by
    have : p0 - (1 / 2, 0, 0, 0) = (0, 0, C, C ^ γ) := by simp [hp0]
    rw [this]; simp only [Prod.norm_def, Real.norm_eq_abs, max_lt_iff, abs_zero, abs_of_pos hC, abs_of_pos τ0]
    exact ⟨ρ0, ρ0, by linarith, by linarith⟩
  have n1 : ‖((ξ - 1 / 2, 0, 0, 0) : ℝ × ℝ × ℝ × ℝ)‖ = |ξ - 1 / 2| := by simp [Prod.norm_def]
  have n2 : ‖((0, y, 0, 0) : ℝ × ℝ × ℝ × ℝ)‖ = |y| := by simp [Prod.norm_def]
  have n3 : ‖((0, -y, 0, 0) : ℝ × ℝ × ℝ × ℝ)‖ = |y| := by simp [Prod.norm_def]
  have g1 := H1 p0 (by linarith) (ξ - 1 / 2, 0, 0, 0) ⟨_, rfl⟩ (by rw [n1]; linarith)
  have g2 := H2 p0 (ξ - 1 / 2, 0, 0, 0) (0, y, 0, 0) (by linarith) (by rw [n1]; linarith) (by rw [n2]; linarith)
  have g3 := H2 p0 (0, y, 0, 0) (0, -y, 0, 0) (by linarith) (by rw [n2]; linarith) (by rw [n3]; linarith)
  rw [n1, sq_abs] at g1; rw [n1, n2] at g2; rw [n2, n3] at g3
  have e1 : p0 + (ξ - 1 / 2, 0, 0, 0) = (ξ, 0, C, C ^ γ) := by simp [hp0]
  have e2 : p0 - (ξ - 1 / 2, 0, 0, 0) = (1 - ξ, 0, C, C ^ γ) := by simp [hp0]; ring
  have e3 : ((ξ, 0, C, C ^ γ) : ℝ × ℝ × ℝ × ℝ) + (0, y, 0, 0) = (ξ, y, C, C ^ γ) := by simp
  have e4 : p0 + (0, y, 0, 0) = (1 / 2, y, C, C ^ γ) := by simp [hp0]
  have e5 : ((1 / 2, y, C, C ^ γ) : ℝ × ℝ × ℝ × ℝ) + (0, -y, 0, 0) = (1 / 2, 0, C, C ^ γ) := by simp
  have e6 : p0 + (0, -y, 0, 0) = (1 / 2, -y, C, C ^ γ) := by simp [hp0]
  rw [e1, e2] at g1; rw [e1, e3, e4] at g2; rw [e4, e5, e6] at g3
  simp only [hp0] at g1 g2 g3
  have s1 := Nn_symm (γ := γ) (fun u => Ph_symm) ξ 0 C (C ^ γ)
  have s2 := Nn_symm (γ := γ) (fun u => Ph_symm) (1 / 2) y C (C ^ γ)
  rw [neg_zero] at s1; rw [show (1:ℝ) - 1 / 2 = 1 / 2 by norm_num] at s2
  rw [s1] at g1; rw [s2] at g3
  rw [half] at g1 g2 g3
  have g2' := (abs_le.1 g2).1; have g3' := (abs_le.1 g3).2
  have a0 := abs_nonneg y; have b0 := abs_nonneg (ξ - 1 / 2)
  have yy : |y| * |y| = y ^ 2 := by rw [← sq, sq_abs]
  have tot : Nn (Ph γ) γ ξ y C (C ^ γ) ≤ 1 / (C ^ γ + (1 - C) ^ γ) + C0 * |ξ - 1 / 2| * |y| - c / 2 * (ξ - 1 / 2) ^ 2 + C0 / 2 * y ^ 2 := by
    rw [mul_assoc, yy] at g3'
    linarith
  have am : C0 * |ξ - 1 / 2| * |y| ≤ c / 2 * (ξ - 1 / 2) ^ 2 + C0 ^ 2 / (2 * c) * y ^ 2 := by
    rw [← sq_abs (ξ - 1 / 2), ← yy]
    have : c / 2 * |ξ - 1 / 2| ^ 2 + C0 ^ 2 / (2 * c) * (|y| * |y|) - C0 * |ξ - 1 / 2| * |y| = (c * |ξ - 1 / 2| - C0 * |y|) ^ 2 / (2 * c) := by field_simp; ring
    have := div_nonneg (sq_nonneg (c * |ξ - 1 / 2| - C0 * |y|)) (by positivity : 0 ≤ 2 * c)
    linarith
  have := mul_nonneg hC0.le (sq_nonneg y)
  linarith

end

end SR05
