/- SR05M: three rulers in a row, the two at the ends are dust of comparable size: everyone attacks at once. -/
import SR05L

open Finset

set_option linter.unusedSectionVars false

namespace SR05

open Real SR01 SR03 SR04
open Set (Icc)
open Filter Topology

variable {γ B C X Y Z : ℝ}

/-- The loss of the middle ruler, divided by `y + z` where `y = Y^γ`, `z = Z^γ`, `θ = y/(y+z)`. -/
noncomputable def Fd (γ u : ℝ) (p : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  Ph γ u * (p.2.2.2.2 * (u ^ γ / (p.2.2.1 + (u - p.1) ^ γ)) + (1 - p.2.2.2.2) * ((1 - u) ^ γ / (p.2.2.2.1 + (1 - u - p.2.1) ^ γ)))

section
variable (h0 : 0 < γ) (h1 : γ < 1)
include h0 h1

theorem Fd_cut {u : ℝ} (hY : 0 < Y) (hZ : 0 < Z) (hu : Y ≤ u) (hu' : u ≤ 1 - Z) :
    cut γ Y Z u = (Y ^ γ + Z ^ γ) * Fd γ u (Y, Z, Y ^ γ, Z ^ γ, Y ^ γ / (Y ^ γ + Z ^ γ)) := by
  have p := rpow_pos_of_pos hY γ; have q := rpow_pos_of_pos hZ γ
  unfold cut Fd
  rw [lo_eq h0 hY hu, lo_eq h0 hZ (by linarith), Ph_symm]
  have e1 : (Y ^ γ + Z ^ γ) * (Y ^ γ / (Y ^ γ + Z ^ γ)) = Y ^ γ := by field_simp
  have e2 : (Y ^ γ + Z ^ γ) * (1 - Y ^ γ / (Y ^ γ + Z ^ γ)) = Z ^ γ := by field_simp; ring
  simp only
  calc _ = Ph γ u * (Y ^ γ * (u ^ γ / (Y ^ γ + (u - Y) ^ γ)) + Z ^ γ * ((1 - u) ^ γ / (Z ^ γ + (1 - u - Z) ^ γ))) := by ring
    _ = Ph γ u * ((Y ^ γ + Z ^ γ) * (Y ^ γ / (Y ^ γ + Z ^ γ)) * (u ^ γ / (Y ^ γ + (u - Y) ^ γ)) +
          (Y ^ γ + Z ^ γ) * (1 - Y ^ γ / (Y ^ γ + Z ^ γ)) * ((1 - u) ^ γ / (Z ^ γ + (1 - u - Z) ^ γ))) := by rw [e1, e2]
    _ = _ := by ring

theorem cut_mid (hY : 0 < Y) (hZ : 0 < Z) (hY' : Y ≤ 1 / 2) (hZ' : Z ≤ 1 / 2) : cut γ Y Z (1 / 2) ≤ kk γ * (Y ^ γ + Z ^ γ) := by
  have p := rpow_pos_of_pos hY γ; have q := rpow_pos_of_pos hZ γ
  have k := kk_pos (γ := γ)
  have a := Ph_le h0 h1 (u := Y / (1 / 2)) ⟨by positivity, by rw [div_le_one (by norm_num)]; exact hY'⟩
  have b := Ph_le h0 h1 (u := Z / (1 / 2)) ⟨by positivity, by rw [div_le_one (by norm_num)]; exact hZ'⟩
  unfold cut lo; rw [show (1:ℝ) - 1 / 2 = 1 / 2 by norm_num, Ph_half]
  have := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left k.le a) p.le
  have := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left k.le b) q.le
  linarith

/-- The best division is near one half. -/
theorem dust_near {β ρ : ℝ} (hβ : 0 < β) (hρ : 0 < ρ) : ∃ r > 0, ∀ Y Z : ℝ, 0 < Y → Y < r → 0 < Z → Z < r → β * (Y ^ γ + Z ^ γ) ≤ Y ^ γ → β * (Y ^ γ + Z ^ γ) ≤ Z ^ γ →
    |us γ Y Z - 1 / 2| < ρ := by
  have hP := Pc_cont h0
  have k0 := kk_pos (γ := γ); have k1 := kk_lt h1
  have cS : IsCompact ({p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ | p.1 * p.2.1 = p.2.2.2.1 ∧ (1 - p.1) * p.2.2.1 = p.2.2.2.2.1} ∩
      (Icc (0:ℝ) 1 ×ˢ (Icc (0:ℝ) 1 ×ˢ (Icc (0:ℝ) 1 ×ˢ (Icc (0:ℝ) 1 ×ˢ (Icc (0:ℝ) 1 ×ˢ Icc β (1 - β))))))) := by
    refine (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))))).inter_left
      ((isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop)))
  obtain ⟨η, η0, H⟩ := compact_sep (U := {p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ | |p.1 - 1 / 2| < ρ})
    (f := fun p => p.2.2.2.2.2 * (Pc γ p.2.1 * Pc γ p.1) + (1 - p.2.2.2.2.2) * (Pc γ p.2.2.1 * Pc γ p.1) - kk γ)
    (g := fun p => |p.2.2.2.1| + |p.2.2.2.2.1|) cS (isOpen_lt (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop) (fun p _ => by positivity) (by
      rintro ⟨u, v, v', Y, Z, θ⟩ ⟨⟨e1, e2⟩, ⟨u0, u1⟩, ⟨v0, v1⟩, ⟨w0, w1⟩, -, -, t0, t1⟩ hg hf
      simp only [Set.mem_ofPred_eq] at e1 e2 hg hf ⊢
      simp only at u0 u1 v0 v1 w0 w1 t0 t1
      have y0 : Y = 0 := by have := abs_nonneg Y; have := abs_nonneg Z; exact abs_eq_zero.1 (by linarith)
      have z0 : Z = 0 := by have := abs_nonneg Y; have := abs_nonneg Z; exact abs_eq_zero.1 (by linarith)
      subst y0; subst z0
      rw [Pc_eq h0 h1 ⟨u0, u1⟩, Pc_eq h0 h1 ⟨v0, v1⟩, Pc_eq h0 h1 ⟨w0, w1⟩] at hf
      have a1 := Ph_ge h0 h1 (u := v) ⟨v0, v1⟩; have a2 := Ph_ge h0 h1 (u := v') ⟨w0, w1⟩
      have pos1 : 0 < θ := by linarith
      have pos2 : 0 < 1 - θ := by linarith
      have c1 : 0 < θ * (1 - kk γ) := mul_pos pos1 (by linarith)
      have c2 : 0 < (1 - θ) * (1 - kk γ) := mul_pos pos2 (by linarith)
      rcases u0.eq_or_lt with rfl | u0'
      · have : v' = 0 := by linarith
        subst this
        rw [Ph_zero h0] at hf
        have := mul_le_mul_of_nonneg_left a1 pos1.le
        exfalso; nlinarith
      rcases u1.eq_or_lt with rfl | u1'
      · have : v = 0 := by linarith
        subst this
        rw [Ph_zero h0, Ph_one h0] at hf
        have := mul_le_mul_of_nonneg_left a2 pos2.le
        exfalso; nlinarith
      · have hv : v = 0 := by rcases mul_eq_zero.1 e1 with h | h; exacts [absurd h u0'.ne', h]
        have hv' : v' = 0 := by rcases mul_eq_zero.1 e2 with h | h; exacts [absurd h (by linarith), h]
        subst hv; subst hv'
        rw [Ph_zero h0] at hf
        have : u = 1 / 2 := by
          by_contra hn
          have := Ph_lt h0 h1 ⟨u0, u1⟩ hn
          linarith
        rw [this]; simpa using hρ)
  refine ⟨min (1 / 4) (η / 2), by positivity, fun Y Z hY hYr hZ hZr b1 b2 => ?_⟩
  have m1 := min_le_left (1 / 4) (η / 2); have m2 := min_le_right (1 / 4) (η / 2)
  obtain ⟨u1, u2⟩ := us_mem h0 h1 hY hZ (by linarith)
  have mn := (us_min h0 h1 hY hZ (by linarith) (u := 1 / 2) (by linarith) (by linarith)).trans (cut_mid h0 h1 hY hZ (by linarith) (by linarith))
  set u := us γ Y Z
  have p := rpow_pos_of_pos hY γ; have q := rpow_pos_of_pos hZ γ
  have up : 0 < u := hY.trans u1
  have uq : 0 < 1 - u := by linarith
  have wm : Y / u ∈ Icc (0:ℝ) 1 := ⟨by positivity, by rw [div_le_one up]; exact u1.le⟩
  have wm' : Z / (1 - u) ∈ Icc (0:ℝ) 1 := ⟨by positivity, by rw [div_le_one uq]; linarith⟩
  refine H (u, Y / u, Z / (1 - u), Y, Z, Y ^ γ / (Y ^ γ + Z ^ γ)) ⟨⟨by simp only; field_simp, by simp only; field_simp⟩, ⟨up.le, by linarith⟩, wm, wm', ⟨hY.le, by linarith⟩, ⟨hZ.le, by linarith⟩, ?_, ?_⟩ ?_ ?_
  · simp only; rw [le_div_iff₀ (by positivity)]; exact b1
  · simp only; rw [div_le_iff₀ (by positivity)]; linarith
  · simp only [abs_of_pos hY, abs_of_pos hZ]; linarith
  · simp only
    rw [Pc_eq h0 h1 wm, Pc_eq h0 h1 ⟨up.le, by linarith⟩, Pc_eq h0 h1 wm']
    unfold cut lo at mn
    rw [Ph_symm] at mn
    have : Y ^ γ / (Y ^ γ + Z ^ γ) * (Ph γ (Y / u) * Ph γ u) + (1 - Y ^ γ / (Y ^ γ + Z ^ γ)) * (Ph γ (Z / (1 - u)) * Ph γ u) ≤ kk γ := by
      have e : Y ^ γ / (Y ^ γ + Z ^ γ) * (Ph γ (Y / u) * Ph γ u) + (1 - Y ^ γ / (Y ^ γ + Z ^ γ)) * (Ph γ (Z / (1 - u)) * Ph γ u) =
          (Y ^ γ * (Ph γ (Y / u) * Ph γ u) + Z ^ γ * (Ph γ (Z / (1 - u)) * Ph γ u)) / (Y ^ γ + Z ^ γ) := by field_simp; ring
      rw [e, div_le_iff₀ (by positivity)]; exact mn
    linarith

/-- The best division moves in proportion to the armies. -/
theorem dust_lip {θ0 : ℝ} (t0 : 0 < θ0) (t1 : θ0 < 1) : ∃ L > 0, ∃ r > 0, ∀ Y Z Y' : ℝ, 0 < Y → Y < r → 0 < Z → Z < r → 0 < Y' → Y' < r →
    |Y ^ γ / (Y ^ γ + Z ^ γ) - θ0| < r → |Y' ^ γ / (Y' ^ γ + Z ^ γ) - θ0| < r →
    |us γ Y' Z - us γ Y Z| ≤ L * (|Y - Y'| + |Y ^ γ - Y' ^ γ| + |Y ^ γ / (Y ^ γ + Z ^ γ) - Y' ^ γ / (Y' ^ γ + Z ^ γ)|) := by
  have k : 0 < γ * (1 - γ) := mul_pos h0 (by linarith)
  have cd : ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => Fd γ q.1 q.2) (1 / 2, 0, 0, 0, 0, θ0) := by
    unfold Fd
    have c1 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => q.1) (1 / 2, 0, 0, 0, 0, θ0) := by fun_prop
    have c2 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => 1 - q.1) (1 / 2, 0, 0, 0, 0, θ0) := by fun_prop
    have c3 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => q.1 - q.2.1) (1 / 2, 0, 0, 0, 0, θ0) := by fun_prop
    have c4 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => 1 - q.1 - q.2.2.1) (1 / 2, 0, 0, 0, 0, θ0) := by fun_prop
    have c5 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => q.2.2.2.1) (1 / 2, 0, 0, 0, 0, θ0) := by fun_prop
    have c6 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => q.2.2.2.2.1) (1 / 2, 0, 0, 0, 0, θ0) := by fun_prop
    have c7 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => q.2.2.2.2.2) (1 / 2, 0, 0, 0, 0, θ0) := by fun_prop
    exact (Ph_cd c1 (by norm_num) (by norm_num)).mul ((c7.mul (dv_cd (pw_cd c1 (by norm_num) γ) (c5.add (pw_cd c3 (by norm_num) γ)) (by norm_num; positivity))).add
      ((contDiffAt_const.sub c7).mul (dv_cd (pw_cd c2 (by norm_num) γ) (c6.add (pw_cd c4 (by norm_num) γ)) (by norm_num; positivity))))
  obtain ⟨L, L0, r1, hr1, H⟩ := argmin_lip (F := fun q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => Fd γ q.1 q.2) (u0 := 1 / 2) (p0 := (0, 0, 0, 0, θ0)) cd
    (c := γ * (1 - γ) / 2) (r0 := 1 / 4) (by positivity) (by norm_num) (by
      intro δ hδ
      obtain ⟨d1, d2⟩ := abs_lt.1 hδ
      have v : ∀ u, 0 < u → u < 1 → Fd γ u (0, 0, 0, 0, θ0) = Ph γ u := fun u a b => by
        have p := rpow_pos_of_pos a γ; have q := rpow_pos_of_pos (sub_pos.2 b) γ
        unfold Fd; simp only [sub_zero, zero_add]; rw [div_self p.ne', div_self q.ne']; ring
      simp only
      rw [v _ (by linarith) (by linarith), v _ (by linarith) (by linarith), v _ (by norm_num) (by norm_num), Ph_half]
      have g1 := Ph_growth h0 h1 (y := δ) (by linarith)
      have g2 := Ph_growth h0 h1 (y := -δ) (by rw [abs_neg]; linarith)
      rw [← sub_eq_add_neg, neg_sq] at g2
      linarith)
  set β := min θ0 (1 - θ0) / 2 with hβ
  have β0 : 0 < β := by have : 0 < min θ0 (1 - θ0) := lt_min t0 (by linarith)
                        positivity
  have b1 : 2 * β ≤ θ0 := by have := min_le_left θ0 (1 - θ0); linarith
  have b2 : 2 * β ≤ 1 - θ0 := by have := min_le_right θ0 (1 - θ0); linarith
  obtain ⟨r2, hr2, H2⟩ := dust_near h0 h1 β0 (ρ := min r1 (1 / 8)) (by positivity)
  obtain ⟨r3, hr3, H3⟩ := dust_small h0 h1 hr1
  set r := min (min r1 r2) (min r3 (min β (1 / 8))) with hr
  have n1 : r ≤ r1 := (min_le_left _ _).trans (min_le_left _ _)
  have n2 : r ≤ r2 := (min_le_left _ _).trans (min_le_right _ _)
  have n3 : r ≤ r3 := (min_le_right _ _).trans (min_le_left _ _)
  have n4 : r ≤ β := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have n5 : r ≤ 1 / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have m3 := min_le_left r1 (1 / 8); have m4 := min_le_right r1 (1 / 8)
  refine ⟨L, L0, r, by positivity, fun Y Z Y' hY hYr hZ hZr hY' hYr' hθ hθ' => ?_⟩
  have np : ∀ {Y : ℝ}, 0 < Y → Y < r → |Y ^ γ / (Y ^ γ + Z ^ γ) - θ0| < r → ‖((Y, Z, Y ^ γ, Z ^ γ, Y ^ γ / (Y ^ γ + Z ^ γ)) : ℝ × ℝ × ℝ × ℝ × ℝ) - (0, 0, 0, 0, θ0)‖ < r1 := by
    intro Y h h' h''
    have a := (H3 Y h (by linarith)).1; have b := (H3 Z hZ (by linarith)).1
    simp only [Prod.mk_sub_mk, Prod.norm_def, Real.norm_eq_abs, sub_zero, max_lt_iff, abs_of_pos h, abs_of_pos hZ, abs_of_pos (rpow_pos_of_pos h γ), abs_of_pos (rpow_pos_of_pos hZ γ)]
    exact ⟨by linarith, by linarith, a, b, by linarith⟩
  have nu : ∀ {Y : ℝ}, 0 < Y → Y < r → |Y ^ γ / (Y ^ γ + Z ^ γ) - θ0| < r → |us γ Y Z - 1 / 2| < min r1 (1 / 8) := by
    intro Y h h' h''
    have p := rpow_pos_of_pos h γ; have q := rpow_pos_of_pos hZ γ
    obtain ⟨a1, a2⟩ := abs_lt.1 h''
    refine H2 Y Z h (by linarith) hZ (by linarith) ?_ ?_
    · rw [← le_div_iff₀ (by positivity)]; linarith
    · have : Y ^ γ / (Y ^ γ + Z ^ γ) ≤ 1 - β := by linarith
      rw [div_le_iff₀ (by positivity)] at this; linarith
  have w1 := nu hY hYr hθ; have w2 := nu hY' hYr' hθ'
  obtain ⟨d1, d2⟩ := abs_lt.1 w1; obtain ⟨d1', d2'⟩ := abs_lt.1 w2
  have key := H (us γ Y Z) (us γ Y' Z) (Y, Z, Y ^ γ, Z ^ γ, Y ^ γ / (Y ^ γ + Z ^ γ)) (Y', Z, Y' ^ γ, Z ^ γ, Y' ^ γ / (Y' ^ γ + Z ^ γ)) (by linarith) (by linarith) (np hY hYr hθ) (np hY' hYr' hθ')
    (by
      simp only
      have q : 0 < Y ^ γ + Z ^ γ := add_pos (rpow_pos_of_pos hY γ) (rpow_pos_of_pos hZ γ)
      refine le_of_mul_le_mul_left ?_ q
      rw [← Fd_cut h0 h1 hY hZ (by linarith) (by linarith), ← Fd_cut h0 h1 hY hZ (by linarith) (by linarith)]
      exact us_min h0 h1 hY hZ (by linarith) (by linarith) (by linarith))
    (by
      simp only
      have q : 0 < Y' ^ γ + Z ^ γ := add_pos (rpow_pos_of_pos hY' γ) (rpow_pos_of_pos hZ γ)
      refine le_of_mul_le_mul_left ?_ q
      rw [← Fd_cut h0 h1 hY' hZ (by linarith) (by linarith), ← Fd_cut h0 h1 hY' hZ (by linarith) (by linarith)]
      exact us_min h0 h1 hY' hZ (by linarith) (by linarith) (by linarith))
  refine key.trans (mul_le_mul_of_nonneg_left ?_ L0.le)
  simp only [Prod.mk_sub_mk, Prod.norm_def, Real.norm_eq_abs, sub_self, abs_zero]
  have a1 := abs_nonneg (Y - Y'); have a2 := abs_nonneg (Y ^ γ - Y' ^ γ); have a3 := abs_nonneg (Y ^ γ / (Y ^ γ + Z ^ γ) - Y' ^ γ / (Y' ^ γ + Z ^ γ))
  exact max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (by linarith))))

/-- Simple bounds for dust armies. -/
theorem dust_bd {d : ℝ} (d0 : 0 < d) (d1 : d ≤ 1 / 16) (hY : 0 < Y) (hZ : 0 < Z) (hY' : Y ^ γ < d) (hZ' : Z ^ γ < d) (hYd : Y ≤ d) (hZd : Z ≤ d) (hT : X + Y + Z = 1) :
    Y ^ γ * (1 - 2 * d) ≤ ae (tullock γ) X Y Z ∧ ae (tullock γ) X Y Z ≤ Y ^ γ ∧ ah (tullock γ) X Z Y ≤ Y ^ γ ∧ Y ^ γ * (1 - d) ≤ ah (tullock γ) X Z Y ∧
      am (tullock γ) X Y Z ≤ 1 - (Y ^ γ + Z ^ γ) * (1 - 4 * d) := by
  have X0 : 0 < X := by linarith
  have y0 := rpow_pos_of_pos hY γ; have z0 := rpow_pos_of_pos hZ γ
  set y := Y ^ γ; set z := Z ^ γ
  have mY : Y ∈ Icc (0:ℝ) 1 := ⟨hY.le, by linarith⟩
  have mZ : Z ∈ Icc (0:ℝ) 1 := ⟨hZ.le, by linarith⟩
  have fr : ∀ {t T : ℝ}, 0 < t → t < d → 1 - t * 0 ≥ T → 0 < T → t * (1 - d) ≤ t / (t + T) := by
    intro t T t0 t1 hT' T0
    rw [le_div_iff₀ (by linarith)]
    have : (1 - d) * (t + T) ≤ 1 := by nlinarith
    nlinarith
  have hh : ∀ {A : ℝ}, 0 < A → A ≤ 1 → A ^ γ ≤ 1 ∧ 0 < A ^ γ := fun a b => ⟨rpow_le_one a.le b h0.le, rpow_pos_of_pos a γ⟩
  have phl : ∀ {A : ℝ}, 0 < A → A ≤ d → A ^ γ < d → A ^ γ * (1 - d) ≤ ph γ A ∧ ph γ A ≤ A ^ γ := by
    intro A a b c
    have q := hh (by linarith : 0 < 1 - A) (by linarith)
    refine ⟨?_, ?_⟩
    · have := fr (rpow_pos_of_pos a γ) c (T := (1 - A) ^ γ) (by linarith [q.1]) q.2
      unfold ph Ph gg; rw [mul_one_div]; exact this
    · unfold ph; exact mul_le_of_le_one_right (rpow_pos_of_pos a γ).le (Ph_le h0 h1 ⟨a.le, by linarith⟩)
  obtain ⟨fy1, fy2⟩ := phl hY hYd hY'
  obtain ⟨fz1, fz2⟩ := phl hZ hZd hZ'
  have hX := hh X0 (by linarith)
  have w1 : y * (1 - d) ≤ win (tullock γ) Y X := by unfold win; simp only [tullock_app]; exact fr y0 hY' (by linarith [hX.1]) hX.2
  have w2 : win (tullock γ) (X + Y) Z = 1 - ph γ Z := by rw [show X + Y = 1 - Z by linarith, win_ph' h0 hZ (by linarith)]; rfl
  have wl : win (tullock γ) Y X ≤ 2 * d := by
    have : 1 / 2 ≤ X ^ γ := by
      have := rpow_le_rpow_of_exponent_ge X0 (by linarith) h1.le
      rw [rpow_one] at this; linarith
    unfold win; simp only [tullock_app]; rw [div_le_iff₀ (by linarith)]; nlinarith
  have w0 : 0 ≤ win (tullock γ) Y X := win_nonneg hY.le X0.le
  refine ⟨?_, (ae_le h0 h1 hT X0 hY hZ).trans (by rw [← show ph γ Y = Y ^ γ * Ph γ Y from rfl]; exact fy2), ?_, ?_, ?_⟩
  · unfold ae; rw [add_comm Y X, w2]
    have : y * (1 - d) * (1 - d) ≤ win (tullock γ) Y X * (1 - ph γ Z) := mul_le_mul w1 (by linarith) (by linarith) w0
    nlinarith [mul_pos y0 (mul_pos d0 d0)]
  · rw [ah_eq (by linarith) hY]; exact fy2
  · rw [ah_eq (by linarith) hY]; exact fy1
  · unfold am; rw [w2]
    have a1 : z * (1 - d) * (1 - 2 * d) ≤ ph γ Z * (1 - win (tullock γ) Y X) := mul_le_mul fz1 (by linarith) (by linarith) (by linarith [mul_nonneg z0.le (by linarith : 0 ≤ 1 - d)])
    nlinarith [mul_pos z0 (mul_pos d0 d0), mul_pos y0 d0]

set_option maxHeartbeats 1000000 in
/-- **Everyone attacks at once** when the outer rulers are dust of comparable size. -/
theorem dust_Al {β : ℝ} (hβ : 0 < β) : ∃ r > 0, ∀ Y Z : ℝ, 0 < Y → Y < r → 0 < Z → Z < r → β * (Y ^ γ + Z ^ γ) ≤ Y ^ γ → β * (Y ^ γ + Z ^ γ) ≤ Z ^ γ →
    Al (tullock γ) (1 - Y - Z) Y Z (1 - cut γ Y Z (us γ Y Z)) (lo γ Y (us γ Y Z)) (lo γ Z (1 - us γ Y Z)) := by
  have k0 := kk_pos (γ := γ); have k1 := kk_lt h1; have k2 := kk_half h0
  set d := (1 - kk γ) / 16 with hd
  have d0 : 0 < d := by rw [hd]; linarith
  have d1 : d ≤ 1 / 16 := by rw [hd]; linarith
  obtain ⟨ρ, hρ, HP⟩ := Metric.eventually_nhds_iff.1 ((Ph_cont h0 h1 (u := 1 / 2) ⟨by norm_num, by norm_num⟩).eventually_lt continuousAt_const
    (by rw [Ph_half]; linarith : Ph γ (1 / 2) < (1 + kk γ) / 2))
  obtain ⟨r1, hr1, H1⟩ := dust_near h0 h1 hβ hρ
  obtain ⟨r2, hr2, H2⟩ := dust_small h0 h1 d0
  refine ⟨min r1 (min r2 (1 / 4)), by positivity, fun Y Z hY hYr hZ hZr b1 b2 => ?_⟩
  have m1 := min_le_left r1 (min r2 (1 / 4)); have m2 := (min_le_right r1 (min r2 (1 / 4))).trans (min_le_left _ _); have m3 := (min_le_right r1 (min r2 (1 / 4))).trans (min_le_right _ _)
  obtain ⟨y1, y2⟩ := H2 Y hY (by linarith); obtain ⟨z1, z2⟩ := H2 Z hZ (by linarith)
  have y0 := rpow_pos_of_pos hY γ; have z0 := rpow_pos_of_pos hZ γ
  have Yd : Y ≤ d := by nlinarith
  have Zd : Z ≤ d := by nlinarith
  obtain ⟨u1, u2⟩ := us_mem h0 h1 hY hZ (by linarith)
  have near := HP (y := us γ Y Z) (by rw [Real.dist_eq]; exact H1 Y Z hY (by linarith) hZ (by linarith) b1 b2)
  have mn := (us_min h0 h1 hY hZ (by linarith) (u := 1 / 2) (by linarith) (by linarith)).trans (cut_mid h0 h1 hY hZ (by linarith) (by linarith))
  obtain ⟨a1, a2, a3, a4, a5⟩ := dust_bd h0 h1 (X := 1 - Y - Z) d0 d1 hY hZ y1 z1 Yd Zd (by ring)
  obtain ⟨c1, c2, c3, c4, c5⟩ := dust_bd h0 h1 (X := 1 - Y - Z) d0 d1 hZ hY z1 y1 Zd Yd (by ring)
  obtain ⟨ex, b⟩ := us_row h0 h1 (by linarith : 0 < 1 - Y - Z) hY hZ (by ring)
  set u := us γ Y Z
  have up : 0 < u := hY.trans u1
  have uq : 0 < 1 - u := by linarith
  have Ep : lo γ Y u ≤ Y ^ γ * ((1 + kk γ) / 2) := by
    unfold lo
    refine mul_le_mul_of_nonneg_left ?_ y0.le
    have := mul_le_of_le_one_left (Ph_pos h0 h1 (u := u) ⟨up.le, by linarith⟩).le (Ph_le h0 h1 (u := Y / u) ⟨by positivity, by rw [div_le_one up]; exact u1.le⟩)
    linarith
  have Eq : lo γ Z (1 - u) ≤ Z ^ γ * ((1 + kk γ) / 2) := by
    unfold lo
    refine mul_le_mul_of_nonneg_left ?_ z0.le
    rw [Ph_symm]
    have := mul_le_of_le_one_left (Ph_pos h0 h1 (u := u) ⟨up.le, by linarith⟩).le (Ph_le h0 h1 (u := Z / (1 - u)) ⟨by positivity, by rw [div_le_one uq]; linarith⟩)
    linarith
  have kd : kk γ = 1 - 16 * d := by rw [hd]; ring
  have yd := mul_pos y0 d0; have zd := mul_pos z0 d0
  rw [kd] at Ep Eq mn
  refine ⟨⟨by ring, ex, b, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

end

end SR05
