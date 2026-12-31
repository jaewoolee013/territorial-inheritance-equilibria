/- SR05K: three rulers in a row with armies near `1/2`, `1/2` and a dust ruler `C`: the payoffs. -/
import SR05J
import SR05F

open Finset

set_option linter.unusedSectionVars false

namespace SR05

open Real SR01 SR03 SR04
open Set (Icc)
open Filter Topology

variable {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c : Config V} {x y z : V} {K : Config V → Finset V → Set (V → ℝ)} {w : V → ℝ}
variable {γ B C : ℝ}

theorem ca_div {E : Type*} [TopologicalSpace E] {f g : E → ℝ} {a : E} (hf : Continuous f) (hg : Continuous g) (h : g a ≠ 0) : ContinuousAt (fun p => f p / g p) a :=
  hf.continuousAt.div hg.continuousAt h

theorem half_div : (1 / 2 : ℝ) / cc = cc := by rw [← cc_mul]; field_simp [cc_pos.ne']

section
variable (h0 : 0 < γ) (h1 : γ < 1)
include h0 h1

/-- The best division is near `√(1/2)`. -/
theorem half_near {ρ : ℝ} (hρ : 0 < ρ) : ∃ r > 0, ∀ B C : ℝ, |B - 1 / 2| < r → 0 < C → C < r → |us γ B C - cc| < ρ := by
  have hP := Pc_cont h0
  have cp : Continuous fun t : ℝ => t ^ γ := continuous_rpow_const h0.le
  have c1 := cc_half; have c2 := cc_lt; have c3 := cc_pos
  have cS : IsCompact ({p : ℝ × ℝ × ℝ × ℝ | p.1 * p.2.1 = p.2.2.1} ∩ (Icc (0:ℝ) 1 ×ˢ (Icc (0:ℝ) 1 ×ˢ (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)))) := by
    refine (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).inter_left (isClosed_eq (by fun_prop) (by fun_prop))
  obtain ⟨η, η0, H⟩ := compact_sep (U := {p : ℝ × ℝ × ℝ × ℝ | |p.1 - cc| < ρ})
    (f := fun p => p.2.2.1 ^ γ * (Pc γ p.2.1 * Pc γ p.1) - p.2.2.1 ^ γ * (Pc γ (p.2.2.1 / cc) * Pc γ cc) - p.2.2.2 ^ γ)
    (g := fun p => |p.2.2.1 - 1 / 2| + |p.2.2.2|) cS (isOpen_lt (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop) (fun p _ => by positivity) (by
      rintro ⟨u, v, B, C⟩ ⟨e, ⟨u0, u1⟩, ⟨v0, v1⟩, -, -⟩ hg hf
      simp only [Set.mem_ofPred_eq] at e hg hf ⊢
      have b0 : B = 1 / 2 := by have := abs_nonneg (B - 1 / 2); have := abs_nonneg C; linarith [abs_eq_zero.1 (by linarith : |B - 1 / 2| = 0)]
      have c0 : C = 0 := by have := abs_nonneg (B - 1 / 2); have := abs_nonneg C; exact abs_eq_zero.1 (by linarith)
      subst b0; subst c0
      rw [half_div, zero_rpow h0.ne', Pc_eq h0 h1 ⟨u0, u1⟩, Pc_eq h0 h1 ⟨v0, v1⟩, Pc_eq h0 h1 cc_mem] at hf
      have p : (0:ℝ) < (1 / 2) ^ γ := by positivity
      have hf : Ph γ v * Ph γ u ≤ Ph γ cc * Ph γ cc := by
        have : (1 / 2 : ℝ) ^ γ * (Ph γ v * Ph γ u) ≤ (1 / 2) ^ γ * (Ph γ cc * Ph γ cc) := by linarith
        exact le_of_mul_le_mul_left this p
      have := one_front h0 h1 ⟨u0, u1⟩ ⟨v0, v1⟩ e
      have t := tt_pos h0 h1
      have q := Ph_pos h0 h1 cc_mem
      have uv : (u - v) ^ 2 = 0 := by
        by_contra hn
        have : 0 < (u - v) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hn)
        have : 0 < Ph γ cc ^ 2 * tt γ * (u - v) ^ 2 := by positivity
        nlinarith
      have : u = v := by nlinarith [pow_eq_zero_iff (two_ne_zero) |>.1 uv]
      subst this
      have : u = cc := by nlinarith [cc_sq]
      rw [this]; simpa using hρ)
  refine ⟨min (1 / 8) (η / 2), by positivity, fun B C hB hC hCr => ?_⟩
  have m1 := min_le_left (1 / 8) (η / 2); have m2 := min_le_right (1 / 8) (η / 2)
  obtain ⟨b1, b2⟩ := abs_lt.1 hB
  have b0 : 0 < B := by linarith
  have cr : 3 / 4 > cc := c2
  have c7 : (7:ℝ) / 10 < cc := by nlinarith [cc_sq, cc_pos]
  obtain ⟨u1, u2⟩ := us_mem h0 h1 b0 hC (by linarith)
  have mn := us_min h0 h1 b0 hC (by linarith) (u := cc) (by linarith) (by linarith)
  set u := us γ B C
  have up : 0 < u := b0.trans u1
  have wm : B / u ∈ Icc (0:ℝ) 1 := ⟨by positivity, by rw [div_le_one up]; exact u1.le⟩
  have bm : B / cc ∈ Icc (0:ℝ) 1 := ⟨by positivity, by rw [div_le_one c3]; linarith⟩
  refine H (u, B / u, B, C) ⟨by simp only [Set.mem_ofPred_eq]; field_simp, ⟨up.le, by linarith⟩, wm, ⟨b0.le, by linarith⟩, hC.le, by linarith⟩ ?_ ?_
  · simp only [abs_of_pos hC]; linarith
  · simp only
    rw [Pc_eq h0 h1 wm, Pc_eq h0 h1 ⟨up.le, by linarith⟩, Pc_eq h0 h1 bm, Pc_eq h0 h1 cc_mem]
    unfold cut at mn
    have a1 := lo_nonneg h0 h1 hC (u := 1 - u) (by linarith) (by linarith)
    have a2 : lo γ C (1 - cc) ≤ C ^ γ := by
      unfold lo
      have q1 := Ph_le h0 h1 (u := C / (1 - cc)) ⟨div_nonneg hC.le (by linarith), by rw [div_le_one (by linarith)]; linarith⟩
      have q2 := Ph_le h0 h1 (u := 1 - cc) ⟨by linarith, by linarith⟩
      have q3 := Ph_pos h0 h1 (u := 1 - cc) ⟨by linarith, by linarith⟩
      exact mul_le_of_le_one_right (rpow_nonneg hC.le _) (mul_le_one₀ q1 q3.le q2)
    unfold lo at mn a1 a2
    linarith

/-- The best division moves in proportion to the armies. -/
theorem half_lip : ∃ L > 0, ∃ r > 0, ∀ B C B' C' : ℝ, |B - 1 / 2| < r → 0 < C → C < r → |B' - 1 / 2| < r → 0 < C' → C' < r →
    |us γ B' C' - us γ B C| ≤ L * (|B - B'| + |C - C'| + |C ^ γ - C' ^ γ|) := by
  have c1 := cc_half; have c2 := cc_lt; have c3 := cc_pos
  have c7 : (7:ℝ) / 10 < cc := by nlinarith [cc_sq, cc_pos]
  set μ := min (Ph γ cc ^ 2 * tt γ / 2) (γ * (1 - γ) / 8) with hμ
  have F0' : 0 < Ph γ cc ^ 2 * tt γ := mul_pos (pow_pos (Ph_pos h0 h1 cc_mem) 2) (tt_pos h0 h1)
  have k : 0 < γ * (1 - γ) := mul_pos h0 (by linarith)
  have m0 : 0 < μ := lt_min (by positivity) (by positivity)
  have p : (0:ℝ) < (1 / 2) ^ γ := by positivity
  obtain ⟨L, L0, r1, hr1, H⟩ := argmin_lip (F := fun q : ℝ × ℝ × ℝ × ℝ => cutl γ q.2.1 q.1 q.2.2.1 q.2.2.2) (u0 := cc) (p0 := (1 / 2, 0, 0))
    (cutl_cd (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by norm_num) (by norm_num; linarith) (by norm_num; linarith) (by norm_num) (by norm_num))
    (c := (1 / 2) ^ γ * μ) (r0 := 1 / 20) (by positivity) (by norm_num) (by
      intro δ hδ
      obtain ⟨d1, d2⟩ := abs_lt.1 hδ
      have g := limit_growth h0 h1 (y := 0) (δ := δ) (by norm_num) hδ
      have v : ∀ u, 1 / 2 < u → cutl γ (1 / 2) u 0 0 = (1 / 2) ^ γ * (Ph γ (1 / 2 / u) * Ph γ u) := fun u hu => by
        unfold cutl; rw [front_ph (by norm_num) hu]; ring
      simp only
      rw [v _ (by linarith), v _ (by linarith), v _ (by linarith), half_div]
      rw [add_zero, sub_zero, Ph_half, ← hμ] at g
      have : μ * δ ^ 2 ≤ Ph γ (1 / 2 / (cc + δ)) * Ph γ (cc + δ) + Ph γ (1 / 2 / (cc - δ)) * Ph γ (cc - δ) - 2 * (Ph γ cc * Ph γ cc) := by linarith
      have := mul_le_mul_of_nonneg_left this p.le
      linarith)
  obtain ⟨r2, hr2, H2⟩ := half_near h0 h1 (ρ := min r1 (1 / 20)) (by positivity)
  set ρ := min (min r1 (1 / 20)) r2 with hρ
  have ρ0 : 0 < ρ := by positivity
  have n1 : ρ ≤ min r1 (1 / 20) := min_le_left _ _
  have n2 : ρ ≤ r2 := min_le_right _ _
  have n3 := min_le_left r1 (1 / 20); have n4 := min_le_right r1 (1 / 20)
  refine ⟨L, L0, min ρ (ρ ^ (1 / γ)), by positivity, fun B C B' C' hB hC hCr hB' hC' hCr' => ?_⟩
  have m1 := min_le_left ρ (ρ ^ (1 / γ)); have m2 := min_le_right ρ (ρ ^ (1 / γ))
  have tl : ∀ {C : ℝ}, 0 < C → C < min ρ (ρ ^ (1 / γ)) → C ^ γ < ρ := fun {C} h h' => by
    have : C ^ γ < (ρ ^ (1 / γ)) ^ γ := rpow_lt_rpow h.le (by linarith) h0
    rwa [← rpow_mul ρ0.le, one_div_mul_cancel h0.ne', rpow_one] at this
  have w1 := H2 B C (by linarith) hC (by linarith)
  have w2 := H2 B' C' (by linarith) hC' (by linarith)
  obtain ⟨b1, b2⟩ := abs_lt.1 hB; obtain ⟨b1', b2'⟩ := abs_lt.1 hB'
  obtain ⟨d1, d2⟩ := abs_lt.1 w1; obtain ⟨d1', d2'⟩ := abs_lt.1 w2
  have np : ∀ {B C : ℝ}, |B - 1 / 2| < min ρ (ρ ^ (1 / γ)) → 0 < C → C < min ρ (ρ ^ (1 / γ)) → ‖((B, C, C ^ γ) : ℝ × ℝ × ℝ) - (1 / 2, 0, 0)‖ < r1 := by
    intro B C h h' h''
    have := tl h' h''
    simp only [Prod.mk_sub_mk, Prod.norm_def, Real.norm_eq_abs, sub_zero, max_lt_iff, abs_of_pos h', abs_of_pos (rpow_pos_of_pos h' γ)]
    exact ⟨by linarith, by linarith, by linarith⟩
  have key := H (us γ B C) (us γ B' C') (B, C, C ^ γ) (B', C', C' ^ γ) (by linarith) (by linarith) (np hB hC hCr) (np hB' hC' hCr')
    (by
      simp only
      obtain ⟨u1, u2⟩ := us_mem h0 h1 (by linarith : 0 < B) hC (by linarith)
      rw [cutl_eq h0 (by linarith) hC u1.le u2.le, cutl_eq h0 (by linarith) hC (by linarith) (by linarith)]
      exact us_min h0 h1 (by linarith) hC (by linarith) (by linarith) (by linarith))
    (by
      simp only
      obtain ⟨u1, u2⟩ := us_mem h0 h1 (by linarith : 0 < B') hC' (by linarith)
      rw [cutl_eq h0 (by linarith) hC' u1.le u2.le, cutl_eq h0 (by linarith) hC' (by linarith) (by linarith)]
      exact us_min h0 h1 (by linarith) hC' (by linarith) (by linarith) (by linarith))
  refine key.trans (mul_le_mul_of_nonneg_left ?_ L0.le)
  simp only [Prod.mk_sub_mk, Prod.norm_def, Real.norm_eq_abs]
  have a1 := abs_nonneg (B - B'); have a2 := abs_nonneg (C - C'); have a3 := abs_nonneg (C ^ γ - C' ^ γ)
  exact max_le (by linarith) (max_le (by linarith) (by linarith))

set_option maxHeartbeats 1000000 in
/-- The strict inequalities behind `half_Rd`, near the limit. -/
theorem half_ev : ∀ᶠ p : ℝ × ℝ × ℝ × ℝ in 𝓝 ((cc, 1 / 2, 0, 0) : ℝ × ℝ × ℝ × ℝ),
      1 - p.2.1 - p.2.2.1 < 1 - cutl γ p.2.1 p.1 p.2.2.1 p.2.2.2 ∧
      (1 - p.2.1 - p.2.2.1) ^ γ / (p.2.2.2 + (1 - p.2.1 - p.2.2.1) ^ γ) * ((1 - p.2.1) ^ γ / (p.2.1 ^ γ + (1 - p.2.1) ^ γ)) < 1 - cutl γ p.2.1 p.1 p.2.2.1 p.2.2.2 ∧
      (1 - p.2.1 - p.2.2.1) ^ γ / (p.2.1 ^ γ + (1 - p.2.1 - p.2.2.1) ^ γ) * ((1 - p.2.2.1) ^ γ / (p.2.2.2 + (1 - p.2.2.1) ^ γ)) < 1 - cutl γ p.2.1 p.1 p.2.2.1 p.2.2.2 ∧
      p.2.1 ^ γ * p.1 ^ γ / (p.2.1 ^ γ + (p.1 - p.2.1) ^ γ) * Ph γ p.1 <
        p.2.1 ^ γ / (p.2.1 ^ γ + (1 - p.2.1 - p.2.2.1) ^ γ) * ((1 - p.2.2.1) ^ γ / (p.2.2.2 + (1 - p.2.2.1) ^ γ)) ∧
      2 * (1 / (p.2.2.2 + (1 - p.2.1 - p.2.2.1) ^ γ) * ((1 - p.2.1) ^ γ / (p.2.1 ^ γ + (1 - p.2.1) ^ γ))) <
        (1 - p.1) ^ γ / (p.2.2.2 + (1 - p.1 - p.2.2.1) ^ γ) * Ph γ p.1 + 1 / (p.2.2.2 + (1 - p.2.2.1) ^ γ) ∧
      (1 - p.1) ^ γ / (p.2.2.2 + (1 - p.1 - p.2.2.1) ^ γ) * Ph γ p.1 < 1 / (p.2.2.2 + (1 - p.2.2.1) ^ γ) ∧
      1 / (p.2.2.2 + (1 - p.2.1 - p.2.2.1) ^ γ) * ((1 - p.2.1) ^ γ / (p.2.1 ^ γ + (1 - p.2.1) ^ γ)) <
        (1 - p.1) ^ γ / (p.2.2.2 + (1 - p.1 - p.2.2.1) ^ γ) * Ph γ p.1 := by
  have cp : Continuous fun t : ℝ => t ^ γ := continuous_rpow_const h0.le
  have c1 := cc_half; have c2 := cc_lt; have c3 := cc_pos
  have k0 := kk_pos (γ := γ); have k1 := kk_lt h1; have k2 := kk_half h0
  have g1 := Phc_gt h0 h1; have g2 := Phc_lt h0 h1
  have h : (0:ℝ) < (1 / 2) ^ γ := by positivity
  have hk : (1 / 2 : ℝ) ^ γ = 1 / (2 * kk γ) := half_pow
  have oc : 0 < (1 - cc) ^ γ := rpow_pos_of_pos (by linarith) γ
  set a : ℝ × ℝ × ℝ × ℝ := (cc, 1 / 2, 0, 0) with ha
  -- the six quantities, as functions of `u, B, C, τ`
  have oneh : (1:ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have cPh : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ => Ph γ p.1) a := ContinuousAt.comp_of_eq (f := fun p : ℝ × ℝ × ℝ × ℝ => p.1) (Ph_cont h0 h1 cc_mem) (by fun_prop) rfl
  have cl : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ => cutl γ p.2.1 p.1 p.2.2.1 p.2.2.2) a :=
    (cutl_cd (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by simp [a]) (by simp only [a]; linarith) (by simp only [a]; linarith) (by simp [a]) (by simp [a])).continuousAt
  have hw : 0 < (cc - 1 / 2) ^ γ := rpow_pos_of_pos (by linarith) γ
  have cb : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ => p.2.1 ^ γ * p.1 ^ γ / (p.2.1 ^ γ + (p.1 - p.2.1) ^ γ) * Ph γ p.1) a :=
    (ca_div (by fun_prop) (by fun_prop) (by simp only [a]; positivity)).mul cPh
  have ce : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ => (1 - p.1) ^ γ / (p.2.2.2 + (1 - p.1 - p.2.2.1) ^ γ) * Ph γ p.1) a :=
    (ca_div (by fun_prop) (by fun_prop) (by simp only [a, sub_zero]; positivity)).mul cPh
  have c1C : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ => (1 - p.2.2.1) ^ γ / (p.2.2.2 + (1 - p.2.2.1) ^ γ)) a :=
    ca_div (by fun_prop) (by fun_prop) (by simp [a])
  have cu : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ => 1 / (p.2.2.2 + (1 - p.2.2.1) ^ γ)) a := ca_div (by fun_prop) (by fun_prop) (by simp [a])
  have cX : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ => 1 / (p.2.2.2 + (1 - p.2.1 - p.2.2.1) ^ γ)) a :=
    ca_div (by fun_prop) (by fun_prop) (by simp only [a, sub_zero, oneh]; positivity)
  have cX' : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ => (1 - p.2.1 - p.2.2.1) ^ γ / (p.2.2.2 + (1 - p.2.1 - p.2.2.1) ^ γ)) a :=
    ca_div (by fun_prop) (by fun_prop) (by simp only [a, sub_zero, oneh]; positivity)
  have cB : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ => (1 - p.2.1) ^ γ / (p.2.1 ^ γ + (1 - p.2.1) ^ γ)) a :=
    ca_div (by fun_prop) (by fun_prop) (by simp only [a, oneh]; positivity)
  have cXB : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ => (1 - p.2.1 - p.2.2.1) ^ γ / (p.2.1 ^ γ + (1 - p.2.1 - p.2.2.1) ^ γ)) a :=
    ca_div (by fun_prop) (by fun_prop) (by simp only [a, sub_zero, oneh]; positivity)
  have cBX : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ => p.2.1 ^ γ / (p.2.1 ^ γ + (1 - p.2.1 - p.2.2.1) ^ γ)) a :=
    ca_div (by fun_prop) (by fun_prop) (by simp only [a, sub_zero, oneh]; positivity)
  -- values at the limit
  have vl : (1 / 2 : ℝ) ^ γ * cc ^ γ / ((1 / 2) ^ γ + (cc - 1 / 2) ^ γ) * Ph γ cc = Ph γ cc ^ 2 / (2 * kk γ) := by
    rw [front_ph (by norm_num) c1, half_div, hk]; ring
  have lt : Ph γ cc ^ 2 / (2 * kk γ) < 1 / 2 := by rw [div_lt_iff₀ (by positivity)]; linarith
  have hh : (1 / 2 : ℝ) ^ γ / ((1 / 2) ^ γ + (1 / 2) ^ γ) = 1 / 2 := by field_simp; norm_num
  have i1 : 1 / (1 / 2 : ℝ) ^ γ = 2 * kk γ := by rw [hk, one_div_one_div]
  have P1 : Ph γ cc < 1 := by nlinarith
  have vc : cutl γ (1 / 2) cc 0 0 = Ph γ cc ^ 2 / (2 * kk γ) := by unfold cutl; rw [vl]; ring
  have vp : (1 - cc) ^ γ / (0 + (1 - cc - 0) ^ γ) * Ph γ cc = Ph γ cc := by rw [sub_zero, zero_add, div_self oc.ne', one_mul]
  refine ContinuousAt.eventually_lt (by fun_prop) (continuousAt_const.sub cl) ?_ |>.and ?_
  · simp only [a, Pi.sub_apply, Pi.mul_apply, Pi.add_apply]; rw [vc]; linarith
  refine ContinuousAt.eventually_lt (cX'.mul cB) (continuousAt_const.sub cl) ?_ |>.and ?_
  · simp only [a, Pi.sub_apply, Pi.mul_apply, Pi.add_apply]; rw [vc, sub_zero, oneh, hh, zero_add, div_self h.ne']; linarith
  refine ContinuousAt.eventually_lt (cXB.mul c1C) (continuousAt_const.sub cl) ?_ |>.and ?_
  · simp only [a, Pi.sub_apply, Pi.mul_apply, Pi.add_apply]; rw [vc, sub_zero, oneh, hh, sub_zero, one_rpow]; linarith
  refine ContinuousAt.eventually_lt cb (cBX.mul c1C) ?_ |>.and ?_
  · simp only [a, Pi.sub_apply, Pi.mul_apply, Pi.add_apply]; rw [vl, sub_zero, oneh, hh, sub_zero, one_rpow]; linarith
  refine ContinuousAt.eventually_lt (continuousAt_const.mul (cX.mul cB)) (ce.add cu) ?_ |>.and ?_
  · simp only [a, Pi.sub_apply, Pi.mul_apply, Pi.add_apply]; rw [vp, sub_zero, oneh, hh, zero_add, i1, sub_zero, one_rpow]; linarith
  refine ContinuousAt.eventually_lt ce cu ?_ |>.and ?_
  · simp only [a, Pi.sub_apply, Pi.mul_apply, Pi.add_apply]; rw [vp, sub_zero, one_rpow]; linarith
  · refine ContinuousAt.eventually_lt (cX.mul cB) ce ?_
    simp only [a, Pi.sub_apply, Pi.mul_apply, Pi.add_apply]; rw [vp, sub_zero, oneh, hh, zero_add, i1]; linarith

/-- Everything that decides who attacks. -/
theorem half_Rd : ∃ r > 0, ∀ B C : ℝ, |B - 1 / 2| < r → 0 < C → C < r →
    Rd (tullock γ) (1 - B - C) C B (1 - cut γ B C (us γ B C)) (lo γ C (1 - us γ B C)) (lo γ B (us γ B C)) ∧ ae (tullock γ) (1 - B - C) C B < lo γ C (1 - us γ B C) := by
  have c1 := cc_half; have c2 := cc_lt; have c3 := cc_pos
  obtain ⟨r1, hr1, H1⟩ := Metric.eventually_nhds_iff.1 (half_ev h0 h1)
  obtain ⟨r2, hr2, H2⟩ := half_near h0 h1 hr1
  set ρ := min (min r1 r2) (1 / 20) with hρ
  have ρ0 : 0 < ρ := by positivity
  have n1 : ρ ≤ min r1 r2 := min_le_left _ _
  have n2 : ρ ≤ 1 / 20 := min_le_right _ _
  have n3 := min_le_left r1 r2; have n4 := min_le_right r1 r2
  refine ⟨min ρ (ρ ^ (1 / γ)), by positivity, fun B C hB hC hCr => ?_⟩
  have m1 := min_le_left ρ (ρ ^ (1 / γ)); have m2 := min_le_right ρ (ρ ^ (1 / γ))
  have tl : C ^ γ < ρ := by
    have : C ^ γ < (ρ ^ (1 / γ)) ^ γ := rpow_lt_rpow hC.le (by linarith) h0
    rwa [← rpow_mul ρ0.le, one_div_mul_cancel h0.ne', rpow_one] at this
  have τ0 := rpow_pos_of_pos hC γ
  obtain ⟨b1, b2⟩ := abs_lt.1 hB
  have B0 : 0 < B := by linarith
  have BC : B + C < 1 := by linarith
  have X0 : 0 < 1 - B - C := by linarith
  obtain ⟨u1, u2⟩ := us_mem h0 h1 B0 hC BC
  have near := H2 B C (by linarith) hC (by linarith)
  have E := H1 (y := (us γ B C, B, C, C ^ γ)) (by
    simp only [Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff, abs_of_pos hC, abs_of_pos τ0]
    exact ⟨near, by linarith, by linarith, by linarith⟩)
  simp only at E
  rw [cutl_eq h0 B0 hC u1.le u2.le, ← lo_eq h0 B0 u1.le] at E
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := E
  set u := us γ B C with hu
  have py : lo γ C (1 - u) = C ^ γ * ((1 - u) ^ γ / (C ^ γ + (1 - u - C) ^ γ) * Ph γ u) := by
    rw [lo_eq h0 hC (by linarith), Ph_symm]; ring
  have pX := rpow_pos_of_pos X0 γ
  have pB := rpow_pos_of_pos B0 γ
  have p1C := rpow_pos_of_pos (by linarith : 0 < 1 - C) γ
  have p1B := rpow_pos_of_pos (by linarith : 0 < 1 - B) γ
  have s1 : 1 - B - C + C = 1 - B := by ring
  have s2 : 1 - B - C + B = 1 - C := by ring
  have a1 : am (tullock γ) (1 - B - C) C B = (1 - B - C) ^ γ / (C ^ γ + (1 - B - C) ^ γ) * ((1 - B) ^ γ / (B ^ γ + (1 - B) ^ γ)) := by
    unfold am win; simp only [tullock_app]; rw [s1]; field_simp; ring
  have a2 : am (tullock γ) (1 - B - C) B C = (1 - B - C) ^ γ / (B ^ γ + (1 - B - C) ^ γ) * ((1 - C) ^ γ / (C ^ γ + (1 - C) ^ γ)) := by
    unfold am win; simp only [tullock_app]; rw [s2]; field_simp; ring
  have a3 : ae (tullock γ) (1 - B - C) B C = B ^ γ / (B ^ γ + (1 - B - C) ^ γ) * ((1 - C) ^ γ / (C ^ γ + (1 - C) ^ γ)) := by
    unfold ae win; simp only [tullock_app]; rw [show B + (1 - B - C) = 1 - C by ring]; ring
  have a4 : ae (tullock γ) (1 - B - C) C B = C ^ γ * (1 / (C ^ γ + (1 - B - C) ^ γ) * ((1 - B) ^ γ / (B ^ γ + (1 - B) ^ γ))) := by
    unfold ae win; simp only [tullock_app]; rw [show C + (1 - B - C) = 1 - B by ring]; ring
  have a5 : ah (tullock γ) (1 - B - C) B C = C ^ γ * (1 / (C ^ γ + (1 - C) ^ γ)) := by
    unfold ah win; simp only [tullock_app]; rw [s2]; ring
  have hp : ae (tullock γ) (1 - B - C) C B < lo γ C (1 - u) := by rw [a4, py]; exact mul_lt_mul_of_pos_left e7 τ0
  obtain ⟨ex, b⟩ := us_row h0 h1 X0 hC B0 (by ring)
  rw [us_symm h0 h1 B0 hC BC, ← hu, cut_symm, sub_sub_cancel] at b
  refine ⟨⟨by ring, ex, b, e1, by rw [a1]; exact e2, by rw [a2]; exact e3, by rw [a3]; exact e4, ?_, ?_⟩, hp⟩
  · rw [a4, a5, py]; have := mul_lt_mul_of_pos_left e5 τ0; linarith
  · rw [a5, py]; exact (mul_lt_mul_of_pos_left e6 τ0).le

theorem aa_eq (hB : 0 < B) (hC : 0 < C) (h : B + C < 1) {u : ℝ} (hu : B ≤ u) (hu' : u ≤ 1 - C) :
    1 - aa γ B u C (C ^ γ) = (1 - cut γ B C u + am (tullock γ) (1 - B - C) B C) / 2 := by
  have pB := rpow_pos_of_pos hB γ; have pC := rpow_pos_of_pos hC γ
  have pX := rpow_pos_of_pos (by linarith : 0 < 1 - B - C) γ
  have p1C := rpow_pos_of_pos (by linarith : 0 < 1 - C) γ
  have a2 : am (tullock γ) (1 - B - C) B C = (1 - B - C) ^ γ / ((1 - B - C) ^ γ + B ^ γ) * ((1 - C) ^ γ / (C ^ γ + (1 - C) ^ γ)) := by
    unfold am win; simp only [tullock_app]; rw [show 1 - B - C + B = 1 - C by ring]; field_simp; ring
  unfold aa; rw [cutl_eq h0 hB hC hu hu', a2]; ring

/-- **The payoffs** of the middle ruler and of the dust ruler. -/
theorem half_val : ∃ r > 0, ∀ B C : ℝ, |B - 1 / 2| < r → 0 < C → C < r → ∀ {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c : Config V} {x y z : V}
    {K : Config V → Finset V → Set (V → ℝ)} {w : V → ℝ}, Sys M K → Nice M → M.f = tullock γ → Good c → Row M c x y z (1 - B - C) C B → w ∈ K c ∅ →
    w x = 1 - aa γ B (us γ B C) C (C ^ γ) ∧ w y = (lo γ C (1 - us γ B C) + ph γ C) / 2 := by
  obtain ⟨r, hr, H⟩ := half_Rd h0 h1
  refine ⟨min r (1 / 4), by positivity, fun B C hB hC hCr V _ _ M c x y z K w hS hM hf hc h hw => ?_⟩
  have m1 := min_le_left r (1 / 4); have m2 := min_le_right r (1 / 4)
  obtain ⟨b1, b2⟩ := abs_lt.1 hB
  obtain ⟨R, hp⟩ := H B C (by linarith) hC (by linarith)
  obtain ⟨u1, u2⟩ := us_mem h0 h1 (by linarith : 0 < B) hC (by linarith)
  rw [← hf] at R hp
  have := R.U hS hM hc h hp hw
  rw [hf] at this
  refine ⟨by rw [this.1, aa_eq h0 h1 (by linarith) hC (by linarith) u1.le u2.le], ?_⟩
  rw [this.2.1, ah_eq (by ring) hC]; rfl

end

end SR05
