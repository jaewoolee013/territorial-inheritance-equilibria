/- SR05O: the tie of the middle ruler between leaving the third neighbour alone and attacking him: where it is, and that it is single. -/
import SR05K

open Finset

set_option linter.unusedSectionVars false

namespace SR05

open Real SR01 SR03 SR04
open Set (Icc)
open Filter Topology

variable {γ B C X Y Z : ℝ}

/-- The loss with two equal halves when the third neighbour is not beaten. -/
noncomputable def L0 (γ ε C : ℝ) : ℝ :=
  fC γ C (C ^ γ) + ε ^ γ * S0 γ ((1 - C) / 2) (us γ ((1 - C) / 2) C) ((1 - C) / 2) (us γ ((1 - C) / 2) C) ε (ε ^ γ) C (C ^ γ)

/-- The loss with two equal halves when the third neighbour is beaten. -/
noncomputable def L1 (γ ε C : ℝ) : ℝ := ε ^ γ * S1 γ ((1 - C) / 2) ((1 - C) / 2) ε (ε ^ γ) C (C ^ γ)

section
variable (h0 : 0 < γ) (h1 : γ < 1)
include h0 h1

/-- For dust armies the powers differ more than the armies. -/
theorem pow_gap : ∃ r > 0, ∀ C C' : ℝ, 0 < C → C ≤ C' → C' < r → C' - C ≤ C' ^ γ - C ^ γ := by
  have h2 : 0 < 1 - γ := by linarith
  refine ⟨γ ^ (1 / (1 - γ)), by positivity, fun C C' hC h hr => ?_⟩
  have C0 : 0 < C' := by linarith
  have g : C' ^ (1 - γ) ≤ γ := by
    have : C' ^ (1 - γ) ≤ (γ ^ (1 / (1 - γ))) ^ (1 - γ) := rpow_le_rpow C0.le hr.le h2.le
    rwa [← rpow_mul h0.le, one_div_mul_cancel h2.ne', rpow_one] at this
  have p := rpow_pos_of_pos C0 γ
  have a := rpow_one_add_le_one_add_mul_self (s := C / C' - 1) (p := γ) (by have := div_pos hC C0; linarith) h0.le h1.le
  rw [show 1 + (C / C' - 1) = C / C' by ring, div_rpow hC.le C0.le, div_le_iff₀ p] at a
  have e : C' = C' ^ γ * C' ^ (1 - γ) := by rw [← rpow_add C0]; simp
  have f : C' ^ γ * (C' - C) * γ ≥ (C' - C) * C' := by
    calc (C' - C) * C' = (C' - C) * (C' ^ γ * C' ^ (1 - γ)) := by rw [← e]
      _ ≤ (C' - C) * (C' ^ γ * γ) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g p.le) (by linarith)
      _ = _ := by ring
  have : C' * (C' - C) ≤ C' * (C' ^ γ - C ^ γ) := by
    have e2 : (1 + γ * (C / C' - 1)) * C' ^ γ * C' = C' ^ γ * C' - γ * C' ^ γ * (C' - C) := by field_simp; ring
    have := mul_le_mul_of_nonneg_right a C0.le
    rw [e2] at this; nlinarith
  exact le_of_mul_le_mul_left this C0

/-- The duel at the end. -/
theorem fC_gap : ∃ r > 0, ∀ C C' : ℝ, 0 < C → C ≤ C' → C' < r → (C' ^ γ - C ^ γ) / 2 ≤ fC γ C' (C' ^ γ) - fC γ C (C ^ γ) ∧
    fC γ C' (C' ^ γ) - fC γ C (C ^ γ) ≤ 4 * (C' ^ γ - C ^ γ) := by
  obtain ⟨r1, hr1, H1⟩ := pow_gap h0 h1
  refine ⟨min r1 (min ((1 / 16) ^ (1 / γ)) (1 / 16)), by positivity, fun C C' hC h hr => ?_⟩
  have m1 := min_le_left r1 (min ((1 / 16) ^ (1 / γ)) (1 / 16)); have m2 := (min_le_right r1 (min ((1 / 16) ^ (1 / γ)) (1 / 16))).trans (min_le_left _ _)
  have m3 := (min_le_right r1 (min ((1 / 16) ^ (1 / γ)) (1 / 16))).trans (min_le_right _ _)
  have C0 : 0 < C' := by linarith
  have g := H1 C C' hC h (by linarith)
  have τd : C' ^ γ < 1 / 16 := by
    have : C' ^ γ < ((1 / 16 : ℝ) ^ (1 / γ)) ^ γ := rpow_lt_rpow C0.le (by linarith) h0
    rwa [← rpow_mul (by norm_num), one_div_mul_cancel h0.ne', rpow_one] at this
  have p := rpow_pos_of_pos hC γ
  have mono : C ^ γ ≤ C' ^ γ := rpow_le_rpow hC.le h h0.le
  have near : ∀ {C : ℝ}, 0 < C → C < 1 / 16 → 15 / 16 ≤ (1 - C) ^ γ ∧ (1 - C) ^ γ ≤ 1 := fun {C} a b => by
    refine ⟨?_, rpow_le_one (by linarith) (by linarith) h0.le⟩
    have := rpow_le_rpow_of_exponent_ge (by linarith : 0 < 1 - C) (by linarith) h1.le
    rw [rpow_one] at this; linarith
  obtain ⟨g1, g2⟩ := near hC (by linarith)
  obtain ⟨g1', g2'⟩ := near C0 (by linarith)
  have dn : (1 - C') ^ γ ≤ (1 - C) ^ γ := rpow_le_rpow (by linarith) (by linarith) h0.le
  -- the large army shrinks slowly
  have up : (1 - C) ^ γ - (1 - C') ^ γ ≤ 2 * (C' - C) := by
    have q : 0 < 1 - C' := by linarith
    have pq := rpow_pos_of_pos q γ
    have b00 : 0 ≤ (C' - C) / (1 - C') := div_nonneg (by linarith) q.le
    have a := rpow_one_add_le_one_add_mul_self (s := (C' - C) / (1 - C')) (p := γ) (by linarith) h0.le h1.le
    rw [show 1 + (C' - C) / (1 - C') = (1 - C) / (1 - C') by field_simp; ring, div_rpow (by linarith) q.le, div_le_iff₀ pq] at a
    have b : (C' - C) / (1 - C') ≤ 2 * (C' - C) := by rw [div_le_iff₀ q]; nlinarith
    have b0 : 0 ≤ (C' - C) / (1 - C') := div_nonneg (by linarith) q.le
    have : γ * ((C' - C) / (1 - C')) * (1 - C') ^ γ ≤ 2 * (C' - C) := by
      have := mul_le_of_le_one_left b0 h1.le
      have : γ * ((C' - C) / (1 - C')) * (1 - C') ^ γ ≤ γ * ((C' - C) / (1 - C')) := mul_le_of_le_one_right (mul_nonneg h0.le b0) g2'
      linarith
    linarith
  unfold fC
  set τ := C ^ γ; set τ' := C' ^ γ; set G := (1 - C) ^ γ; set G' := (1 - C') ^ γ
  have e : τ' / (τ' + G') - τ / (τ + G) = ((τ' - τ) * G + τ * (G - G')) / ((τ' + G') * (τ + G)) := by
    have : 0 < τ' + G' := by linarith
    have : 0 < τ + G := by linarith
    field_simp; ring
  have den : 0 < (τ' + G') * (τ + G) := by have : 0 < τ' + G' := by linarith
                                           have : 0 < τ + G := by linarith
                                           positivity
  have d1 : (τ' + G') * (τ + G) ≤ 5 / 4 := by nlinarith
  have d2 : 3 / 4 ≤ (τ' + G') * (τ + G) := by nlinarith
  rw [e]
  constructor
  · rw [le_div_iff₀ den]
    have : 0 ≤ τ * (G - G') := mul_nonneg p.le (by linarith)
    nlinarith
  · rw [div_le_iff₀ den]
    have : τ * (G - G') ≤ τ * (2 * (τ' - τ)) := mul_le_mul_of_nonneg_left (by linarith) p.le
    nlinarith

/-- The scaled losses move slowly and are near their limits. -/
theorem S_lip {ρ : ℝ} (hρ : 0 < ρ) : ∃ M > 0, ∃ r > 0, ∀ ε C C' : ℝ, 0 < ε → ε < r → 0 < C → C ≤ C' → C' < r →
    |S0 γ ((1 - C') / 2) (us γ ((1 - C') / 2) C') ((1 - C') / 2) (us γ ((1 - C') / 2) C') ε (ε ^ γ) C' (C' ^ γ) -
      S0 γ ((1 - C) / 2) (us γ ((1 - C) / 2) C) ((1 - C) / 2) (us γ ((1 - C) / 2) C) ε (ε ^ γ) C (C ^ γ)| ≤ M * (C' ^ γ - C ^ γ) ∧
    |S1 γ ((1 - C') / 2) ((1 - C') / 2) ε (ε ^ γ) C' (C' ^ γ) - S1 γ ((1 - C) / 2) ((1 - C) / 2) ε (ε ^ γ) C (C ^ γ)| ≤ M * (C' ^ γ - C ^ γ) ∧
    |S0 γ ((1 - C) / 2) (us γ ((1 - C) / 2) C) ((1 - C) / 2) (us γ ((1 - C) / 2) C) ε (ε ^ γ) C (C ^ γ) - (Ph γ cc ^ 2 + kk γ)| < ρ ∧
    |S1 γ ((1 - C) / 2) ((1 - C) / 2) ε (ε ^ γ) C (C ^ γ) - 2 * kk γ| < ρ := by
  obtain ⟨L, L0', r1, hr1, H1⟩ := half_lip h0 h1
  obtain ⟨M0, hM0, r2, hr2, H2⟩ := lip_near (F0_cd (γ := γ))
  obtain ⟨M1, hM1, r3, hr3, H3⟩ := lip_near (F1_cd (γ := γ))
  obtain ⟨r4, hr4, H4⟩ := pow_gap h0 h1
  -- limits
  have at0 : F0 γ a7 = Ph γ cc ^ 2 + kk γ := by
    have c1 := cc_half; have c2 := cc_lt
    unfold F0 S0 fC a7
    simp only [zero_div, sub_zero, zero_mul, add_zero]
    rw [base_val (by norm_num) (by linarith) (by linarith), half_div, Ph_half]; ring
  have at1 : F1 γ 0 = 2 * kk γ := by
    have p : (0:ℝ) < (1 / 2) ^ γ := by positivity
    have q : ∀ A X : ℝ, 0 < A → 1 / A * (A * X) = X := fun A X h => by field_simp
    unfold F1 S1
    simp only [Prod.fst_zero, Prod.snd_zero, zero_div, sub_zero, zero_mul, add_zero, fC_self]
    unfold pr ph
    simp only [sub_zero, zero_add]
    rw [q _ _ p, Ph_half]; ring
  have cF0 := Metric.continuousAt_iff.1 (F0_cd (γ := γ)).continuousAt ρ hρ
  have cF1 := Metric.continuousAt_iff.1 (F1_cd (γ := γ)).continuousAt ρ hρ
  obtain ⟨r5, hr5, H5⟩ := cF0
  obtain ⟨r6, hr6, H6⟩ := cF1
  set r7 := min (min (min r1 r2) (min r3 r4)) (min (min r5 r6) (1 / 8)) with hr7
  have r70 : 0 < r7 := by positivity
  have n1 : r7 ≤ r1 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have n2 : r7 ≤ r2 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have n3 : r7 ≤ r3 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have n4 : r7 ≤ r4 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have n5 : r7 ≤ r5 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have n6 : r7 ≤ r6 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have n7 : r7 ≤ 1 / 8 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨r8, hr8, H8⟩ := half_near h0 h1 r70
  refine ⟨M0 * (L * 3 + 1) + M1, by positivity, min (min r7 r8) (r7 ^ (1 / γ)), by positivity, fun ε C C' hε hεr hC hCC hCr => ?_⟩
  have m1 := (min_le_left (min r7 r8) (r7 ^ (1 / γ))).trans (min_le_left _ _); have m2 := (min_le_left (min r7 r8) (r7 ^ (1 / γ))).trans (min_le_right _ _)
  have m3 := min_le_right (min r7 r8) (r7 ^ (1 / γ))
  have tl : ∀ {C : ℝ}, 0 < C → C < min (min r7 r8) (r7 ^ (1 / γ)) → C ^ γ < r7 := fun {C} h h' => by
    have : C ^ γ < (r7 ^ (1 / γ)) ^ γ := rpow_lt_rpow h.le (by linarith) h0
    rwa [← rpow_mul r70.le, one_div_mul_cancel h0.ne', rpow_one] at this
  have C0 : 0 < C' := by linarith
  have gap := H4 C C' hC hCC (by linarith)
  have hB : ∀ {C : ℝ}, 0 < C → C < min (min r7 r8) (r7 ^ (1 / γ)) → |(1 - C) / 2 - 1 / 2| < min r7 r8 := fun {C} a b => by
    rw [show (1 - C) / 2 - 1 / 2 = -(C / 2) by ring, abs_neg, abs_of_pos (by linarith)]
    have := min_le_left (min r7 r8) (r7 ^ (1 / γ)); linarith
  have nr := min_le_left r7 r8; have nr' := min_le_right r7 r8
  have u1 := H8 ((1 - C) / 2) C (by have := hB hC (by linarith); linarith) hC (by linarith)
  have u2 := H8 ((1 - C') / 2) C' (by have := hB C0 hCr; linarith) C0 (by linarith)
  have ud := H1 ((1 - C) / 2) C ((1 - C') / 2) C' (by have := hB hC (by linarith); linarith) hC (by linarith) (by have := hB C0 hCr; linarith) C0 (by linarith)
  have tC := tl hC (by linarith); have tC' := tl C0 hCr; have te := tl hε hεr
  have p1 := rpow_pos_of_pos hC γ; have p2 := rpow_pos_of_pos C0 γ; have p3 := rpow_pos_of_pos hε γ
  have ud' : |us γ ((1 - C') / 2) C' - us γ ((1 - C) / 2) C| ≤ L * 3 * (C' ^ γ - C ^ γ) := by
    refine ud.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ L0'.le
    rw [abs_of_nonneg (by linarith : 0 ≤ (1 - C) / 2 - (1 - C') / 2), abs_of_nonpos (by linarith : C - C' ≤ 0), abs_of_nonpos (by linarith : C ^ γ - C' ^ γ ≤ 0)]
    linarith
  -- the points
  have key0 : ∀ C : ℝ, S0 γ ((1 - C) / 2) (us γ ((1 - C) / 2) C) ((1 - C) / 2) (us γ ((1 - C) / 2) C) ε (ε ^ γ) C (C ^ γ) =
      F0 γ (0, us γ ((1 - C) / 2) C, us γ ((1 - C) / 2) C, ε, ε ^ γ, C, C ^ γ) := fun C => by
    unfold F0; simp only [add_zero, sub_zero]; rw [show 1 / 2 - C / 2 = (1 - C) / 2 by ring]
  have key1 : ∀ C : ℝ, S1 γ ((1 - C) / 2) ((1 - C) / 2) ε (ε ^ γ) C (C ^ γ) = F1 γ (0, ε, ε ^ γ, C, C ^ γ) := fun C => by
    unfold F1; simp only [add_zero, sub_zero]; rw [show 1 / 2 - C / 2 = (1 - C) / 2 by ring]
  have np0 : ∀ {C : ℝ}, 0 < C → C < min (min r7 r8) (r7 ^ (1 / γ)) → |us γ ((1 - C) / 2) C - cc| < r7 →
      ‖((0, us γ ((1 - C) / 2) C, us γ ((1 - C) / 2) C, ε, ε ^ γ, C, C ^ γ) : E7) - a7‖ < r7 := fun {C} a b u => by
    have := tl a b
    unfold a7
    simp only [Prod.mk_sub_mk, Prod.norm_def, Real.norm_eq_abs, sub_zero, sub_self, abs_zero, max_lt_iff, abs_of_pos a, abs_of_pos hε, abs_of_pos p3, abs_of_pos (rpow_pos_of_pos a γ)]
    exact ⟨r70, u, u, by linarith, te, by linarith, this⟩
  have np1 : ∀ {C : ℝ}, 0 < C → C < min (min r7 r8) (r7 ^ (1 / γ)) → ‖((0, ε, ε ^ γ, C, C ^ γ) : E5) - 0‖ < r7 := fun {C} a b => by
    have := tl a b
    rw [sub_zero]
    simp only [Prod.norm_def, Real.norm_eq_abs, abs_zero, max_lt_iff, abs_of_pos a, abs_of_pos hε, abs_of_pos p3, abs_of_pos (rpow_pos_of_pos a γ)]
    exact ⟨r70, by linarith, te, by linarith, this⟩
  have hC' := np0 hC (by linarith) u1; have hCC' := np0 C0 hCr u2
  have hD := np1 hC (by linarith); have hD' := np1 C0 hCr
  have g0 : 0 ≤ C' ^ γ - C ^ γ := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [key0, key0]
    refine (H2 _ _ (by linarith) (by linarith)).trans ?_
    have : ‖((0, us γ ((1 - C') / 2) C', us γ ((1 - C') / 2) C', ε, ε ^ γ, C', C' ^ γ) : E7) - (0, us γ ((1 - C) / 2) C, us γ ((1 - C) / 2) C, ε, ε ^ γ, C, C ^ γ)‖ ≤ (L * 3 + 1) * (C' ^ γ - C ^ γ) := by
      simp only [Prod.mk_sub_mk, Prod.norm_def, Real.norm_eq_abs, sub_self, abs_zero]
      have q : 0 ≤ L * 3 * (C' ^ γ - C ^ γ) := by positivity
      have a1 : |C' - C| ≤ C' ^ γ - C ^ γ := by rw [abs_of_nonneg (by linarith)]; exact gap
      have a2 : |C' ^ γ - C ^ γ| = C' ^ γ - C ^ γ := abs_of_nonneg g0
      refine max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (by linarith))))))
    have := mul_le_mul_of_nonneg_left this hM0.le
    have := mul_nonneg hM1.le g0
    linarith
  · rw [key1, key1]
    refine (H3 _ _ (by linarith) (by linarith)).trans ?_
    have : ‖((0, ε, ε ^ γ, C', C' ^ γ) : E5) - (0, ε, ε ^ γ, C, C ^ γ)‖ ≤ C' ^ γ - C ^ γ := by
      simp only [Prod.mk_sub_mk, Prod.norm_def, Real.norm_eq_abs, sub_self, abs_zero]
      have a1 : |C' - C| ≤ C' ^ γ - C ^ γ := by rw [abs_of_nonneg (by linarith)]; exact gap
      have a2 : |C' ^ γ - C ^ γ| = C' ^ γ - C ^ γ := abs_of_nonneg g0
      refine max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (by linarith))))
    have := mul_le_mul_of_nonneg_left this hM1.le
    have : 0 ≤ M0 * (L * 3 + 1) * (C' ^ γ - C ^ γ) := by positivity
    linarith
  · rw [key0, ← at0, ← Real.dist_eq]
    refine H5 ?_
    rw [dist_eq_norm]; linarith
  · rw [key1, ← at1, ← Real.dist_eq]
    refine H6 ?_
    rw [dist_eq_norm]; linarith

set_option maxHeartbeats 2000000 in
/-- **The tie.** For every small `ε` there is exactly one army `J` of the third neighbour, with `J^γ` near `b0 ε^γ`, at which the two losses are equal. -/
theorem tie {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < b0 γ / 2) : ∃ M > 0, ∃ r > 0, ∃ r' > 0, ∀ ε : ℝ, 0 < ε → ε < r' →
    (∀ C C' : ℝ, 0 < C → C ≤ C' → C' < r → (C' ^ γ - C ^ γ) / 4 ≤ L0 γ ε C' - L0 γ ε C ∧ L0 γ ε C' - L0 γ ε C ≤ 5 * (C' ^ γ - C ^ γ) ∧
      |L1 γ ε C' - L1 γ ε C| ≤ M * ε ^ γ * (C' ^ γ - C ^ γ) ∧ M * ε ^ γ ≤ 1 / 8) ∧
    (∀ C : ℝ, 0 < C → C < r → |C ^ γ / ε ^ γ - b0 γ| < ρ → L0 γ ε C < (2 * kk γ + 4 * ρ) * ε ^ γ) ∧
    ∃ J : ℝ, 0 < J ∧ J < r ∧ |J ^ γ / ε ^ γ - b0 γ| < ρ ∧ L0 γ ε J = L1 γ ε J := by
  obtain ⟨M, hM, r1, hr1, H1⟩ := S_lip h0 h1 (ρ := ρ / 8) (by positivity)
  obtain ⟨r2, hr2, H2⟩ := fC_gap h0 h1
  have bp := b0_pos h0 h1
  have b1 : b0 γ ≤ 1 := by
    have q := sq_nonneg (Ph γ cc); have := kk_lt h1; unfold b0; linarith
  -- small `r`
  set d := min (1 / (8 * M)) (min (1 / 8) (ρ / 16)) with hd
  have d0 : 0 < d := by positivity
  have d1 : d ≤ 1 / (8 * M) := min_le_left _ _
  have d2 : d ≤ 1 / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have d3 : d ≤ ρ / 16 := (min_le_right _ _).trans (min_le_right _ _)
  set r3 := min (min r1 r2) (d ^ (1 / γ)) with hr3
  have r30 : 0 < r3 := by positivity
  have n1 : r3 ≤ r1 := (min_le_left _ _).trans (min_le_left _ _)
  have n2 : r3 ≤ r2 := (min_le_left _ _).trans (min_le_right _ _)
  have n3 : r3 ≤ d ^ (1 / γ) := min_le_right _ _
  have small : ∀ {C : ℝ}, 0 < C → C < r3 → C ^ γ < d := fun {C} a b => by
    have : C ^ γ < (d ^ (1 / γ)) ^ γ := rpow_lt_rpow a.le (by linarith) h0
    rwa [← rpow_mul d0.le, one_div_mul_cancel h0.ne', rpow_one] at this
  -- for `ε` small the armies in question are below `r3`
  have two : (1:ℝ) ≤ 2 ^ (1 / γ) := one_le_rpow (by norm_num) (by positivity)
  refine ⟨M, hM, r3, r30, r3 / 2 ^ (1 / γ), by positivity, fun ε hε hεr' => ?_⟩
  have hεr : ε < r3 := hεr'.trans_le (div_le_self r30.le two)
  have e0 := rpow_pos_of_pos hε γ
  have ed := small hε hεr
  have Me : M * ε ^ γ ≤ 1 / 8 := by
    have : M * ε ^ γ ≤ M * (1 / (8 * M)) := mul_le_mul_of_nonneg_left (by linarith) hM.le
    rwa [show M * (1 / (8 * M)) = 1 / 8 by field_simp] at this
  have A1 : ∀ C C' : ℝ, 0 < C → C ≤ C' → C' < r3 → (C' ^ γ - C ^ γ) / 4 ≤ L0 γ ε C' - L0 γ ε C ∧ L0 γ ε C' - L0 γ ε C ≤ 5 * (C' ^ γ - C ^ γ) ∧
      |L1 γ ε C' - L1 γ ε C| ≤ M * ε ^ γ * (C' ^ γ - C ^ γ) ∧ M * ε ^ γ ≤ 1 / 8 := by
    intro C C' hC h hr
    obtain ⟨s1, s2, -, -⟩ := H1 ε C C' hε (by linarith) hC h (by linarith)
    obtain ⟨t1, t2⟩ := H2 C C' hC h (by linarith)
    have g : 0 ≤ C' ^ γ - C ^ γ := by have := rpow_le_rpow hC.le h h0.le; linarith
    obtain ⟨s3, s4⟩ := abs_le.1 s1
    have s3' := mul_le_mul_of_nonneg_left s3 e0.le; have s4' := mul_le_mul_of_nonneg_left s4 e0.le
    have g' := mul_le_mul_of_nonneg_right Me g
    unfold L0 L1
    refine ⟨by nlinarith, by nlinarith, ?_, Me⟩
    rw [← mul_sub, abs_mul, abs_of_pos e0]
    have := mul_le_mul_of_nonneg_left s2 e0.le
    linarith
  -- size of the difference
  have A2 : ∀ C : ℝ, 0 < C → C < r3 → |fC γ C (C ^ γ) - C ^ γ| ≤ 2 * d * C ^ γ := by
    intro C hC hr
    have c0 := rpow_pos_of_pos hC γ
    have cd := small hC hr
    have C1 : C ≤ C ^ γ := by
      have := rpow_le_rpow_of_exponent_ge hC (by
        by_contra hn
        have : (1:ℝ) ≤ C ^ γ := one_le_rpow (by linarith) h0.le
        linarith) h1.le
      rwa [rpow_one] at this
    have g1 : 1 - C ≤ (1 - C) ^ γ := by
      have := rpow_le_rpow_of_exponent_ge (by linarith : 0 < 1 - C) (by linarith) h1.le
      rwa [rpow_one] at this
    have g2 : (1 - C) ^ γ ≤ 1 := rpow_le_one (by linarith) (by linarith) h0.le
    have s : 1 ≤ C ^ γ + (1 - C) ^ γ := by linarith
    unfold fC
    rw [abs_le]
    constructor
    · have : C ^ γ * (1 - 2 * d) ≤ C ^ γ / (C ^ γ + (1 - C) ^ γ) := by
        rw [le_div_iff₀ (by linarith)]
        have : (1 - 2 * d) * (C ^ γ + (1 - C) ^ γ) ≤ 1 := by nlinarith
        nlinarith
      linarith
    · have : C ^ γ / (C ^ γ + (1 - C) ^ γ) ≤ C ^ γ := div_le_self c0.le s
      have : 0 ≤ 2 * d * C ^ γ := by positivity
      linarith
  have A3 : ∀ C : ℝ, 0 < C → C < r3 → C ^ γ ≤ 2 * ε ^ γ → |(L0 γ ε C - L1 γ ε C) - (C ^ γ - b0 γ * ε ^ γ)| ≤ ρ / 2 * ε ^ γ ∧ L0 γ ε C ≤ C ^ γ + (Ph γ cc ^ 2 + kk γ + ρ / 2) * ε ^ γ := by
    intro C hC hr hc
    obtain ⟨-, -, s1, s2⟩ := H1 ε C C hε (by linarith) hC le_rfl (by linarith)
    have t := A2 C hC hr
    obtain ⟨a1, a2⟩ := abs_lt.1 s1; obtain ⟨b1', b2'⟩ := abs_lt.1 s2; obtain ⟨c1, c2⟩ := abs_le.1 t
    have a1 := mul_lt_mul_of_pos_left a1 e0; have a2 := mul_lt_mul_of_pos_left a2 e0
    have b1' := mul_lt_mul_of_pos_left b1' e0; have b2' := mul_lt_mul_of_pos_left b2' e0
    have q : 2 * d * C ^ γ ≤ ρ / 4 * ε ^ γ := by
      have := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2 * d)
      have := mul_le_mul_of_nonneg_right d3 e0.le
      linarith
    unfold L0 L1 b0
    refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩
  have dv : ∀ {C : ℝ}, |C ^ γ / ε ^ γ - b0 γ| < ρ → C ^ γ < (b0 γ + ρ) * ε ^ γ ∧ (b0 γ - ρ) * ε ^ γ < C ^ γ := fun {C} h => by
    obtain ⟨a1, a2⟩ := abs_lt.1 h
    have a1 : b0 γ - ρ < C ^ γ / ε ^ γ := by linarith
    have a2 : C ^ γ / ε ^ γ < b0 γ + ρ := by linarith
    exact ⟨(div_lt_iff₀ e0).1 a2, (lt_div_iff₀ e0).1 a1⟩
  refine ⟨A1, fun C hC hr h => ?_, ?_⟩
  · obtain ⟨a1, a2⟩ := dv h
    have := (A3 C hC hr (by nlinarith)).2
    have e : b0 γ + (Ph γ cc ^ 2 + kk γ) = 2 * kk γ := by unfold b0; ring
    nlinarith
  · -- the two ends
    have f1 : 0 < b0 γ - 3 / 4 * ρ := by linarith
    have f2 : 0 < b0 γ + 3 / 4 * ρ := by linarith
    set C1 := (b0 γ - 3 / 4 * ρ) ^ (1 / γ) * ε with hC1
    set C2 := (b0 γ + 3 / 4 * ρ) ^ (1 / γ) * ε with hC2
    have p1 : C1 ^ γ = (b0 γ - 3 / 4 * ρ) * ε ^ γ := by
      rw [hC1, mul_rpow (by positivity) hε.le, ← rpow_mul f1.le, one_div_mul_cancel h0.ne', rpow_one]
    have p2 : C2 ^ γ = (b0 γ + 3 / 4 * ρ) * ε ^ γ := by
      rw [hC2, mul_rpow (by positivity) hε.le, ← rpow_mul f2.le, one_div_mul_cancel h0.ne', rpow_one]
    have c1 : 0 < C1 := by positivity
    have c12 : C1 ≤ C2 := mul_le_mul_of_nonneg_right (rpow_le_rpow f1.le (by linarith) (by positivity)) hε.le
    have c2r : C2 < r3 := by
      have : (b0 γ + 3 / 4 * ρ) ^ (1 / γ) ≤ 2 ^ (1 / γ) := rpow_le_rpow f2.le (by linarith) (by positivity)
      have := mul_le_mul_of_nonneg_right this hε.le
      have a := (lt_div_iff₀ (by positivity)).1 hεr'
      rw [hC2]; linarith
    have cont : ContinuousOn (fun C => L0 γ ε C - L1 γ ε C) (Icc C1 C2) := by
      intro x hx
      rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
      intro η η0
      obtain ⟨δ, δ0, hδ⟩ := Metric.continuousAt_iff.1 (continuousAt_rpow_const x γ (Or.inl (c1.trans_le hx.1).ne')) (η / 6) (by positivity)
      refine ⟨δ, δ0, fun {y} hy hd => ?_⟩
      have := hδ hd
      rw [Real.dist_eq] at this ⊢
      have gen : ∀ {a b : ℝ}, 0 < a → a ≤ b → b < r3 → |(L0 γ ε b - L1 γ ε b) - (L0 γ ε a - L1 γ ε a)| ≤ 6 * |b ^ γ - a ^ γ| := by
        intro a b ha hab hb
        obtain ⟨t1, t2, t3, t4⟩ := A1 a b ha hab hb
        have g : 0 ≤ b ^ γ - a ^ γ := by have := rpow_le_rpow ha.le hab h0.le; linarith
        have g' := mul_le_mul_of_nonneg_right t4 g
        obtain ⟨t5, t6⟩ := abs_le.1 t3
        rw [abs_of_nonneg g, abs_le]; constructor <;> linarith
      rcases le_total x y with h | h
      · have := gen (c1.trans_le hx.1) h (hy.2.trans_lt c2r); linarith
      · have := gen (c1.trans_le hy.1) h (hx.2.trans_lt c2r)
        rw [abs_sub_comm (x ^ γ)] at this
        rw [abs_sub_comm]; linarith
    have v1 := (A3 C1 c1 (c12.trans_lt c2r) (by rw [p1]; nlinarith)).1
    have v2 := (A3 C2 (c1.trans_le c12) c2r (by rw [p2]; nlinarith)).1
    rw [p1, abs_le] at v1; rw [p2, abs_le] at v2
    have ρe := mul_pos hρ e0
    obtain ⟨J, hJ, hJ'⟩ := intermediate_value_Icc c12 cont (⟨by linarith [v1.2], by linarith [v2.1]⟩ : (0:ℝ) ∈ Set.Icc _ _)
    have j0 := c1.trans_le hJ.1
    have q1 := rpow_le_rpow c1.le hJ.1 h0.le; have q2 := rpow_le_rpow j0.le hJ.2 h0.le
    rw [p1] at q1; rw [p2] at q2
    refine ⟨J, j0, hJ.2.trans_lt c2r, ?_, by linarith⟩
    rw [abs_lt]
    constructor
    · have : b0 γ - 3 / 4 * ρ ≤ J ^ γ / ε ^ γ := by rw [le_div_iff₀ e0]; exact q1
      linarith
    · have : J ^ γ / ε ^ γ ≤ b0 γ + 3 / 4 * ρ := by rw [div_le_iff₀ e0]; exact q2
      linarith

end

end SR05
