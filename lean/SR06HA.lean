/- SR06HA: two leaves with different armies: the best plan moves in proportion to the difference. -/
import SR06H

open Set Real Filter Topology

set_option linter.unusedSectionVars false

namespace SR06

open SR05

variable {γ : ℝ}

theorem d5 (y ua ub u u' C τ : ℝ) : ((y, ua, ub, C, τ) : E5) - (0, u, u', C, τ) = (y, ua - u, ub - u', 0, 0) := by ext <;> simp
theorem d4 (ε1 e1 ε2 e2 x z : ℝ) : ((ε2, e2, x, z) : E4) - (ε1, e1, x, z) = (ε2 - ε1, e2 - e1, 0, 0) := by ext <;> simp

/-- The loss with the best continuations, as a function of the difference `y` of the two halves. -/
noncomputable def Nt (γ ε1 ε2 C y : ℝ) : ℝ :=
  FF γ (1 / 2 - C / 2 + y) (us γ (1 / 2 - C / 2 + y) C) (1 / 2 - C / 2 - y) (us γ (1 / 2 - C / 2 - y) C) ε1 (ε1 ^ γ) ε2 (ε2 ^ γ) C (C ^ γ)

theorem Nt_symm (ε1 ε2 C y : ℝ) : Nt γ ε1 ε2 C y = Nt γ ε2 ε1 C (-y) := by
  unfold Nt; rw [FF_symm, sub_neg_eq_add, ← sub_eq_add_neg]

section
variable (h0 : 0 < γ) (h1 : γ < 1)
include h0 h1

set_option maxHeartbeats 1000000 in
/-- **The best plan against two different leaves**: the smaller leaf meets more, and the shift is at most in proportion to the difference. -/
theorem argmin_two : ∃ L > 0, ∃ r > 0, ∀ r' > 0, r' ≤ r → ∀ ε1 ε2 C y : ℝ, 0 < ε1 → ε1 < r → 0 < ε2 → ε2 < r → 0 < C → C < r → |y| < r' → (∀ y', |y'| < r' → Nt γ ε1 ε2 C y ≤ Nt γ ε1 ε2 C y') →
    |y| * ε2 ^ γ ≤ L * |ε1 ^ γ - ε2 ^ γ| ∧ (ε1 < ε2 → 0 < y) ∧ (ε2 < ε1 → y < 0) ∧ (ε1 = ε2 → y = 0) := by
  obtain ⟨m, hm, r1, hr1, H1⟩ := S0_least h0 h1
  obtain ⟨Lh, hLh, r2, hr2, H2⟩ := half_lip h0 h1
  obtain ⟨g, hg, r3, hr3, H3⟩ := sign_two h0 h1 (L := 2 * Lh) (by positivity)
  obtain ⟨C0, hC0, r4, hr4, H4⟩ := mixed (both_cd (γ := γ)).1
  obtain ⟨r5, hr5, H5⟩ := pow_gap h0 h1
  obtain ⟨C1, hC1, r6, hr6, H6⟩ := sd_bound (both_cd (γ := γ)).1
  set R := min (min (min r1 r2) (min r3 r4)) (min (min r5 r6) (1 / 100)) with hR
  have R0 : 0 < R := by positivity
  have n1 : R ≤ r1 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have n2 : R ≤ r2 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have n3 : R ≤ r3 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have n4 : R ≤ r4 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have n5 : R ≤ r5 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have n6 : R ≤ r6 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have n7 : R ≤ 1 / 100 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨r7, hr7, H7⟩ := half_near h0 h1 R0
  obtain ⟨r8, hr8, H8⟩ := dust_small h0 h1 R0
  set r := min R (min r7 r8) / 2 with hr
  have k1 : 2 * r ≤ R := by have := min_le_left R (min r7 r8); linarith
  have k2 : 2 * r ≤ r7 := by have := (min_le_right R (min r7 r8)).trans (min_le_left _ _); linarith
  have k3 : 2 * r ≤ r8 := by have := (min_le_right R (min r7 r8)).trans (min_le_right _ _); linarith
  have r0 : 0 < r := by positivity
  have cc1 := cc_half; have cc2 := cc_lt
  have c7 : (7:ℝ) / 10 < cc := by nlinarith [cc_sq, cc_pos]
  -- the powers
  have pg : ∀ ε1 ε2 : ℝ, 0 < ε1 → ε1 < r → 0 < ε2 → ε2 < r → |ε1 - ε2| ≤ |ε1 ^ γ - ε2 ^ γ| := by
    intro ε1 ε2 a1 a2 a3 a4
    rcases le_total ε1 ε2 with h | h
    · rw [abs_sub_comm, abs_sub_comm (ε1 ^ γ)]
      have := H5 ε1 ε2 a1 h (by linarith)
      rw [abs_of_nonneg (by linarith)]; exact this.trans (le_abs_self _)
    · have := H5 ε2 ε1 a3 h (by linarith)
      rw [abs_of_nonneg (by linarith)]; exact this.trans (le_abs_self _)
  -- the best divisions
  have B1 : ∀ C y : ℝ, 0 < C → C < r → |y| < r → |us γ (1 / 2 - C / 2 + y) C - cc| < R := fun C y a b c => by
    obtain ⟨y1, y2⟩ := abs_lt.1 c
    exact H7 _ C (by rw [abs_lt]; constructor <;> linarith) a (by linarith)
  have B2 : ∀ C y y' : ℝ, 0 < C → C < r → |y| < r → |y'| < r → |us γ (1 / 2 - C / 2 + y') C - us γ (1 / 2 - C / 2 + y) C| ≤ Lh * |y - y'| := fun C y y' a b c d => by
    obtain ⟨y1, y2⟩ := abs_lt.1 c; obtain ⟨y3, y4⟩ := abs_lt.1 d
    have := H2 (1 / 2 - C / 2 + y) C (1 / 2 - C / 2 + y') C (by rw [abs_lt]; constructor <;> linarith) a (by linarith) (by rw [abs_lt]; constructor <;> linarith) a (by linarith)
    rwa [sub_self, sub_self, abs_zero, add_zero, add_zero, show 1 / 2 - C / 2 + y - (1 / 2 - C / 2 + y') = y - y' by ring] at this
  have E : ∀ ε : ℝ, 0 < ε → ε < r → |ε| < R ∧ |ε ^ γ| < R := fun ε a b => ⟨by rw [abs_of_pos a]; linarith, by rw [abs_of_pos (rpow_pos_of_pos a γ)]; exact (H8 ε a (by linarith)).1⟩
  -- strictness of the sign
  have S : ∀ ε1 ε2 C s : ℝ, 0 < ε1 → ε1 < ε2 → ε2 < r → 0 < C → C < r → 0 < s → s < r → ∀ ua ub, |ua - cc| < R → |ub - cc| < R → |ua - ub| ≤ 2 * Lh * s →
      FF γ (1 / 2 - C / 2 + s) ua (1 / 2 - C / 2 - s) ub ε1 (ε1 ^ γ) ε2 (ε2 ^ γ) C (C ^ γ) + g * s * (ε2 ^ γ - ε1 ^ γ) ≤
        FF γ (1 / 2 - C / 2 - s) ub (1 / 2 - C / 2 + s) ua ε1 (ε1 ^ γ) ε2 (ε2 ^ γ) C (C ^ γ) := by
    intro ε1 ε2 C s a1 a2 a3 a4 a5 a6 a7 ua ub b1 b2 b3
    have p1 := rpow_pos_of_pos a1 γ
    have p2 := rpow_lt_rpow a1.le a2 h0
    obtain ⟨e1, e2⟩ := E ε1 a1 (by linarith); obtain ⟨e3, e4⟩ := E ε2 (by linarith) a3; obtain ⟨e5, e6⟩ := E C a4 a5
    have := H3 s ua ub C (C ^ γ) ε1 (ε1 ^ γ) ε2 (ε2 ^ γ) ε2 (ε2 ^ γ) a6.le (by linarith) (by linarith) (by linarith) b3 (by linarith) (by linarith) (by linarith) p1.le p2.le
      (by have := (abs_lt.1 e4).2; linarith) (by linarith) (by rw [abs_of_pos (by linarith)]; exact H5 ε1 ε2 a1 a2.le (by linarith)) (by linarith) (by linarith)
    have sy := FF_symm (γ := γ) (1 / 2 - C / 2 + s) ua (1 / 2 - C / 2 - s) ub ε2 (ε2 ^ γ) ε2 (ε2 ^ γ) C (C ^ γ)
    linarith
  -- the sign, one half
  have P : ∀ r' > 0, r' ≤ r → ∀ ε1 ε2 C y : ℝ, 0 < ε1 → ε1 < ε2 → ε2 < r → 0 < C → C < r → |y| < r' → (∀ y', |y'| < r' → Nt γ ε1 ε2 C y ≤ Nt γ ε1 ε2 C y') → 0 < y := by
    intro r' hr' hrr ε1 ε2 C y a1 a2 a3 a4 a5 a6 mn
    have p1 := rpow_pos_of_pos a1 γ
    have p2 := rpow_lt_rpow a1.le a2 h0
    by_contra hy
    push Not at hy
    rcases hy.eq_or_lt with e | hy
    · -- a small shift is better than none
      subst e
      set B := 1 / 2 - C / 2 with hB
      have u0 := B1 C 0 a4 a5 (by rw [abs_zero]; exact r0)
      rw [← hB, add_zero] at u0
      set u := us γ B C with hu
      have Δ0 : 0 < ε2 ^ γ - ε1 ^ γ := by linarith
      set s := min (r' / 2) (g * (ε2 ^ γ - ε1 ^ γ) / (2 * C1)) with hs
      have s0 : 0 < s := by positivity
      have s1 : s ≤ r' / 2 := min_le_left _ _
      have s2 : s ≤ g * (ε2 ^ γ - ε1 ^ γ) / (2 * C1) := min_le_right _ _
      have sr : s < r := by linarith
      have t1 := S ε1 ε2 C s a1 a2 a3 a4 a5 s0 sr u u u0 u0 (by rw [sub_self, abs_zero]; positivity)
      obtain ⟨e1, e2⟩ := E ε1 a1 (by linarith); obtain ⟨e3, e4⟩ := E ε2 (by linarith) a3; obtain ⟨e5, e6⟩ := E C a4 a5
      have ns : ∀ t : ℝ, ‖(((t, 0, 0, 0, 0), 0) : E5 × E4)‖ = |t| := fun t => by simp [Prod.norm_def]
      have t2 := H6 ((0, u, u, C, C ^ γ), (ε1, ε1 ^ γ, ε2, ε2 ^ γ)) ((s, 0, 0, 0, 0), 0) ((-s, 0, 0, 0, 0), 0)
        ((near9 (near5 (by rw [abs_zero]; exact R0) u0 u0 e5 e6) (near4 e1 e2 e3 e4)).trans_le n6) (by rw [ns, abs_of_pos s0]; linarith) (by rw [ns, abs_neg, abs_of_pos s0]; linarith)
      rw [ns, ns, abs_neg, abs_of_pos s0] at t2
      have v1 : (((0, u, u, C, C ^ γ), (ε1, ε1 ^ γ, ε2, ε2 ^ γ)) : E5 × E4) + ((s, 0, 0, 0, 0), 0) + ((-s, 0, 0, 0, 0), 0) = ((0, u, u, C, C ^ γ), (ε1, ε1 ^ γ, ε2, ε2 ^ γ)) := by simp
      have v2 : (((0, u, u, C, C ^ γ), (ε1, ε1 ^ γ, ε2, ε2 ^ γ)) : E5 × E4) + ((s, 0, 0, 0, 0), 0) = ((s, u, u, C, C ^ γ), (ε1, ε1 ^ γ, ε2, ε2 ^ γ)) := by simp
      have v3 : (((0, u, u, C, C ^ γ), (ε1, ε1 ^ γ, ε2, ε2 ^ γ)) : E5 × E4) + ((-s, 0, 0, 0, 0), 0) = ((-s, u, u, C, C ^ γ), (ε1, ε1 ^ γ, ε2, ε2 ^ γ)) := by simp
      rw [v1, v2, v3] at t2
      have w1 : G2 γ ((s, u, u, C, C ^ γ), (ε1, ε1 ^ γ, ε2, ε2 ^ γ)) = FF γ (B + s) u (B - s) u ε1 (ε1 ^ γ) ε2 (ε2 ^ γ) C (C ^ γ) := rfl
      have w2 : G2 γ ((-s, u, u, C, C ^ γ), (ε1, ε1 ^ γ, ε2, ε2 ^ γ)) = FF γ (B - s) u (B + s) u ε1 (ε1 ^ γ) ε2 (ε2 ^ γ) C (C ^ γ) := by
        show FF γ (B + -s) u (B - -s) u ε1 (ε1 ^ γ) ε2 (ε2 ^ γ) C (C ^ γ) = _
        rw [sub_neg_eq_add, ← sub_eq_add_neg]
      have w3 : G2 γ ((0, u, u, C, C ^ γ), (ε1, ε1 ^ γ, ε2, ε2 ^ γ)) = Nt γ ε1 ε2 C 0 := by
        show FF γ (B + 0) u (B - 0) u ε1 (ε1 ^ γ) ε2 (ε2 ^ γ) C (C ^ γ) = _
        unfold Nt; rw [← hB, add_zero, sub_zero]
      rw [w1, w2, w3] at t2
      have t3 := (abs_le.1 t2).1
      obtain ⟨c1, c2⟩ := abs_lt.1 u0
      have x1 := xq_mem (γ := γ) h0 h1 a1 (by linarith : ε1 < B + s) (by linarith : B + s < 1)
      have x2 := xq_mem (γ := γ) h0 h1 (by linarith : 0 < ε2) (by linarith : ε2 < B - s) (by linarith : B - s < 1)
      have t4 : Nt γ ε1 ε2 C s ≤ FF γ (B + s) u (B - s) u ε1 (ε1 ^ γ) ε2 (ε2 ^ γ) C (C ^ γ) :=
        FF_mono x1.1.le x1.2.le x2.1.le x2.2.le (aa_min h0 h1 (by linarith) a4 (by linarith) (by linarith) (by linarith)) (aa_min h0 h1 (by linarith) a4 (by linarith) (by linarith) (by linarith))
      have t5 := mn s (by rw [abs_of_pos s0]; linarith)
      have t6 : C1 * s * s ≤ g * s * (ε2 ^ γ - ε1 ^ γ) / 2 := by
        have := mul_le_mul_of_nonneg_left s2 (by positivity : 0 ≤ C1 * s)
        calc _ ≤ _ := this
          _ = _ := by field_simp
      have t7 : 0 < g * s * (ε2 ^ γ - ε1 ^ γ) := by positivity
      linarith
    · have ay : |y| = -y := abs_of_neg hy
      have b1 := B1 C (-y) a4 a5 (by rw [abs_neg]; linarith); have b2 := B1 C y a4 a5 (by linarith)
      have b3 := B2 C y (-y) a4 a5 (by linarith) (by rw [abs_neg]; linarith)
      rw [show y - -y = -(2 * -y) by ring, abs_neg, abs_of_pos (by linarith : 0 < 2 * -y)] at b3
      have := S ε1 ε2 C (-y) a1 a2 a3 a4 a5 (by linarith) (by linarith) _ _ b1 b2 (by linarith)
      have q := mn (-y) (by rwa [abs_neg])
      unfold Nt at q
      rw [sub_neg_eq_add, ← sub_eq_add_neg] at this q
      have : 0 < g * -y * (ε2 ^ γ - ε1 ^ γ) := mul_pos (mul_pos hg (by linarith)) (by linarith)
      linarith
  refine ⟨C0 * (1 + Lh) / m, by positivity, r, r0, fun r' hr' hrr ε1 ε2 C y a1 a2 a3 a4 a5 a6 a7 mn => ⟨?_, fun h => P r' hr' hrr ε1 ε2 C y a1 h a4 a5 a6 a7 mn, fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨e1, e2⟩ := E ε1 a1 a2; obtain ⟨e3, e4⟩ := E ε2 a3 a4; obtain ⟨e5, e6⟩ := E C a5 a6
    have q0 : |(0:ℝ)| < r := by rw [abs_zero]; exact r0
    have b1 := B1 C y a5 a6 (by linarith); have b2 := B1 C (-y) a5 a6 (by rw [abs_neg]; linarith); have b0 := B1 C 0 a5 a6 q0
    have d1 := B2 C 0 y a5 a6 q0 (by linarith); have d2 := B2 C 0 (-y) a5 a6 q0 (by rw [abs_neg]; linarith)
    rw [zero_sub, abs_neg, add_zero] at d1; rw [zero_sub, neg_neg, add_zero] at d2; rw [add_zero] at b0
    rw [← sub_eq_add_neg] at b2 d2
    set B := 1 / 2 - C / 2 with hB
    have nh : ‖((y, us γ (B + y) C, us γ (B - y) C, C, C ^ γ) : E5) - SR06.a5‖ < r4 := (near5 (by linarith) b1 b2 e5 e6).trans_le n4
    have nh0 : ‖((0, us γ B C, us γ B C, C, C ^ γ) : E5) - SR06.a5‖ < r4 := (near5 (by rw [abs_zero]; exact R0) b0 b0 e5 e6).trans_le n4
    have x := H4 _ _ (ε1, ε1 ^ γ, ε2, ε2 ^ γ) (ε2, ε2 ^ γ, ε2, ε2 ^ γ) nh0 nh ((near4 e1 e2 e3 e4).trans_le n4) ((near4 e3 e4 e3 e4).trans_le n4)
    have y0 := abs_nonneg y
    have nd : ‖((y, us γ (B + y) C, us γ (B - y) C, C, C ^ γ) : E5) - (0, us γ B C, us γ B C, C, C ^ γ)‖ ≤ (1 + Lh) * |y| := by
      rw [d5, nE5, abs_zero]
      have : 0 ≤ Lh * |y| := by positivity
      exact max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (by linarith))))
    have nk : ‖((ε2, ε2 ^ γ, ε2, ε2 ^ γ) : E4) - (ε1, ε1 ^ γ, ε2, ε2 ^ γ)‖ ≤ |ε1 ^ γ - ε2 ^ γ| := by
      rw [d4, nE4, abs_zero, abs_sub_comm ε2, abs_sub_comm (ε2 ^ γ)]
      exact max_le (pg ε1 ε2 a1 a2 a3 a4) (max_le le_rfl (max_le (abs_nonneg _) (abs_nonneg _)))
    have w1 : ∀ δ1 δ2 : ℝ, G2 γ ((y, us γ (B + y) C, us γ (B - y) C, C, C ^ γ), (δ1, δ1 ^ γ, δ2, δ2 ^ γ)) = Nt γ δ1 δ2 C y := fun δ1 δ2 => rfl
    have w2 : ∀ δ1 δ2 : ℝ, G2 γ ((0, us γ B C, us γ B C, C, C ^ γ), (δ1, δ1 ^ γ, δ2, δ2 ^ γ)) = Nt γ δ1 δ2 C 0 := fun δ1 δ2 => by
      show FF γ (B + 0) (us γ B C) (B - 0) (us γ B C) δ1 (δ1 ^ γ) δ2 (δ2 ^ γ) C (C ^ γ) = _
      unfold Nt; rw [← hB, add_zero, sub_zero]
    rw [w1, w1, w2, w2] at x
    have x2 := (abs_le.1 x).2
    have x3 : C0 * ‖((y, us γ (B + y) C, us γ (B - y) C, C, C ^ γ) : E5) - (0, us γ B C, us γ B C, C, C ^ γ)‖ * ‖((ε2, ε2 ^ γ, ε2, ε2 ^ γ) : E4) - (ε1, ε1 ^ γ, ε2, ε2 ^ γ)‖ ≤
        C0 * ((1 + Lh) * |y|) * |ε1 ^ γ - ε2 ^ γ| := mul_le_mul (mul_le_mul_of_nonneg_left nd hC0.le) nk (norm_nonneg _) (by positivity)
    have p2 := rpow_pos_of_pos a3 γ
    obtain ⟨y1, y2⟩ := abs_lt.1 a7
    obtain ⟨gr, -⟩ := H1 (B + y) (B - y) C ε2 (by rw [abs_lt]; constructor <;> linarith) (by rw [abs_lt]; constructor <;> linarith) a5 (by linarith) (by rw [hB]; ring) a3 (by linarith)
    rw [show (1 - C) / 2 = B by rw [hB]; ring, show (B + y - (B - y)) / 2 = y by ring] at gr
    have g1 := mul_le_mul_of_nonneg_left gr p2.le
    have g2 : Nt γ ε2 ε2 C y = ε2 ^ γ * S0 γ (B + y) (us γ (B + y) C) (B - y) (us γ (B - y) C) ε2 (ε2 ^ γ) C (C ^ γ) := FF_S0 _ _ _ _ _ _ _ _
    have g3 : Nt γ ε2 ε2 C 0 = ε2 ^ γ * S0 γ B (us γ B C) B (us γ B C) ε2 (ε2 ^ γ) C (C ^ γ) := by
      rw [← w2]; show FF γ (B + 0) (us γ B C) (B - 0) (us γ B C) ε2 (ε2 ^ γ) ε2 (ε2 ^ γ) C (C ^ γ) = _
      rw [add_zero, sub_zero]; exact FF_S0 _ _ _ _ _ _ _ _
    have g4 := mn 0 (by rw [abs_zero]; exact hr')
    have key : m * ε2 ^ γ * |y| ^ 2 ≤ C0 * ((1 + Lh) * |y|) * |ε1 ^ γ - ε2 ^ γ| := by rw [sq_abs]; linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]
    rcases y0.eq_or_lt with e | e
    · rw [← e]; have := abs_nonneg (ε1 ^ γ - ε2 ^ γ); simp only [zero_mul]; positivity
    · have : (m * ε2 ^ γ * |y|) * |y| ≤ (C0 * (1 + Lh) * |ε1 ^ γ - ε2 ^ γ|) * |y| := by nlinarith
      have := le_of_mul_le_mul_right this e
      linarith
  · have := P r' hr' hrr ε2 ε1 C (-y) a3 h a2 a5 a6 (by rwa [abs_neg]) (fun y' hy' => by
      have := mn (-y') (by rwa [abs_neg]); rwa [Nt_symm, Nt_symm ε1, neg_neg] at this)
    linarith
  · subst h
    by_contra hy
    obtain ⟨y1, y2⟩ := abs_lt.1 a7
    obtain ⟨gr, -⟩ := H1 (1 / 2 - C / 2 + y) (1 / 2 - C / 2 - y) C ε1 (by rw [abs_lt]; constructor <;> linarith) (by rw [abs_lt]; constructor <;> linarith) a5 (by linarith) (by ring) a3 (by linarith)
    rw [show (1 - C) / 2 = 1 / 2 - C / 2 by ring, show (1 / 2 - C / 2 + y - (1 / 2 - C / 2 - y)) / 2 = y by ring] at gr
    have p2 := rpow_pos_of_pos a3 γ
    have g1 := mul_le_mul_of_nonneg_left gr p2.le
    have g4 := mn 0 (by rw [abs_zero]; exact hr')
    have g2 : Nt γ ε1 ε1 C y = ε1 ^ γ * S0 γ (1 / 2 - C / 2 + y) (us γ (1 / 2 - C / 2 + y) C) (1 / 2 - C / 2 - y) (us γ (1 / 2 - C / 2 - y) C) ε1 (ε1 ^ γ) C (C ^ γ) := FF_S0 _ _ _ _ _ _ _ _
    have g3 : Nt γ ε1 ε1 C 0 = ε1 ^ γ * S0 γ (1 / 2 - C / 2) (us γ (1 / 2 - C / 2) C) (1 / 2 - C / 2) (us γ (1 / 2 - C / 2) C) ε1 (ε1 ^ γ) C (C ^ γ) := by
      unfold Nt; rw [add_zero, sub_zero]; exact FF_S0 _ _ _ _ _ _ _ _
    have : 0 < ε1 ^ γ * (m * y ^ 2) := by positivity
    linarith

end

end SR06
