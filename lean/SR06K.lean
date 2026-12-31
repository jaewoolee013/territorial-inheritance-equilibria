/- SR06K: how the losses of the middle ruler move with the armies: estimates that are uniform near two halves. -/
import SR06I

open Finset

set_option linter.unusedSectionVars false

namespace SR06

open Real SR03 SR04 SR05
open SR01 hiding stk
open Set (Icc)

variable {γ : ℝ}

section
variable (h0 : 0 < γ) (h1 : γ < 1)
include h0 h1

theorem Nt_G2 (ε1 ε2 C y : ℝ) : Nt γ ε1 ε2 C y =
    G2 γ ((y, us γ (1 / 2 - C / 2 + y) C, us γ (1 / 2 - C / 2 - y) C, C, C ^ γ), (ε1, ε1 ^ γ, ε2, ε2 ^ γ)) := rfl

set_option maxHeartbeats 1000000 in
/-- The loss without an attack on the third neighbour rises with his army, and moves slowly with the two leaves. -/
theorem Nt_move : ∃ C0 > 0, ∃ r > 0, (∀ ε1 ε2 C C' y : ℝ, 0 < ε1 → ε1 < r → 0 < ε2 → ε2 < r → 0 < C → C ≤ C' → C' < r → |y| < r →
      (C' ^ γ - C ^ γ) / 4 ≤ fC γ C' (C' ^ γ) + Nt γ ε1 ε2 C' y - (fC γ C (C ^ γ) + Nt γ ε1 ε2 C y)) ∧
    ∀ ε1 ε2 ε1' ε2' C y : ℝ, 0 < ε1 → ε1 < r → 0 < ε2 → ε2 < r → 0 < ε1' → ε1' < r → 0 < ε2' → ε2' < r → 0 < C → C < r → |y| < r →
      |Nt γ ε1 ε2 C y - Nt γ ε1' ε2' C y| ≤ C0 * (|ε1 - ε1'| + |ε1 ^ γ - ε1' ^ γ| + |ε2 - ε2'| + |ε2 ^ γ - ε2' ^ γ|) := by
  obtain ⟨Lh, hLh, r2, hr2, H2⟩ := half_lip h0 h1
  obtain ⟨C4, hC4, r4, hr4, H4⟩ := mixed (both_cd (γ := γ)).1
  obtain ⟨r5, hr5, H5⟩ := pow_gap h0 h1
  obtain ⟨r9, hr9, H9⟩ := fC_gap h0 h1
  obtain ⟨C1, hC1, r6, hr6, H6⟩ := lip_near (both_cd (γ := γ)).1
  set R := min (min r4 r6) (1 / (4 * (C4 * (1 + 3 * Lh)))) with hR
  have R0 : 0 < R := by positivity
  have n4 : R ≤ r4 := (min_le_left _ _).trans (min_le_left _ _)
  have n6 : R ≤ r6 := (min_le_left _ _).trans (min_le_right _ _)
  have n7 : R ≤ 1 / (4 * (C4 * (1 + 3 * Lh))) := min_le_right _ _
  obtain ⟨r7, hr7, H7⟩ := half_near h0 h1 R0
  obtain ⟨r8, hr8, H8⟩ := dust_small h0 h1 R0
  set r := min (min R (min r2 (min r5 r9))) (min r7 r8) / 2 with hr
  have r0 : 0 < r := by positivity
  have k1 : 2 * r ≤ R := by have := (min_le_left (min R (min r2 (min r5 r9))) (min r7 r8)).trans (min_le_left _ _); linarith
  have k2 : 2 * r ≤ r2 := by have := (min_le_left (min R (min r2 (min r5 r9))) (min r7 r8)).trans ((min_le_right _ _).trans (min_le_left _ _)); linarith
  have k5 : 2 * r ≤ r5 := by have := (min_le_left (min R (min r2 (min r5 r9))) (min r7 r8)).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))); linarith
  have k9 : 2 * r ≤ r9 := by have := (min_le_left (min R (min r2 (min r5 r9))) (min r7 r8)).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))); linarith
  have k7 : 2 * r ≤ r7 := by have := (min_le_right (min R (min r2 (min r5 r9))) (min r7 r8)).trans (min_le_left _ _); linarith
  have k8 : 2 * r ≤ r8 := by have := (min_le_right (min R (min r2 (min r5 r9))) (min r7 r8)).trans (min_le_right _ _); linarith
  have E : ∀ ε : ℝ, 0 < ε → ε < r → |ε| < R ∧ |ε ^ γ| < R := fun ε a b => ⟨by rw [abs_of_pos a]; linarith, by rw [abs_of_pos (rpow_pos_of_pos a γ)]; exact (H8 ε a (by linarith)).1⟩
  have B1 : ∀ C y : ℝ, 0 < C → C < r → |y| < r → |us γ (1 / 2 - C / 2 + y) C - cc| < R := fun C y a b c => by
    obtain ⟨y1, y2⟩ := abs_lt.1 c
    exact H7 _ C (by rw [abs_lt]; constructor <;> linarith) a (by linarith)
  have B1' : ∀ C y : ℝ, 0 < C → C < r → |y| < r → |us γ (1 / 2 - C / 2 - y) C - cc| < R := fun C y a b c => by
    have := B1 C (-y) a b (by rwa [abs_neg]); rwa [← sub_eq_add_neg] at this
  have P : ∀ C y : ℝ, 0 < C → C < r → |y| < r → ‖((y, us γ (1 / 2 - C / 2 + y) C, us γ (1 / 2 - C / 2 - y) C, C, C ^ γ) : E5) - a5‖ < R := fun C y a b c =>
    near5 (by linarith) (B1 C y a b c) (B1' C y a b c) (E C a b).1 (E C a b).2
  refine ⟨C1, hC1, r, r0, fun ε1 ε2 C C' y a1 a2 a3 a4 a5 a6 a7 a8 => ?_, fun ε1 ε2 ε1' ε2' C y a1 a2 a3 a4 b1 b2 b3 b4 a5 a6 a7 => ?_⟩
  · obtain ⟨f1, -⟩ := H9 C C' a5 a6 (by linarith)
    have gp := H5 C C' a5 a6 (by linarith)
    have C'0 : 0 < C' := by linarith
    have g0 : 0 ≤ C' ^ γ - C ^ γ := by linarith
    obtain ⟨y1, y2⟩ := abs_lt.1 a8
    have nk : ‖((ε1, ε1 ^ γ, ε2, ε2 ^ γ) : E4)‖ < R := near4 (E ε1 a1 a2).1 (E ε1 a1 a2).2 (E ε2 a3 a4).1 (E ε2 a3 a4).2
    have x := H4 _ _ 0 (ε1, ε1 ^ γ, ε2, ε2 ^ γ) ((P C y a5 (by linarith) a8).trans_le n4) ((P C' y C'0 a7 a8).trans_le n4) (by rw [norm_zero]; exact hr4) (nk.trans_le n4)
    rw [G2_zero, G2_zero, sub_zero, sub_zero, sub_zero, ← Nt_G2 h0 h1, ← Nt_G2 h0 h1] at x
    have ud : ∀ s : ℝ, |s| < r → |us γ (1 / 2 - C' / 2 + s) C' - us γ (1 / 2 - C / 2 + s) C| ≤ 3 * Lh * (C' ^ γ - C ^ γ) := by
      intro s hs
      obtain ⟨s1, s2⟩ := abs_lt.1 hs
      have := H2 (1 / 2 - C / 2 + s) C (1 / 2 - C' / 2 + s) C' (by rw [abs_lt]; constructor <;> linarith) a5 (by linarith) (by rw [abs_lt]; constructor <;> linarith) C'0 (by linarith)
      refine this.trans ?_
      rw [show 1 / 2 - C / 2 + s - (1 / 2 - C' / 2 + s) = (C' - C) / 2 by ring, abs_of_nonneg (by linarith : 0 ≤ (C' - C) / 2), abs_of_nonpos (by linarith : C - C' ≤ 0), abs_of_nonpos (by linarith : C ^ γ - C' ^ γ ≤ 0)]
      have := mul_le_mul_of_nonneg_left (by linarith : (C' - C) / 2 + -(C - C') + -(C ^ γ - C' ^ γ) ≤ 3 * (C' ^ γ - C ^ γ)) hLh.le
      linarith
    have u1 := ud y a8
    have u2 := ud (-y) (by rwa [abs_neg])
    rw [← sub_eq_add_neg, ← sub_eq_add_neg] at u2
    have nh : ‖((y, us γ (1 / 2 - C' / 2 + y) C', us γ (1 / 2 - C' / 2 - y) C', C', C' ^ γ) : E5) - (y, us γ (1 / 2 - C / 2 + y) C, us γ (1 / 2 - C / 2 - y) C, C, C ^ γ)‖ ≤ (1 + 3 * Lh) * (C' ^ γ - C ^ γ) := by
      rw [Prod.mk_sub_mk, Prod.mk_sub_mk, Prod.mk_sub_mk, Prod.mk_sub_mk, sub_self, nE5, abs_zero, abs_of_nonneg (by linarith : 0 ≤ C' - C), abs_of_nonneg g0]
      have : 0 ≤ 3 * Lh * (C' ^ γ - C ^ γ) := by positivity
      exact max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (by linarith))))
    have x2 := mul_le_mul (mul_le_mul_of_nonneg_left nh hC4.le) (nk.le.trans n7) (norm_nonneg _) (by positivity)
    have x3 : C4 * ((1 + 3 * Lh) * (C' ^ γ - C ^ γ)) * (1 / (4 * (C4 * (1 + 3 * Lh)))) = (C' ^ γ - C ^ γ) / 4 := by field_simp
    have := (abs_le.1 x).1
    linarith
  · have nk : ‖((ε1, ε1 ^ γ, ε2, ε2 ^ γ) : E4)‖ < R := near4 (E ε1 a1 a2).1 (E ε1 a1 a2).2 (E ε2 a3 a4).1 (E ε2 a3 a4).2
    have nk' : ‖((ε1', ε1' ^ γ, ε2', ε2' ^ γ) : E4)‖ < R := near4 (E ε1' b1 b2).1 (E ε1' b1 b2).2 (E ε2' b3 b4).1 (E ε2' b3 b4).2
    have := H6 _ _ (near9 ((P C y a5 a6 a7).trans_le n6) (nk.trans_le n6)) (near9 ((P C y a5 a6 a7).trans_le n6) (nk'.trans_le n6))
    rw [← Nt_G2 h0 h1, ← Nt_G2 h0 h1] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hC1.le)
    rw [Prod.mk_sub_mk, sub_self, nPr, norm_zero, Prod.mk_sub_mk, Prod.mk_sub_mk, Prod.mk_sub_mk, nE4]
    have e1 := abs_nonneg (ε1 - ε1'); have e2 := abs_nonneg (ε1 ^ γ - ε1' ^ γ); have e3 := abs_nonneg (ε2 - ε2'); have e4 := abs_nonneg (ε2 ^ γ - ε2' ^ γ)
    exact max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (by linarith))))

/-- The chances to lose a front move slowly. -/
theorem xq_lip : ∃ C0 > 0, ∃ r > 0, ∀ B ε ε' : ℝ, |B - 1 / 2| < r → 0 < ε → ε < r → 0 < ε' → ε' < r →
    |xq γ B ε (ε ^ γ) - xq γ B ε' (ε' ^ γ)| ≤ C0 * (|ε - ε'| + |ε ^ γ - ε' ^ γ|) := by
  have cd : ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ => xq γ (1 / 2 + p.1) p.2.1 p.2.2) 0 := by
    unfold xq
    have c1 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ => 1 / 2 + p.1) 0 := by fun_prop
    have c2 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ => p.2.1) 0 := by fun_prop
    have c3 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ => p.2.2) 0 := by fun_prop
    exact c3.mul (pr_cd c1 c2 c3 (by simp) (by simp))
  obtain ⟨C0, hC0, r1, hr1, H⟩ := lip_near cd
  obtain ⟨r2, hr2, D⟩ := dust_small h0 h1 hr1
  refine ⟨C0, hC0, min r1 r2, by positivity, fun B ε ε' hB a1 a2 a3 a4 => ?_⟩
  have m1 := min_le_left r1 r2; have m2 := min_le_right r1 r2
  have n : ∀ {t : ℝ}, 0 < t → t < min r1 r2 → ‖((B - 1 / 2, t, t ^ γ) : ℝ × ℝ × ℝ) - 0‖ < r1 := fun {t} a b => by
    rw [sub_zero]
    simp only [Prod.norm_def, Real.norm_eq_abs, max_lt_iff]
    exact ⟨by linarith, by rw [abs_of_pos a]; linarith, by rw [abs_of_pos (rpow_pos_of_pos a γ)]; exact (D t a (by linarith)).1⟩
  have := H _ _ (n a1 a2) (n a3 a4)
  simp only [show 1 / 2 + (B - 1 / 2) = B by ring] at this
  refine this.trans (mul_le_mul_of_nonneg_left ?_ hC0.le)
  simp only [Prod.mk_sub_mk, sub_self, Prod.norm_def, Real.norm_eq_abs, abs_zero]
  have e1 := abs_nonneg (ε - ε'); have e2 := abs_nonneg (ε ^ γ - ε' ^ γ)
  exact max_le (by linarith) (max_le (by linarith) (by linarith))

omit h0 h1 in
theorem N1_lip {a b x z x' z' W : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) (hW : W ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) (hz' : z' ∈ Icc (0:ℝ) 1) :
    (x' * a + z' * b - x' * z' * (a + b) + x' * z' * (1 - W)) - (x * a + z * b - x * z * (a + b) + x * z * (1 - W)) ≤ 4 * |x' - x| + 4 * |z' - z| := by
  have e : (x' * a + z' * b - x' * z' * (a + b) + x' * z' * (1 - W)) - (x * a + z * b - x * z * (a + b) + x * z * (1 - W)) =
    (x' - x) * (a + z' * (1 - W - (a + b))) + (z' - z) * (b + x * (1 - W - (a + b))) := by ring
  obtain ⟨a0, a1⟩ := ha; obtain ⟨b0, b1⟩ := hb; obtain ⟨w0, w1⟩ := hW; obtain ⟨x0, x1⟩ := hx; obtain ⟨z0, z1⟩ := hz'
  have g : ∀ {p q : ℝ}, 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 → |q + p * (1 - W - (a + b))| ≤ 4 := fun {p q} p0 p1 q0 q1 => by
    have h1 : p * (a + b + W) ≤ 1 * (a + b + W) := mul_le_mul_of_nonneg_right p1 (by linarith)
    have h2 : 0 ≤ p * (a + b + W) := by positivity
    rw [abs_le]; constructor <;> nlinarith
  rw [e]
  have k : ∀ {u v : ℝ}, |v| ≤ 4 → u * v ≤ 4 * |u| := fun {u v} h => by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  exact add_le_add (k (g z0 z1 a0 a1)) (k (g x0 x1 b0 b1))

/-- The loss when the third neighbour is beaten is at least the loss with equal halves. -/
theorem N1_least : ∃ r > 0, ∀ ε C y : ℝ, 0 < ε → ε < r → 0 < C → C < r → |y| < r → ∀ {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c : Config V} {x i k : V}
    {K : Config V → Finset V → Set (V → ℝ)} {w : V → ℝ}, Sys M K → Nice M → M.f = tullock γ → Good c → Row M c x i k C (1 / 2 - C / 2 + y) (1 / 2 - C / 2 - y) → w ∈ K c ∅ →
    L1 γ ε C ≤ N1 γ (1 / 2 - C / 2 + y) (1 / 2 - C / 2 - y) (xq γ (1 / 2 - C / 2 + y) ε (ε ^ γ)) (xq γ (1 / 2 - C / 2 - y) ε (ε ^ γ)) (w x) := by
  obtain ⟨N, hN, r2, hr2, H2⟩ := dust_ub h0 h1
  obtain ⟨m0, hm0, r3, hr3, H3⟩ := S0_least h0 h1
  obtain ⟨r5, hr5, H5⟩ := dust_small h0 h1 (d := m0 / (16 * N)) (by positivity)
  refine ⟨min (min r2 r3) r5 / 2, by positivity, fun ε C y a1 a2 a3 a4 a5 V _ _ M c x i k K w H hM hf hc h hw => ?_⟩
  have m1 := (min_le_left (min r2 r3) r5).trans (min_le_left _ _); have m2 := (min_le_left (min r2 r3) r5).trans (min_le_right _ _); have m3 := min_le_right (min r2 r3) r5
  obtain ⟨y1, y2⟩ := abs_lt.1 a5
  set Ba := 1 / 2 - C / 2 + y with hBa
  set Bb := 1 / 2 - C / 2 - y with hBb
  have ub := H2 Ba Bb C (by rw [abs_lt]; constructor <;> linarith) (by rw [abs_lt]; constructor <;> linarith) a3 (by linarith) (by linarith) H hM hf hc h hw
  obtain ⟨-, s1, p1, p2, p3, p4⟩ := H3 Ba Bb C ε (by rw [abs_lt]; constructor <;> linarith) (by rw [abs_lt]; constructor <;> linarith) a3 (by linarith) (by linarith) a1 (by linarith)
  have e0 := rpow_pos_of_pos a1 γ
  have ed := (H5 ε a1 (by linarith)).1
  set y2 := ((Ba - Bb) / 2) ^ 2 with hy2
  have y20 : 0 ≤ y2 := sq_nonneg _
  set P := pr γ Ba ε (ε ^ γ) * pr γ Bb ε (ε ^ γ) with hP
  have P0 : 0 ≤ P := mul_nonneg p1 p3
  have P1 : P ≤ 16 := by rw [hP]; nlinarith
  have q1 : (ε ^ γ) ^ 2 * P * (N * y2) ≤ ε ^ γ * m0 * y2 := by
    have a1 : ε ^ γ * (P * N) ≤ m0 := by
      have : P * N ≤ 16 * N := mul_le_mul_of_nonneg_right P1 hN.le
      have : ε ^ γ * (P * N) ≤ (m0 / (16 * N)) * (16 * N) := mul_le_mul (by linarith) this (by positivity) (by positivity)
      rwa [show m0 / (16 * N) * (16 * N) = m0 by field_simp] at this
    have := mul_le_mul_of_nonneg_left a1 (mul_nonneg e0.le y20)
    linarith
  have fc : fC γ C (C ^ γ) = ph γ C := fC_self
  have fa : fC γ Ba (Ba ^ γ) = ph γ Ba := fC_self
  have fb : fC γ Bb (Bb ^ γ) = ph γ Bb := fC_self
  have a1' := mul_le_mul_of_nonneg_left ub (by positivity : 0 ≤ (ε ^ γ) ^ 2 * P)
  have s1' := mul_le_mul_of_nonneg_left s1 e0.le
  have e : N1 γ Ba Bb (xq γ Ba ε (ε ^ γ)) (xq γ Bb ε (ε ^ γ)) (w x) = ε ^ γ * S1 γ Ba Bb ε (ε ^ γ) C (C ^ γ) + (ε ^ γ) ^ 2 * P * (ph γ C - w x) := by
    rw [hP]; unfold N1 S1 xq; rw [fa, fb, fc]; ring
  rw [e]; unfold L1
  linarith

end

end SR06
