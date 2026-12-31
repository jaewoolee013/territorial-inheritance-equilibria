/- SR05E: the best plan of the middle ruler among three small neighbours: nearly two halves for the two dust rulers. -/
import SR05D
import SR05B

open Set Real

namespace SR05

variable {γ : ℝ}

/-- Share of the loss that goes to one neighbour (`Bi`), when the fronts of the others are won or lost. -/
noncomputable def tmf (P Q R : ℝ → ℝ) (yj yk Bi Bj Bk W1 W2 : ℝ) : ℝ :=
  (1 - Q yj) * (1 - Q yk) * P Bi + Q yj * (1 - Q yk) * ((1 - Q Bj) / 2 * (W1 + P Bi)) + Q yk * (1 - Q yj) * ((1 - Q Bk) / 2 * (W2 + P Bi)) +
    Q yj * Q yk * R Bi

/-- As `tmf`, for numbers. -/
noncomputable def T (qj qk p Qj Qk W1 W2 r : ℝ) : ℝ := (1 - qj) * (1 - qk) * p + qj * (1 - qk) * ((1 - Qj) / 2 * (W1 + p)) + qk * (1 - qj) * ((1 - Qk) / 2 * (W2 + p)) + qj * qk * r

/-- Fronts, armies, and divisions after a victory. -/
abbrev Pt := (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 6 → ℝ) × (Fin 6 → ℝ) × ℝ

noncomputable def LBf (P Q R : ℝ → ℝ) (p : Pt) : ℝ :=
  P (p.1 0) * tmf P Q R (p.1 1) (p.1 2) (p.2.1 0) (p.2.1 1) (p.2.1 2) (P (p.2.2.1 0) * P (p.2.2.2.1 0)) (P (p.2.2.1 1) * P (p.2.2.2.1 1)) +
  P (p.1 1) * tmf P Q R (p.1 0) (p.1 2) (p.2.1 1) (p.2.1 0) (p.2.1 2) (P (p.2.2.1 2) * P (p.2.2.2.1 2)) (P (p.2.2.1 3) * P (p.2.2.2.1 3)) +
  p.2.2.2.2 * (P (p.1 2) * tmf P Q R (p.1 0) (p.1 1) (p.2.1 2) (p.2.1 0) (p.2.1 1) (P (p.2.2.1 4) * P (p.2.2.2.1 4)) (P (p.2.2.1 5) * P (p.2.2.2.1 5)))

theorem LBf_cont {P Q R : ℝ → ℝ} (hP : Continuous P) (hQ : Continuous Q) (hR : Continuous R) : Continuous (LBf P Q R) := by
  unfold LBf tmf
  fun_prop

/-- The set of all plans, and more. -/
def Pts : Set Pt := Icc 0 1 ∩ {p | p.2.1 0 + p.2.1 1 + p.2.1 2 = 1 ∧ (p.2.2.1 0 * p.2.2.2.1 0 = p.2.1 0 ∧ p.2.2.1 1 * p.2.2.2.1 1 = p.2.1 0) ∧
  (p.2.2.1 2 * p.2.2.2.1 2 = p.2.1 1 ∧ p.2.2.1 3 * p.2.2.2.1 3 = p.2.1 1) ∧ (p.2.2.1 4 * p.2.2.2.1 4 = p.2.1 2 ∧ p.2.2.1 5 * p.2.2.2.1 5 = p.2.1 2)}

theorem Pts_compact : IsCompact Pts := by
  refine isCompact_Icc.inter_right ?_
  refine IsClosed.and (isClosed_eq (by fun_prop) (by fun_prop)) (IsClosed.and (IsClosed.and ?_ ?_) (IsClosed.and (IsClosed.and ?_ ?_) (IsClosed.and ?_ ?_))) <;>
    exact isClosed_eq (by fun_prop) (by fun_prop)

section
variable (h0 : 0 < γ) (h1 : γ < 1)
include h0 h1

theorem W_ge {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) : kk γ ^ 2 ≤ Ph γ u * Ph γ v := by
  have := mul_le_mul (Ph_ge h0 h1 hu) (Ph_ge h0 h1 hv) (kk_pos (γ := γ)).le (Ph_pos h0 h1 hu).le
  linarith [sq (kk γ)]

theorem W_zero {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (h : u * v = 0) : kk γ ≤ Ph γ u * Ph γ v := by
  rcases mul_eq_zero.1 h with rfl | rfl
  · rw [Ph_zero h0, one_mul]; exact Ph_ge h0 h1 hv
  · rw [Ph_zero h0, mul_one]; exact Ph_ge h0 h1 hu

omit h1 in
theorem W_one {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (h : u * v = 1) : Ph γ u * Ph γ v = 1 := by
  have a : u = 1 := by nlinarith [hu.1, hu.2, hv.1, hv.2]
  have b : v = 1 := by nlinarith [hu.1, hu.2, hv.1, hv.2]
  rw [a, b, Ph_one h0, one_mul]

omit h1 in
theorem ph_zero : ph γ 0 = 0 := by unfold ph; rw [zero_rpow h0.ne', zero_mul]
omit h1 in
theorem ph_one : ph γ 1 = 1 := by unfold ph; rw [Ph_one h0, one_rpow, one_mul]

/-! The four cases as statements about numbers. -/

omit h0 h1 in
theorem caseC {κ b P0 P1 q0 q1 W0 W1 W2 W3 : ℝ} (hP0 : 0 ≤ P0) (hP1 : 0 ≤ P1) (a0 : 0 ≤ q0) (a1 : 0 ≤ q1) (w0 : κ ≤ W0) (w2 : κ ≤ W2)
    (key : 2 * κ < P0 * (1 - (1 - κ) / 2 * q1) + P1 * (1 - (1 - κ) / 2 * q0) + b) :
    2 * κ < P0 * T q1 0 1 0 1 W0 W1 0 + P1 * T q0 0 1 0 1 W2 W3 0 + b * (1 * T q0 q1 1 0 0 1 1 1) := by
  have e : T q0 q1 1 0 0 1 1 1 = 1 := by unfold T; ring
  have f : ∀ {q W W' : ℝ}, 0 ≤ q → κ ≤ W → 1 - (1 - κ) / 2 * q ≤ T q 0 1 0 1 W W' 0 := fun {q W W'} h h' => by
    unfold T; nlinarith [mul_le_mul_of_nonneg_left h' h]
  rw [e]
  have := mul_le_mul_of_nonneg_left (f (W' := W1) a1 w0) hP0
  have := mul_le_mul_of_nonneg_left (f (W' := W3) a0 w2) hP1
  linarith

omit h0 h1 in
/-- Everything goes to the front `i`; `k` is the third neighbour. -/
theorem caseB {κ b P q r PB2 W1 W2 W4 W5 : ℝ} (k0 : 0 < κ) (k1 : κ < 1) (hb : 0 ≤ b) (hP : κ ≤ P) (hr : 0 ≤ PB2) (q0 : 0 ≤ q) (q1 : q ≤ 1) (r0 : 0 ≤ r) (r1 : r ≤ 1)
    (w1 : κ ≤ W1) (w4 : 0 ≤ W4) :
    2 * κ < 1 * T r q 1 0 0 1 1 1 + P * T 0 q 1 1 0 W2 W1 0 + b * (PB2 * T 0 r 1 1 0 W5 W4 0) := by
  have e : T r q 1 0 0 1 1 1 = 1 := by unfold T; ring
  have f : (1 + κ) / 2 ≤ T 0 q 1 1 0 W2 W1 0 := by unfold T; nlinarith [mul_le_mul_of_nonneg_left w1 q0]
  have g : 0 ≤ T 0 r 1 1 0 W5 W4 0 := by unfold T; nlinarith [mul_nonneg r0 w4]
  rw [e]
  have a1 := mul_le_mul hP f (by linarith) (by linarith)
  have a2 := mul_nonneg hb (mul_nonneg hr g)
  nlinarith [mul_pos (sub_pos.2 k1) (by linarith : 0 < 2 - κ)]

omit h0 h1 in
/-- One of the two dust rulers keeps a dust army; the third neighbour does not. -/
theorem caseA {κ b P q PB1 PB2 QB1 QB2 W1 W2 W3 W4 W5 R1 R2 : ℝ} (k0 : 0 < κ) (k1 : κ < 1) (hb : 0 < b) (hP : κ ≤ P) (q0 : 0 ≤ q) (q1 : q ≤ 1) (hq : q ≤ P)
    (hB1 : κ ≤ PB1) (hB2 : κ ≤ PB2) (w2 : κ ^ 2 ≤ W2) (w4 : κ ^ 2 ≤ W4) (bb : κ * (1 - κ) < b * (1 + κ)) :
    2 * κ < P * T 0 0 1 QB1 QB2 W1 W3 0 + 1 * T q 0 PB1 0 QB2 W2 W5 R1 + b * (1 * T q 0 PB2 0 QB1 W4 W5 R2) := by
  have e : T 0 0 1 QB1 QB2 W1 W3 0 = 1 := by unfold T; ring
  have f : ∀ {W Q Q' W' R : ℝ}, κ ^ 2 ≤ W → κ ≤ Q → κ * (1 - (1 - κ) / 2 * q) ≤ T q 0 Q 0 Q' W W' R := fun {W Q Q' W' R} h h' => by
    unfold T
    have i1 := mul_le_mul_of_nonneg_left h q0
    have i2 := mul_le_mul_of_nonneg_left h' (by linarith : 0 ≤ 1 - q / 2)
    nlinarith
  rw [e]
  have a1 := f (Q' := QB2) (W' := W5) (R := R1) w2 hB1
  have a2 := mul_le_mul_of_nonneg_left (f (Q' := QB1) (W' := W5) (R := R2) w4 hB2) hb.le
  have q2 : b * (κ * ((1 + κ) / 2)) ≤ b * (κ * (1 - (1 - κ) / 2 * q)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by nlinarith) k0.le) hb.le
  have kk : 0 < κ * (1 - κ) := mul_pos k0 (by linarith)
  have q3 : κ * (1 - κ) / 2 * q ≤ κ * (1 - κ) / 2 * P := mul_le_mul_of_nonneg_left hq (by linarith)
  have q4 : κ ^ 2 * (1 - κ) / 2 < b * (κ * ((1 + κ) / 2)) := by nlinarith
  have q5 : κ * (1 - κ * (1 - κ) / 2) ≤ P * (1 - κ * (1 - κ) / 2) := mul_le_mul_of_nonneg_right hP (by nlinarith)
  linarith [show κ * (1 - κ * (1 - κ) / 2) = κ - κ ^ 2 * (1 - κ) / 2 by ring, show P * (1 - κ * (1 - κ) / 2) = P - κ * (1 - κ) / 2 * P by ring,
    show κ * (1 - (1 - κ) / 2 * q) = κ - κ * (1 - κ) / 2 * q by ring]

omit h0 h1 in
/-- The third army is dust. -/
theorem caseD {κ b F P q PB0 PB1 QB0 QB1 W0 W1 W2 W3 W4 W5 R0 R1 : ℝ} (hb : 0 < b) (hF : b = κ - F) (q0 : 0 ≤ q) (q1 : q ≤ 1) (hq : q ≤ P)
    (hB0 : κ ≤ PB0) (hB1 : κ ≤ PB1) (w : 2 * F ≤ W1 + W3)
    (h : 1 * T 0 q PB0 QB1 0 W0 W1 R0 + 1 * T 0 q PB1 QB0 0 W2 W3 R1 + b * (P * T 0 0 1 QB0 QB1 W4 W5 0) ≤ 2 * κ) : PB0 = κ ∧ PB1 = κ ∧ P = q := by
  have e : T 0 0 1 QB0 QB1 W4 W5 0 = 1 := by unfold T; ring
  have f : T 0 q PB0 QB1 0 W0 W1 R0 + T 0 q PB1 QB0 0 W2 W3 R1 = (1 - q / 2) * (PB0 + PB1) + q / 2 * (W1 + W3) := by unfold T; ring
  rw [e] at h
  have i1 : q / 2 * (2 * F) ≤ q / 2 * (W1 + W3) := mul_le_mul_of_nonneg_left w (by linarith)
  have i2 : 0 ≤ b * (P - q) := mul_nonneg hb.le (by linarith)
  have i3 : 0 ≤ (1 - q / 2) * (PB0 + PB1 - 2 * κ) := mul_nonneg (by linarith) (by linarith)
  have tot : (1 - q / 2) * (PB0 + PB1 - 2 * κ) + b * (P - q) ≤ 0 := by rw [hF] at h ⊢; linarith
  have i4 := (mul_eq_zero.1 (by linarith : (1 - q / 2) * (PB0 + PB1 - 2 * κ) = 0)).resolve_left (by linarith)
  have i5 := (mul_eq_zero.1 (by linarith : b * (P - q) = 0)).resolve_left hb.ne'
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **The limit.**  When a front with a positive army at the end is won for sure, only the two halves are as good. -/
theorem lim_base {y0 y1 y2 B0 B1 B2 u0 v0 u1 v1 u2 v2 u3 v3 u4 v4 u5 v5 : ℝ}
    (hy0 : y0 ∈ Icc (0:ℝ) 1) (hy1 : y1 ∈ Icc (0:ℝ) 1) (hy2 : y2 ∈ Icc (0:ℝ) 1) (hB0 : B0 ∈ Icc (0:ℝ) 1) (hB1 : B1 ∈ Icc (0:ℝ) 1) (hB2 : B2 ∈ Icc (0:ℝ) 1)
    (s : B0 + B1 + B2 = 1) (c0 : y0 * B0 = 0) (c1 : y1 * B1 = 0) (c2 : y2 * B2 = 0)
    (hu0 : u0 ∈ Icc (0:ℝ) 1) (hv0 : v0 ∈ Icc (0:ℝ) 1) (e0 : u0 * v0 = B0) (hu1 : u1 ∈ Icc (0:ℝ) 1) (hv1 : v1 ∈ Icc (0:ℝ) 1) (e1 : u1 * v1 = B0)
    (hu2 : u2 ∈ Icc (0:ℝ) 1) (hv2 : v2 ∈ Icc (0:ℝ) 1) (e2 : u2 * v2 = B1) (hu3 : u3 ∈ Icc (0:ℝ) 1) (hv3 : v3 ∈ Icc (0:ℝ) 1) (e3 : u3 * v3 = B1)
    (hu4 : u4 ∈ Icc (0:ℝ) 1) (hv4 : v4 ∈ Icc (0:ℝ) 1) (e4 : u4 * v4 = B2) (hu5 : u5 ∈ Icc (0:ℝ) 1) (hv5 : v5 ∈ Icc (0:ℝ) 1) (e5 : u5 * v5 = B2)
    (h : Ph γ y0 * T (ph γ y1) (ph γ y2) (Ph γ B0) (ph γ B1) (ph γ B2) (Ph γ u0 * Ph γ v0) (Ph γ u1 * Ph γ v1) (B0 ^ (1 - γ)) +
      Ph γ y1 * T (ph γ y0) (ph γ y2) (Ph γ B1) (ph γ B0) (ph γ B2) (Ph γ u2 * Ph γ v2) (Ph γ u3 * Ph γ v3) (B1 ^ (1 - γ)) +
      b0 γ * (Ph γ y2 * T (ph γ y0) (ph γ y1) (Ph γ B2) (ph γ B0) (ph γ B1) (Ph γ u4 * Ph γ v4) (Ph γ u5 * Ph γ v5) (B2 ^ (1 - γ))) ≤ 2 * kk γ) :
    B0 = 1 / 2 ∧ B1 = 1 / 2 ∧ y2 = 1 := by
  have k0 : 0 < kk γ := kk_pos
  have k1 : kk γ < 1 := kk_lt h1
  have b := b0_pos h0 h1
  have bb : kk γ * (1 - kk γ) < b0 γ * (1 + kk γ) := by
    have a1 := b0_big' h0 h1
    have a2 := kk_half h0
    have a3 : (7:ℝ) / 10 < cc := by nlinarith [cc_sq, cc_pos]
    have a4 : 1 ≤ cc * (1 + kk γ) := by nlinarith
    have a5 := mul_lt_mul_of_pos_right a1 (by linarith : 0 < 1 + kk γ)
    have a6 := mul_le_mul_of_nonneg_left a4 (mul_pos k0 (sub_pos.2 k1)).le
    linarith
  have g1 : (1 - γ) ≠ 0 := by linarith
  have z : (0:ℝ) ^ (1 - γ) = 0 := zero_rpow g1
  have pz := ph_zero (γ := γ) h0; have po := ph_one (γ := γ) h0; have Pz := Ph_zero (γ := γ) h0; have Po := Ph_one (γ := γ) h0
  have m0 := ph_mem h0 h1 hy0; have m1 := ph_mem h0 h1 hy1; have m2 := ph_mem h0 h1 hy2
  have P0 := Ph_ge h0 h1 hy0; have P1 := Ph_ge h0 h1 hy1; have P2 := Ph_ge h0 h1 hy2
  have Q0 := Ph_ge h0 h1 hB0; have Q1 := Ph_ge h0 h1 hB1; have Q2 := Ph_ge h0 h1 hB2
  have kn : 0 ≤ kk γ ^ 2 := sq_nonneg _
  rcases hB0.1.eq_or_lt with b0' | b0' <;> rcases hB1.1.eq_or_lt with b1' | b1' <;> rcases hB2.1.eq_or_lt with b2' | b2'
  · exfalso; linarith
  · exfalso
    have hB : B2 = 1 := by linarith
    have hy : y2 = 0 := by rw [hB, mul_one] at c2; exact c2
    subst hy; subst b0'; subst b1'; subst hB
    rw [W_one h0 hu4 hv4 e4, W_one h0 hu5 hv5 e5] at h
    simp only [pz, po, Pz, Po, one_rpow, z] at h
    exact absurd h (not_le.2 (caseC (k0.le.trans P0) (k0.le.trans P1) m0.1 m1.1 (W_zero h0 h1 hu0 hv0 e0) (W_zero h0 h1 hu2 hv2 e2) (two_dust h0 h1 hy0 hy1)))
  · exfalso
    have hB : B1 = 1 := by linarith
    have hy : y1 = 0 := by rw [hB, mul_one] at c1; exact c1
    subst hy; subst b0'; subst b2'; subst hB
    rw [W_one h0 hu3 hv3 e3, W_one h0 hu2 hv2 e2] at h
    simp only [pz, po, Pz, Po, one_rpow, z] at h
    have := caseB (r := ph γ y0) (W2 := Ph γ u0 * Ph γ v0) (W5 := Ph γ u5 * Ph γ v5) k0 k1 b.le P0 (k0.le.trans P2) m2.1 m2.2.1 m0.1 m0.2.1 (W_zero h0 h1 hu1 hv1 e1) (kn.trans (W_ge h0 h1 hu4 hv4))
    unfold T at h this
    linarith
  · exfalso
    have hy : y1 = 0 := (mul_eq_zero.1 c1).resolve_right b1'.ne'
    have hy' : y2 = 0 := (mul_eq_zero.1 c2).resolve_right b2'.ne'
    subst hy; subst hy'; subst b0'
    simp only [pz, po, Pz, Po, z] at h
    have := caseA (PB1 := Ph γ B1) (PB2 := Ph γ B2) (QB1 := ph γ B1) (QB2 := ph γ B2) (W1 := 0) (W3 := 0) (W5 := 0) (R1 := 0) (R2 := 0) k0 k1 b P0 m0.1 m0.2.1 m0.2.2 Q1 Q2
      (W_ge h0 h1 hu2 hv2) (W_ge h0 h1 hu4 hv4) bb
    unfold T at h this
    linarith
  · exfalso
    have hB : B0 = 1 := by linarith
    have hy : y0 = 0 := by rw [hB, mul_one] at c0; exact c0
    subst hy; subst b1'; subst b2'; subst hB
    rw [W_one h0 hu0 hv0 e0, W_one h0 hu1 hv1 e1] at h
    simp only [pz, po, Pz, Po, one_rpow, z] at h
    have := caseB (r := ph γ y1) (W2 := Ph γ u2 * Ph γ v2) (W5 := Ph γ u4 * Ph γ v4) k0 k1 b.le P1 (k0.le.trans P2) m2.1 m2.2.1 m1.1 m1.2.1 (W_zero h0 h1 hu3 hv3 e3) (kn.trans (W_ge h0 h1 hu5 hv5))
    unfold T at h this
    linarith
  · exfalso
    have hy : y0 = 0 := (mul_eq_zero.1 c0).resolve_right b0'.ne'
    have hy' : y2 = 0 := (mul_eq_zero.1 c2).resolve_right b2'.ne'
    subst hy; subst hy'; subst b1'
    simp only [pz, po, Pz, Po, z] at h
    have := caseA (PB1 := Ph γ B0) (PB2 := Ph γ B2) (QB1 := ph γ B0) (QB2 := ph γ B2) (W1 := 0) (W3 := 0) (W5 := 0) (R1 := 0) (R2 := 0) k0 k1 b P1 m1.1 m1.2.1 m1.2.2 Q0 Q2
      (W_ge h0 h1 hu0 hv0) (W_ge h0 h1 hu5 hv5) bb
    unfold T at h this
    linarith
  · have hy : y0 = 0 := (mul_eq_zero.1 c0).resolve_right b0'.ne'
    have hy' : y1 = 0 := (mul_eq_zero.1 c1).resolve_right b1'.ne'
    subst hy; subst hy'; subst b2'
    simp only [pz, po, Pz, Po, z] at h
    have two := two_fronts h0 h1 hu1 hv1 hu3 hv3 (by rw [e1, e3]; linarith)
    have tp : 0 ≤ Ph γ cc ^ 2 * tt γ * ((u1 - v1) ^ 2 + (u3 - v3) ^ 2) := mul_nonneg (mul_nonneg (sq_nonneg _) (tt_pos h0 h1).le) (by positivity)
    obtain ⟨r0, r1, r2⟩ := caseD (F := Ph γ cc ^ 2) b rfl m2.1 m2.2.1 m2.2.2 Q0 Q1 (by linarith) h
    have q0 : B0 = 1 / 2 := by
      by_contra hn
      have := Ph_lt h0 h1 hB0 hn; linarith
    refine ⟨q0, by linarith, ?_⟩
    have : y2 ^ γ = 1 := by
      have p := Ph_pos h0 h1 hy2
      unfold ph at r2
      exact mul_right_cancel₀ p.ne' (by linarith)
    by_contra hn
    have := rpow_lt_one hy2.1 (lt_of_le_of_ne hy2.2 hn) h0
    linarith
  · exfalso
    have hy : y0 = 0 := (mul_eq_zero.1 c0).resolve_right b0'.ne'
    have hy' : y1 = 0 := (mul_eq_zero.1 c1).resolve_right b1'.ne'
    have hy'' : y2 = 0 := (mul_eq_zero.1 c2).resolve_right b2'.ne'
    subst hy; subst hy'; subst hy''
    simp only [pz, Pz] at h
    have := mul_pos b (by linarith : 0 < Ph γ B2)
    unfold T at h
    linarith

end

end SR05
