/- SR06J: two leaves with different armies near `ε`: a plan that loses little divides the army into two nearly equal halves. -/
import SR06I

open Finset

set_option linter.unusedSectionVars false

namespace SR06

open Real SR03 SR04 SR05
open SR01 hiding stk
open Set (Icc)

variable {γ B C X Y Z ε : ℝ}

theorem single_i' {κ b d η e i p ct L : ℝ} (d0 : 0 < d) (db : 16 * d ≤ b) (b1 : b ≤ 1) (k1 : κ < 1) (k0 : 0 < κ) (hη : η ≤ d) (e0 : 0 < e) (i0 : 0 < i)
    (hi : (b - η) * e < i) (hp : i * (1 - d) ≤ p) (p1 : p ≤ 1) (cl : κ * (1 - d) * (e + e) ≤ ct) (c1 : ct ≤ d) (h : p + (1 - p) * ct ≤ L) :
    (2 * κ + η) * e ≤ L := by
  have d1 : 15 / 16 ≤ 1 - d := by linarith
  have A3 : i * (1 - d) * (1 - d) ≤ p * (1 - ct) := mul_le_mul hp (by linarith) (by linarith) ((mul_nonneg i0.le (by linarith)).trans hp)
  have A4 : (b - η) * e * ((1 - d) * (1 - d)) ≤ i * ((1 - d) * (1 - d)) := mul_le_mul_of_nonneg_right hi.le (by nlinarith)
  have A5 : 2 * d + η ≤ (b - η) * ((1 - d) * (1 - d)) := by
    have : 15 * d * ((15 / 16) * (15 / 16)) ≤ (b - η) * ((1 - d) * (1 - d)) := mul_le_mul (by linarith) (by nlinarith) (by norm_num) (by linarith)
    linarith
  have A6 := mul_le_mul_of_nonneg_right A5 e0.le
  have A7 : κ * d * e ≤ d * e := by nlinarith [mul_pos d0 e0]
  linarith

theorem single_k' {κ d η e i p ct L : ℝ} (k0 : 0 < κ) (d0 : 0 < d) (dk : 16 * d ≤ 1 - κ) (hη : η ≤ d) (e0 : 0 < e) (i0 : 0 < i)
    (hp : e * (1 - d) ≤ p) (p1 : p ≤ 1) (cl : κ * (1 - d) * (i + e) ≤ ct) (c1 : ct ≤ d) (h : p + (1 - p) * ct ≤ L) :
    (2 * κ + η) * e ≤ L := by
  have A3 : e * (1 - d) * (1 - d) ≤ p * (1 - ct) := mul_le_mul hp (by linarith) (by linarith) ((mul_nonneg e0.le (by linarith)).trans hp)
  have A4 : κ * (1 - d) * e ≤ κ * (1 - d) * (i + e) := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg k0.le (by linarith))
  have A5 : 2 * κ + η ≤ κ * (1 - d) + (1 - d) * (1 - d) := by nlinarith
  have A6 := mul_le_mul_of_nonneg_right A5 e0.le
  linarith

/-- An affine function of a number in `[0,1]` with values in `[0,2]` at the ends. -/
theorem aff {q q' A B : ℝ} (hA : 0 ≤ A) (hA' : A ≤ 2) (hB : 0 ≤ B) (hB' : B ≤ 2) : (q * A + (1 - q) * B) - (q' * A + (1 - q') * B) ≤ 2 * |q - q'| := by
  have : (q * A + (1 - q) * B) - (q' * A + (1 - q') * B) = (q - q') * (A - B) := by ring
  rw [this]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)

section
variable (h0 : 0 < γ) (h1 : γ < 1)
include h0 h1

theorem low_mem {B Z u : ℝ} (hB : B ∈ Icc (0:ℝ) 1) (hZ : Z ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc B 1) (hB0 : 0 < B) : 0 ≤ low γ B Z u ∧ low γ B Z u ≤ 1 := by
  obtain ⟨z1, z2, -⟩ := ph_mem h0 h1 hZ
  have u0 : 0 < u := hB0.trans_le hu.1
  have m : B / u ∈ Icc (0:ℝ) 1 := ⟨by positivity, by rw [div_le_one u0]; exact hu.1⟩
  have a1 := Ph_pos h0 h1 m; have a2 := Ph_le h0 h1 m
  have b1 := Ph_pos h0 h1 (u := u) ⟨u0.le, hu.2⟩; have b2 := Ph_le h0 h1 (u := u) ⟨u0.le, hu.2⟩
  have c1 := Ph_pos h0 h1 hB; have c2 := Ph_le h0 h1 hB
  have p1 := rpow_nonneg hB.1 γ; have p2 := rpow_le_one hB.1 hB.2 h0.le
  have ab : Ph γ (B / u) * Ph γ u ≤ 1 := mul_le_one₀ a2 b1.le b2
  have ab0 : 0 < Ph γ (B / u) * Ph γ u := by positivity
  have e : low γ B Z u = (1 - ph γ Z) / 2 * (B ^ γ * (Ph γ (B / u) * Ph γ u + Ph γ B)) := rfl
  rw [e]
  have k1 : 0 ≤ (1 - ph γ Z) / 2 := by linarith
  have k2 : (1 - ph γ Z) / 2 ≤ 1 / 2 := by linarith
  have k3 : B ^ γ * (Ph γ (B / u) * Ph γ u + Ph γ B) ≤ 2 := by nlinarith
  have k4 : 0 ≤ B ^ γ * (Ph γ (B / u) * Ph γ u + Ph γ B) := by positivity
  exact ⟨mul_nonneg k1 k4, by nlinarith⟩

set_option maxHeartbeats 1000000 in
/-- The loss moves slowly with the first two chances. -/
theorem loss3_lip {q0 q1 q0' q1' q2 B0 B1 B2 u0 u1 u2 u3 u4 u5 : ℝ} (hq0 : q0 ∈ Icc (0:ℝ) 1) (hq1 : q1 ∈ Icc (0:ℝ) 1) (hq0' : q0' ∈ Icc (0:ℝ) 1) (hq1' : q1' ∈ Icc (0:ℝ) 1) (hq2 : q2 ∈ Icc (0:ℝ) 1)
    (h0' : 0 < B0) (h1' : 0 < B1) (h2' : 0 < B2) (s : B0 + B1 + B2 = 1) (hu0 : u0 ∈ Icc B0 1) (hu1 : u1 ∈ Icc B0 1) (hu2 : u2 ∈ Icc B1 1) (hu3 : u3 ∈ Icc B1 1) (hu4 : u4 ∈ Icc B2 1) (hu5 : u5 ∈ Icc B2 1) :
    loss3 γ q0' q1' q2 B0 B1 B2 u0 u1 u2 u3 u4 u5 ≤ loss3 γ q0 q1 q2 B0 B1 B2 u0 u1 u2 u3 u4 u5 + 2 * |q0' - q0| + 2 * |q1' - q1| := by
  have m0 : B0 ∈ Icc (0:ℝ) 1 := ⟨h0'.le, by linarith⟩
  have m1 : B1 ∈ Icc (0:ℝ) 1 := ⟨h1'.le, by linarith⟩
  have m2 : B2 ∈ Icc (0:ℝ) 1 := ⟨h2'.le, by linarith⟩
  obtain ⟨a0, a0', -⟩ := ph_mem h0 h1 m0; obtain ⟨a1, a1', -⟩ := ph_mem h0 h1 m1; obtain ⟨a2, a2', -⟩ := ph_mem h0 h1 m2
  obtain ⟨l1, l1'⟩ := low_mem h0 h1 m1 m2 hu3 h1'; obtain ⟨l2, l2'⟩ := low_mem h0 h1 m2 m1 hu5 h2'
  obtain ⟨l3, l3'⟩ := low_mem h0 h1 m0 m2 hu1 h0'; obtain ⟨l4, l4'⟩ := low_mem h0 h1 m2 m0 hu4 h2'
  obtain ⟨l5, l5'⟩ := low_mem h0 h1 m0 m1 hu0 h0'; obtain ⟨l6, l6'⟩ := low_mem h0 h1 m1 m0 hu2 h1'
  obtain ⟨q01, q02⟩ := hq0; obtain ⟨q11, q12⟩ := hq1; obtain ⟨q01', q02'⟩ := hq0'; obtain ⟨q11', q12'⟩ := hq1'; obtain ⟨q21, q22⟩ := hq2
  -- mixtures of four numbers
  have mix : ∀ {p q a b c d : ℝ}, 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 → 0 ≤ a → a ≤ 2 → 0 ≤ b → b ≤ 2 → 0 ≤ c → c ≤ 2 → 0 ≤ d → d ≤ 2 →
      0 ≤ p * q * a + p * (1 - q) * b + (1 - p) * q * c + (1 - p) * (1 - q) * d ∧ p * q * a + p * (1 - q) * b + (1 - p) * q * c + (1 - p) * (1 - q) * d ≤ 2 := by
    intro p q a b c d p0 p1 q0 q1 a0 a1 b0 b1 c0 c1 d0 d1
    have e1 : 0 ≤ 1 - p := by linarith
    have e2 : 0 ≤ 1 - q := by linarith
    refine ⟨by positivity, ?_⟩
    have f1 := mul_le_mul_of_nonneg_left a1 (mul_nonneg p0 q0); have f2 := mul_le_mul_of_nonneg_left b1 (mul_nonneg p0 e2)
    have f3 := mul_le_mul_of_nonneg_left c1 (mul_nonneg e1 q0); have f4 := mul_le_mul_of_nonneg_left d1 (mul_nonneg e1 e2)
    linarith
  obtain ⟨g1, g2⟩ := mix q11' q12' q21 q22 (a := B0 + B1 + B2) (b := low γ B0 B1 u0 + low γ B1 B0 u2) (c := low γ B0 B2 u1 + low γ B2 B0 u4) (d := ph γ B0)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) a0 (by linarith)
  obtain ⟨g3, g4⟩ := mix q11' q12' q21 q22 (a := low γ B1 B2 u3 + low γ B2 B1 u5) (b := ph γ B1) (c := ph γ B2) (d := 0)
    (by linarith) (by linarith) a1 (by linarith) a2 (by linarith) le_rfl (by norm_num)
  obtain ⟨g5, g6⟩ := mix q01 q02 q21 q22 (a := B0 + B1 + B2) (b := low γ B0 B1 u0 + low γ B1 B0 u2) (c := low γ B1 B2 u3 + low γ B2 B1 u5) (d := ph γ B1)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) a1 (by linarith)
  obtain ⟨g7, g8⟩ := mix q01 q02 q21 q22 (a := low γ B0 B2 u1 + low γ B2 B0 u4) (b := ph γ B0) (c := ph γ B2) (d := 0)
    (by linarith) (by linarith) a0 (by linarith) a2 (by linarith) le_rfl (by norm_num)
  have t1 := aff (q := q0') (q' := q0) g1 g2 g3 g4
  have t2 := aff (q := q1') (q' := q1) g5 g6 g7 g8
  unfold loss3
  linarith

/-- `ph` is uniformly continuous. -/
theorem ph_unif {δ : ℝ} (hδ : 0 < δ) : ∃ ξ > 0, ∀ v ∈ Icc (0:ℝ) 1, ∀ v' ∈ Icc (0:ℝ) 1, |v - v'| < ξ → |ph γ v - ph γ v'| < δ := by
  have c : ContinuousOn (ph γ) (Icc 0 1) := fun v hv => by
    unfold ph
    exact ((Real.continuous_rpow_const h0.le).continuousAt.mul (Ph_cont h0 h1 hv)).continuousWithinAt
  obtain ⟨ξ, hξ, H⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous c) δ hδ
  exact ⟨ξ, hξ, fun v hv v' hv' h => H v hv v' hv' h⟩

end

end SR06
