/- SR06U: **five rulers, the largest stake inherits**: the numbers. -/
import SR06RA
import SR06S

open Filter Topology

set_option linter.unusedSectionVars false

namespace SR06

open Real SR03 SR04 SR05
open SR01 hiding stk
open Set (Icc)

variable {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1)
include h0 h1

/-- What `o` keeps when all of his attacks succeed. -/
noncomputable def EmV (γ Q R : ℝ) : ℝ := 1 - cut γ Q R (us γ Q R)

omit h0 h1 in
theorem ratio_dust {b x y r : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (hy : 0 < y) (h : |x / y - b| < r) (hr : r ≤ b / 4) :
    b / 4 * (x + y) < x ∧ b / 4 * (x + y) < y := by
  obtain ⟨q1, q2⟩ := abs_lt.1 h
  have e1 : 3 / 4 * b < x / y := by linarith
  have e2 : x / y < 5 / 4 * b := by linarith
  rw [lt_div_iff₀ hy] at e1; rw [div_lt_iff₀ hy] at e2
  have k1 : b * y ≤ y := mul_le_of_le_one_left hy.le hb'
  have x0 : 0 < x := by have := mul_pos hb hy; nlinarith
  have k2 : b * x ≤ x := mul_le_of_le_one_left x0.le hb'
  have k3 : 0 < b * y := mul_pos hb hy
  constructor <;> nlinarith

set_option maxHeartbeats 1000000 in
theorem big_win {r : ℝ} (hr : 0 < r) : ∃ ε J0 σ : ℝ, 0 < ε ∧ ε < r ∧ 0 < J0 ∧ J0 < r ∧ 0 < σ ∧ σ < 1 ∧ |J0 ^ γ / ε ^ γ - b0 γ| < r ∧ L0 γ ε J0 < L1 γ ε J0 ∧ J0 + ε + ε < 1 / 2 ∧
    0 ≤ EmV γ J0 ε ∧ ∀ L > 0, ∃ η > 0, ∀ δ1 > 0, ∃ δ, 0 < δ ∧ δ < δ1 ∧ σ * δ < 1 - J0 - ε - ε ∧ (1 - σ) * δ < ε ∧ ∃ P Q F μ : ℝ,
      (∀ t ∈ Icc (0:ℝ) 1, P * t ^ γ + Q * (1 - t) ^ γ + μ ≤ F) ∧
      Win γ true L P Q F μ δ (1 - J0 - ε - ε - σ * δ) (ε - (1 - σ) * δ) (σ * δ) (WM γ (ε, ε, J0, 0) / 4) (WH γ (ε, ε, J0, 0) / 4) (WM γ (ε, ε, J0, 0) / 4 + η)
        (WN γ (ε, ε, J0, 0) / 4 + η) (EmV γ J0 ε) := by
  have bp := b0_pos h0 h1
  have k0 := kk_pos (γ := γ); have k1 := kk_lt h1
  obtain ⟨ρ, hρ, PK⟩ := pick_ok h0 h1
  obtain ⟨r1, hr1, SN⟩ := star_nums h0 h1 (ρ := min ρ 1) (by positivity)
  set ρt := min (r / 2) (min (b0 γ / 4) 1) with hρt
  have t1 : ρt ≤ r / 2 := min_le_left _ _
  have t2 : ρt ≤ b0 γ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have t3 : ρt ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have t0 : 0 < ρt := by positivity
  obtain ⟨M, hM, r2, hr2, r3, hr3, TI⟩ := tie h0 h1 (ρ := ρt) t0 (by linarith)
  obtain ⟨r4, hr4, DS⟩ := dust_small h0 h1 (d := min ρ 1 / 8) (by positivity)
  obtain ⟨r5, hr5, DT⟩ := dust_small h0 h1 (d := 1 / 4) (by norm_num)
  set q := min (min r r1) (min r4 (min r5 (1 / 8))) with hq
  have q0 : 0 < q := by positivity
  have q1 : q ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have q2 : q ≤ r1 := (min_le_left _ _).trans (min_le_right _ _)
  have q3 : q ≤ r4 := (min_le_right _ _).trans (min_le_left _ _)
  have q4 : q ≤ r5 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have q5 : q ≤ 1 / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  -- `Js` is small when `ε` is
  have cp : ContinuousAt (fun x : ℝ => x ^ γ) 0 := Real.continuousAt_rpow_const _ _ (Or.inr h0.le)
  obtain ⟨r6, hr6, C6⟩ := Metric.eventually_nhds_iff.1 (cp.eventually_lt (g := fun _ => q ^ γ / 2) continuousAt_const (by
    simp only [zero_rpow h0.ne']; positivity))
  set ε := min (min q r3) r6 / 2 with hε
  have ε0 : 0 < ε := by positivity
  have mn : 0 < min (min q r3) r6 := by positivity
  have e1 : ε < q := by have := (min_le_left (min q r3) r6).trans (min_le_left _ _); linarith
  have e2 : ε < r3 := by have := (min_le_left (min q r3) r6).trans (min_le_right _ _); linarith
  have e3 : ε < r6 := by have := min_le_right (min q r3) r6; linarith
  have eg := rpow_pos_of_pos ε0 γ
  have e4 : ε ^ γ < q ^ γ / 2 := C6 (by rw [Real.dist_eq, sub_zero, abs_of_pos ε0]; exact e3)
  obtain ⟨A1, A2, Js, j0, jr, jb, je⟩ := TI ε ε0 e2
  -- `J0` a little below `Js`
  have c1 : ContinuousAt (fun x : ℝ => |x ^ γ / ε ^ γ - b0 γ|) Js := (((Real.continuousAt_rpow_const _ _ (Or.inr h0.le)).div_const _).sub continuousAt_const).abs
  have ev := ((c1.eventually_lt continuousAt_const jb).and (lt_mem_nhds j0)).filter_mono (nhdsWithin_le_nhds (s := Set.Iio Js))
  obtain ⟨J0, ⟨w1, w2⟩, w3⟩ := (ev.and self_mem_nhdsWithin).exists
  have w3 : J0 < Js := w3
  have jg := rpow_pos_of_pos w2 γ
  have LT : L0 γ ε J0 < L1 γ ε J0 := by
    obtain ⟨a1, -, a3, a4⟩ := A1 J0 Js w2 w3.le jr
    have dp : 0 < Js ^ γ - J0 ^ γ := sub_pos.2 (rpow_lt_rpow w2.le w3 h0)
    have a5 := mul_le_mul_of_nonneg_right a4 dp.le
    have := (abs_le.1 (a3.trans a5)).1; have := (abs_le.1 (a3.trans a5)).2
    linarith
  have b1 : b0 γ ≤ 1 := by
    have q := sq_nonneg (Ph γ cc); have := kk_lt h1; unfold b0; linarith
  have Jq : J0 < q := by
    by_contra hh; push Not at hh
    have := rpow_le_rpow q0.le hh h0.le
    have w := (abs_lt.1 w1).2
    have : J0 ^ γ / ε ^ γ < 2 := by linarith
    rw [div_lt_iff₀ eg] at this
    linarith
  obtain ⟨f1, -⟩ := DS ε ε0 (by linarith)
  obtain ⟨n1, n2, n3, n4⟩ := SN ε J0 ε0 (by linarith) w2 (by linarith) (by
    have := A2 J0 w2 (by linarith) w1
    have a : (2 * kk γ + 4 * ρt) * ε ^ γ ≤ 6 * ε ^ γ := mul_le_mul_of_nonneg_right (by linarith) eg.le
    linarith)
  have m1 : min ρ 1 ≤ ρ := min_le_left _ _
  have m2 : min ρ 1 ≤ 1 := min_le_right _ _
  set a := 1 - J0 - ε - ε with ha
  have a1 : 1 / 2 < a := by linarith
  have a2 : a < 1 := by linarith
  have ag := rpow_pos_of_pos (by linarith : 0 < a) γ
  have al : (1:ℝ) / 2 ≤ a ^ γ := by
    have f1 := rpow_le_rpow_of_exponent_ge (by linarith : 0 < a) a2.le h1.le; rw [rpow_one] at f1; linarith
  have au : a ^ γ ≤ 1 := rpow_le_one (by linarith) a2.le h0.le
  have V0 : 0 ≤ EmV γ J0 ε := by
    have := (cut_dust h0 h1 w2 ε0 (by linarith)).1
    have := (DT ε ε0 (by linarith)).1; have := (DT J0 w2 (by linarith)).1
    unfold EmV; linarith
  set Cm := WM γ (ε, ε, J0, 0) / 4 with hCm
  set Ch := WH γ (ε, ε, J0, 0) / 4 with hCh
  set Cn := WN γ (ε, ε, J0, 0) / 4 with hCn
  have hm : 1 - min ρ 1 / 2 ≤ Cm := by rw [hCm]; linarith
  have Ch0 : 0 < Ch := by rw [hCh]; linarith
  have Cn0 : 0 ≤ Cn := by rw [hCn]; linarith
  have Cnh : Cn < Ch := by rw [hCn, hCh]; linarith
  have Cm0 : 0 < Cm := by linarith
  have ch : 1 / 5 * ε ^ γ ≤ Ch := by rw [hCh]; linarith
  obtain ⟨-, t, tm, tt⟩ := PK (Ch / ε ^ γ) (Cm / a ^ γ) (1 / a ^ γ) (by rw [le_div_iff₀ eg]; exact ch) (by rw [div_le_iff₀ ag]; linarith) (by rw [le_div_iff₀ ag]; linarith)
    (by rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) ag.le)
  obtain ⟨σ, s0, s1, s2, s3, μ, hμ, s4⟩ := pick2 h0 h1 (P := Cm / a ^ γ) (Q0 := Cn / ε ^ γ) (Q := Ch / ε ^ γ) (R := 1 / a ^ γ) (by positivity) (div_lt_div_of_pos_right Cnh eg)
    (by positivity) ⟨1 - t, ⟨by linarith [tm.2], by linarith [tm.1]⟩, by rw [sub_sub_cancel]; linarith⟩
  refine ⟨ε, J0, σ, ε0, by linarith, w2, by linarith, s0, s1, by linarith, LT, by linarith, V0, fun L hL => ?_⟩
  obtain ⟨η, hη, X⟩ := Win.ex h0 h1 (w := true) (a := a) (b := ε) (A0 := Cm) (B0 := Cn) (A1 := Cm) (C0 := Ch) (L := L) (V := EmV γ J0 ε) (by linarith) ε0 Cm0.le Cn0 Cm0 Ch0 hL V0 s0 s1 s2 s3 hμ
  refine ⟨η, hη, fun δ1 hδ1 => ?_⟩
  obtain ⟨δ, d0, d1, d2, d3, W⟩ := X δ1 hδ1
  exact ⟨δ, d0, d1, d2, d3, _, _, _, _, s4, W⟩

end SR06
