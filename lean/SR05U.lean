/- SR05U: near the tie each of the four rulers attacks as soon as he is asked, whatever has happened in the round before. -/
import SR05S

open Finset

set_option linter.unusedSectionVars false

namespace SR05

open Real SR03 SR04
open SR01 hiding stk
open Set (Icc)

variable {γ B C X Y Z ε J : ℝ}

section
variable (h0 : 0 < γ) (h1 : γ < 1)
include h0 h1

omit h0 h1 in
theorem num_att {y w d q s ct : ℝ} (y0 : 0 < y) (d0 : 0 < d) (d1 : d ≤ 1 / 16) (qd : q < d) (sd : s < d) (h : y * (1 - d) ≤ w) (hw : 0 ≤ w)
    (hc : ct ≤ 17 / 16 * (q + s)) : y * (1 - 4 * d) ≤ w * (1 - ct) := by
  have a1 : y * (1 - d) * (1 - 17 / 8 * d) ≤ w * (1 - ct) := mul_le_mul h (by linarith) (by linarith) hw
  have : y * (1 - 4 * d) ≤ y * ((1 - d) * (1 - 17 / 8 * d)) := by
    refine mul_le_mul_of_nonneg_left ?_ y0.le
    nlinarith
  linarith

omit h0 h1 in
theorem num_mid {y w d x κ ct a1 a2 : ℝ} (y0 : 0 < y) (y1 : y ≤ 1) (d0 : 0 < d) (k1 : κ ≤ 1) (k2 : 0 ≤ κ) (x0 : 0 < x) (x1 : x ≤ 1)
    (h : y * (1 - d) ≤ w) (hw : 0 ≤ w) (hw1 : w ≤ 1) (yd : y ≤ d) (cl : κ * (1 - d) * x ≤ ct) (h1 : a1 ≤ 1 - x * (1 - 4 * d)) (h2 : a2 ≤ 1 - x * (1 - 4 * d)) :
    (1 - w) * ((1 - ct + a1 + a2) / 3) ≤ 1 - y * (1 - 2 * d) - ((κ + 2) / 3 - 4 * d) * x := by
  have dq : d * x * κ ≤ d * x := mul_le_of_le_one_right (by positivity) k1
  set β := ((κ + 2) / 3 - 3 * d) * x with hβ
  have t1 : (1 - ct + a1 + a2) / 3 ≤ 1 - β := by rw [hβ]; linarith
  have dx : 0 < d * x := by positivity
  have t0 : β ≤ x := by
    have := mul_le_mul_of_nonneg_right (by linarith : (κ + 2) / 3 ≤ 1) x0.le
    rw [hβ]; linarith
  have a1 := mul_le_mul_of_nonneg_left t1 (by linarith : 0 ≤ 1 - w)
  have a2 := mul_le_mul_of_nonneg_left t0 hw
  have a3 := mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ 1 - x)
  have a4 : y * (1 - d) * x ≤ d * x := by
    refine mul_le_mul_of_nonneg_right ?_ x0.le
    have : 0 ≤ y * d := by positivity
    linarith
  have a7 : 0 ≤ y * d := by positivity
  have : ((κ + 2) / 3 - 4 * d) * x = β - d * x := by rw [hβ]; ring
  rw [this]
  linarith

omit h0 h1 in
theorem num_mix {p a a' b : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (ha : a ≤ b) (ha' : a' ≤ b) : p * a + (1 - p) * a' ≤ b := by
  have := mul_le_mul_of_nonneg_left ha hp; have := mul_le_mul_of_nonneg_left ha' (by linarith : 0 ≤ 1 - p); linarith

set_option maxHeartbeats 1000000 in
/-- **The attack of an outer ruler** `i` with a small army when the two others are small as well. -/
theorem leaf_num {β d : ℝ} (hβ : 0 < β) (hd : 0 < d) (hd' : d ≤ 1 / 16) : ∃ r > 0, ∀ I Q S : ℝ, 0 < I → I < r → 0 < Q → Q < r → 0 < S → S < r →
    β * (Q ^ γ + S ^ γ) ≤ Q ^ γ → β * (Q ^ γ + S ^ γ) ≤ S ^ γ →
    ∀ {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c : Config V} {i j k m : V} {K : Config V → Finset V → Set (V → ℝ)} {X : ℝ}, Sys M K → Nice M → M.f = tullock γ →
    Good c → total c = 1 → Fan M c j i k m X I Q S →
    (∃ a l, ValidPlan M i c (a :: l) ∧ ∀ A ∈ Phi M (fun c' => K c' ∅) i (a :: l) c, I ^ γ * (1 - 4 * d) ≤ A i) ∧
    ∀ A, War M K c i A → A j ≤ 1 - I ^ γ * (1 - 2 * d) - ((kk γ + 2) / 3 - 4 * d) * (Q ^ γ + S ^ γ) ∧
      A k ≤ ((kk γ + 2) / 3 + d) * Q ^ γ ∧ A m ≤ ((kk γ + 2) / 3 + d) * S ^ γ ∧
      A i = win (tullock γ) I (1 - I - Q - S) * (1 - cut γ Q S (us γ Q S)) ∧
      A j = (1 - win (tullock γ) I (1 - I - Q - S)) * ((1 - cut γ Q S (us γ Q S) + am (tullock γ) (1 - Q - S) Q S + am (tullock γ) (1 - Q - S) S Q) / 3) ∧
      A k = win (tullock γ) I (1 - I - Q - S) * lo γ Q (us γ Q S) + (1 - win (tullock γ) I (1 - I - Q - S)) *
        ((lo γ Q (us γ Q S) + ae (tullock γ) (1 - Q - S) Q S + ah (tullock γ) (1 - Q - S) S Q) / 3) ∧
      A m = win (tullock γ) I (1 - I - Q - S) * lo γ S (1 - us γ Q S) + (1 - win (tullock γ) I (1 - I - Q - S)) *
        ((lo γ S (1 - us γ Q S) + ah (tullock γ) (1 - Q - S) Q S + ae (tullock γ) (1 - Q - S) S Q) / 3) := by
  have k0 := kk_pos (γ := γ); have k1 := kk_lt h1; have k2 := kk_half h0
  obtain ⟨r1, hr1, H1⟩ := dust_Al h0 h1 hβ
  obtain ⟨r2, hr2, H2⟩ := cut_low h0 h1 hβ hd
  obtain ⟨r3, hr3, H3⟩ := dust_small h0 h1 hd
  obtain ⟨ρ, hρ, HP⟩ := Metric.eventually_nhds_iff.1 ((Ph_cont h0 h1 (u := 1 / 2) ⟨by norm_num, by norm_num⟩).eventually_lt continuousAt_const
    (by rw [Ph_half]; linarith : Ph γ (1 / 2) < kk γ + d))
  obtain ⟨r4, hr4, H4⟩ := dust_near h0 h1 hβ (ρ := min ρ (1 / 4)) (by positivity)
  have e1 := min_le_left ρ (1 / 4); have e2 := min_le_right ρ (1 / 4)
  refine ⟨min (min r1 r2) (min (min r3 r4) (1 / 16)), by positivity, fun I Q S hI hIr hQ hQr hS hSr b1 b2 V _ _ M c i j k m K X H hM hf hc hT h => ?_⟩
  have m1 := (min_le_left (min r1 r2) (min (min r3 r4) (1 / 16))).trans (min_le_left _ _)
  have m2 := (min_le_left (min r1 r2) (min (min r3 r4) (1 / 16))).trans (min_le_right _ _)
  have m3 := (min_le_right (min r1 r2) (min (min r3 r4) (1 / 16))).trans ((min_le_left _ _).trans (min_le_left _ _))
  have m4 := (min_le_right (min r1 r2) (min (min r3 r4) (1 / 16))).trans ((min_le_left _ _).trans (min_le_right _ _))
  have m5 := (min_le_right (min r1 r2) (min (min r3 r4) (1 / 16))).trans (min_le_right _ _)
  have t1 : X + I + Q + S = 1 := by rw [← hT]; exact (h.sumR hc).symm
  have hX : X = 1 - I - Q - S := by linarith
  have hIX : I + X = 1 - Q - S := by linarith
  have R := H1 Q S hQ (by linarith) hS (by linarith) b1 b2
  rw [← hf, ← hIX] at R
  obtain ⟨⟨a, l, hl, g⟩, E⟩ := leaf_al H hM hc h R
  rw [hf, hX, show I + (1 - I - Q - S) = 1 - Q - S by ring] at E
  rw [hf, hX] at g
  have cl := H2 Q S hQ (by linarith) hS (by linarith) b1 b2
  obtain ⟨i1, i2⟩ := H3 I hI (by linarith)
  obtain ⟨q1, q2⟩ := H3 Q hQ (by linarith)
  obtain ⟨s1, s2⟩ := H3 S hS (by linarith)
  have i0 := rpow_pos_of_pos hI γ; have q0 := rpow_pos_of_pos hQ γ; have s0 := rpow_pos_of_pos hS γ
  have qd : Q ≤ d := q2.trans (by have := mul_le_mul_of_nonneg_left (by linarith : Q ^ γ ≤ 1) hd.le; linarith)
  have sd : S ≤ d := s2.trans (by have := mul_le_mul_of_nonneg_left (by linarith : S ^ γ ≤ 1) hd.le; linarith)
  obtain ⟨c1, c2, c3, -, c5⟩ := dust_bd h0 h1 hd hd' hQ hS q1 s1 qd sd (X := 1 - Q - S) (by ring)
  obtain ⟨c1', c2', c3', -, c5'⟩ := dust_bd h0 h1 hd hd' hS hQ s1 q1 sd qd (X := 1 - Q - S) (by ring)
  have near := H4 Q S hQ (by linarith) hS (by linarith) b1 b2
  set u := us γ Q S with hu
  obtain ⟨n1, n2⟩ := abs_lt.1 near
  have u1 : 1 / 4 < u := by linarith
  have u2 : u < 3 / 4 := by linarith
  have P1 : Ph γ u < kk γ + d := HP (by rw [Real.dist_eq]; linarith)
  have lo1 : ∀ {Y v : ℝ}, 0 < Y → Y ≤ 1 / 16 → 1 / 4 < v → v < 3 / 4 → Ph γ v < kk γ + d → 0 ≤ lo γ Y v ∧ lo γ Y v ≤ (kk γ + d) * Y ^ γ := by
    intro Y v hY hY' v1 v2 hP
    have y0 := rpow_pos_of_pos hY γ
    have mm : Y / v ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity, by rw [div_le_one (by linarith)]; linarith⟩
    have p1 := Ph_pos h0 h1 mm; have p2 := Ph_le h0 h1 mm
    have p3 := Ph_pos h0 h1 (u := v) ⟨by linarith, by linarith⟩
    unfold lo
    refine ⟨by positivity, ?_⟩
    have : Ph γ (Y / v) * Ph γ v ≤ kk γ + d := by
      have := mul_le_mul_of_nonneg_right p2 p3.le; linarith
    have := mul_le_mul_of_nonneg_left this y0.le; linarith
  obtain ⟨L1, L2⟩ := lo1 hQ (by linarith) u1 u2 P1
  obtain ⟨L3, L4⟩ := lo1 hS (by linarith) (by linarith : 1 / 4 < 1 - u) (by linarith) (by rw [Ph_symm]; exact P1)
  have p1 := win_dust h0 h1 (d := d) (by linarith) hI (by linarith : 0 < 1 - I - Q - S) (by linarith) i1
  have p2 := win_nonneg (γ := γ) hI.le (by linarith : 0 ≤ 1 - I - Q - S)
  have p3 := win_le_one (γ := γ) hI.le (by linarith : 0 < 1 - I - Q - S)
  have p4 : win (tullock γ) I (1 - I - Q - S) ≤ 1 := p3
  have hcut : cut γ Q S u = lo γ Q u + lo γ S (1 - u) := rfl
  have kd : kk γ + d ≤ 17 / 16 := by linarith
  have cu : cut γ Q S u ≤ (kk γ + d) * (Q ^ γ + S ^ γ) := by rw [hcut]; linarith only [L2, L4]
  have cu' : cut γ Q S u ≤ 17 / 16 * (Q ^ γ + S ^ γ) := cu.trans (mul_le_mul_of_nonneg_right kd (by positivity))
  constructor
  · refine ⟨a, l, hl, fun A hA => ?_⟩
    rw [g A hA]
    exact num_att i0 hd hd' q1 s1 p1 p2 cu'
  intro A hA
  obtain ⟨E1, E2, E3, E4⟩ := E A hA
  refine ⟨?_, ?_, ?_, E1, E2, E3, E4⟩
  · rw [E2]
    exact num_mid i0 (by linarith only [i1, hd']) hd k1.le k0.le (by positivity) (by linarith only [q1, s1, hd']) p1 p2 p4 i1.le cl c5 (by rw [add_comm (Q ^ γ)]; exact c5')
  · rw [E3]
    refine num_mix p2 p4 (L2.trans (mul_le_mul_of_nonneg_right (by linarith only [k1]) q0.le)) ?_
    have := mul_pos hd q0; linarith only [L2, c2, c3, this]
  · rw [E4]
    refine num_mix p2 p4 (L4.trans (mul_le_mul_of_nonneg_right (by linarith only [k1]) s0.le)) ?_
    have := mul_pos hd s0; linarith only [L4, c2', c3', this]

end

end SR05
