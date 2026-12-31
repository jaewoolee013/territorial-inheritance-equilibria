/- SR06YD: the conditions of `Loc` hold near the tie of a star with two nearly equal leaves. -/
import SR06YB
import SR06YC

open Filter Topology

set_option linter.unusedSectionVars false

namespace SR06

open Real SR03 SR04 SR05
open SR01 hiding stk
open Set (Icc)

variable {γ : ℝ}

section
variable (h0 : 0 < γ) (h1 : γ < 1)
include h0 h1

/-- With equal leaves the loss after a beaten third neighbour is least for equal halves. -/
theorem Bf_least : ∃ r > 0, ∀ ε C y : ℝ, 0 < ε → ε < r → 0 < C → C < r → |y| < r → Bf γ ε ε C 0 ≤ Bf γ ε ε C y := by
  obtain ⟨N, hN, r2, hr2, H2⟩ := dust_mid h0 h1
  obtain ⟨m0, hm0, r3, hr3, H3⟩ := S0_least h0 h1
  obtain ⟨r5, hr5, H5⟩ := dust_small h0 h1 (d := m0 / (16 * N)) (by positivity)
  refine ⟨min (min (min r2 r3) r5) (1 / 8) / 2, by positivity, fun ε C y a1 a2 a3 a4 a5 => ?_⟩
  have m4 := min_le_right (min (min r2 r3) r5) (1 / 8); have m0' := min_le_left (min (min r2 r3) r5) (1 / 8)
  have m1 := m0'.trans ((min_le_left (min r2 r3) r5).trans (min_le_left _ _)); have m2 := m0'.trans ((min_le_left (min r2 r3) r5).trans (min_le_right _ _)); have m3 := m0'.trans (min_le_right (min r2 r3) r5)
  obtain ⟨y1, y2⟩ := abs_lt.1 a5
  rw [(ABf_L h0 h1 a1 a3 (by linarith)).2]
  unfold Bf
  have ub : EmV γ (1 / 2 - C / 2 + y) (1 / 2 - C / 2 - y) ≤ ph γ C + N * y ^ 2 := by
    obtain ⟨⟨s, hs⟩, b⟩ := us_row h0 h1 (X := C) (Y := 1 / 2 - C / 2 + y) (Z := 1 / 2 - C / 2 - y) a3 (by linarith) (by linarith) (by ring)
    unfold EmV; rw [← (b s hs).1]
    exact H2 y C s (by linarith) a3 (by linarith) hs.1 hs.2.1
  set W := EmV γ (1 / 2 - C / 2 + y) (1 / 2 - C / 2 - y)
  have yy : y = ((1 / 2 - C / 2 + y) - (1 / 2 - C / 2 - y)) / 2 := by ring
  rw [show N * y ^ 2 = N * (((1 / 2 - C / 2 + y) - (1 / 2 - C / 2 - y)) / 2) ^ 2 by rw [← yy]] at ub
  set Ba := 1 / 2 - C / 2 + y with hBa
  set Bb := 1 / 2 - C / 2 - y with hBb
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
  have e : N1 γ Ba Bb (xq γ Ba ε (ε ^ γ)) (xq γ Bb ε (ε ^ γ)) W = ε ^ γ * S1 γ Ba Bb ε (ε ^ γ) C (C ^ γ) + (ε ^ γ) ^ 2 * P * (ph γ C - W) := by
    rw [hP]; unfold N1 S1 xq; rw [fa, fb, fc]; ring
  rw [e]; unfold L1
  linarith

/-- The size of the third neighbour's payoff at equal leaves and halves. -/
theorem Gf_size : ∃ r > 0, ∀ ε C : ℝ, 0 < ε → ε < r → 0 < C → C < r → 0 < Gf γ ε ε C 0 ∧ Gf γ ε ε C 0 < 1 := by
  obtain ⟨r5, hr5, H5⟩ := dust_small h0 h1 (d := 1 / 16) (by positivity)
  refine ⟨min r5 (1 / 8), by positivity, fun ε C a1 a2 a3 a4 => ?_⟩
  have m1 := min_le_left r5 (1 / 8); have m2 := min_le_right r5 (1 / 8)
  have e0 := rpow_pos_of_pos a1 γ
  have ed := (H5 ε a1 (by linarith)).1
  have em : EmV γ (1 / 2 - C / 2) (1 / 2 - C / 2) = ph γ C := by
    have e : (1 - C) / 2 = 1 / 2 - C / 2 := by ring
    unfold EmV; rw [← e, us_half h0 h1 (by linarith) (by linarith), (cut_half h0 h1 a3 (by linarith)).1, sub_sub_cancel]
  have pp : 0 < ph γ C := by unfold ph; exact mul_pos (rpow_pos_of_pos a3 γ) (Ph_pos h0 h1 ⟨a3.le, by linarith⟩)
  have p1 : ph γ C < 1 := by
    have c1 := rpow_pos_of_pos a3 γ; have c2 := rpow_pos_of_pos (by linarith : 0 < 1 - C) γ
    rw [← fC_self]; unfold fC; rw [div_lt_one (by positivity)]; linarith
  obtain ⟨u1, u2⟩ := us_mem h0 h1 (B := 1 / 2 - C / 2) (C := C) (by linarith) a3 (by linarith)
  have l1 : lo γ C (1 - us γ (1 / 2 - C / 2) C) ≤ ph γ C := lo_le h0 h1 a3 (by linarith) (by linarith)
  have l0 : 0 ≤ lo γ C (1 - us γ (1 / 2 - C / 2) C) := lo_nonneg h0 h1 a3 (by linarith) (by linarith)
  have hf : (1:ℝ) / 4 ≤ (1 / 2 - C / 2 - ε) ^ γ := by
    have a := rpow_le_rpow_of_exponent_ge (by linarith : 0 < 1 / 2 - C / 2 - ε) (by linarith) h1.le; rw [rpow_one] at a; linarith
  have x1 : xq γ (1 / 2 - C / 2) ε (ε ^ γ) ≤ 1 / 4 := by
    unfold xq pr; rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith
  have x0 : 0 < xq γ (1 / 2 - C / 2) ε (ε ^ γ) := by unfold xq pr; positivity
  unfold Gf iv; rw [add_zero, sub_zero, em]
  set x := xq γ (1 / 2 - C / 2) ε (ε ^ γ)
  set l := lo γ C (1 - us γ (1 / 2 - C / 2) C)
  set P := ph γ C
  have i1 : (l + P) / 2 ≤ P := by linarith
  have b1 : 0 ≤ (1 - x) * x := mul_nonneg (by linarith) x0.le
  have b2 := mul_le_mul_of_nonneg_left i1 b1
  have b3 : 0 ≤ (1 - x) * x * ((l + P) / 2) := mul_nonneg b1 (by linarith)
  have b4 : 0 < x * x * P := by positivity
  have b5 : 0 < (1 - x) * (1 - x) * P := by have : 0 < 1 - x := by linarith
                                            positivity
  constructor <;> linarith

theorem ends_ev {ε J e : ℝ} (e0 : 0 < ε) (e1 : ε < 1 / 4) (a : 0 < J) (b : J < 1 / 4) (he : 0 < e) : ∃ ξ > 0, ∀ ε1 ε2 : ℝ, |ε1 - ε| < ξ → |ε2 - ε| < ξ →
    |Af γ ε1 ε2 J 0 - L0 γ ε J| < e ∧ |Bf γ ε1 ε2 J 0 - L1 γ ε J| < e := by
  obtain ⟨A', B', -⟩ := ABG_sd h0 h1 e0 e1 a b
  obtain ⟨v1, v2⟩ := ABf_L h0 h1 e0 a b
  obtain ⟨d1, hd1, H1⟩ := Metric.continuousAt_iff.1 A'.cont e he
  obtain ⟨d2, hd2, H2⟩ := Metric.continuousAt_iff.1 B'.cont e he
  refine ⟨min d1 d2, by positivity, fun ε1 ε2 f1 f2 => ?_⟩
  have n : ∀ d, min d1 d2 ≤ d → 0 < d → dist ((ε1, ε2, J, 0) : P4) (ε, ε, J, 0) < d := fun d h h' => by
    rw [dist_eq_norm, Prod.mk_sub_mk, Prod.mk_sub_mk, Prod.mk_sub_mk, nE4, sub_self, sub_self, abs_zero]
    exact max_lt (by linarith) (max_lt (by linarith) (max_lt h' h'))
  have g1 := H1 (n d1 (min_le_left _ _) hd1); have g2 := H2 (n d2 (min_le_right _ _) hd2)
  rw [Real.dist_eq] at g1 g2
  dsimp only at g1 g2
  rw [v1] at g1; rw [v2] at g2
  exact ⟨g1, g2⟩

theorem rat_ev {ε r1 : ℝ} (e0 : 0 < ε) (hr1 : 0 < r1) : ∃ ξ > 0, ∀ ε1 ε2 : ℝ, |ε1 - ε| < ξ → |ε2 - ε| < ξ → |ε1 ^ γ / ε2 ^ γ - 1| < r1 := by
  have rat : ∀ᶠ p : ℝ × ℝ in 𝓝 (ε, ε), |p.1 ^ γ / p.2 ^ γ - 1| < r1 := by
    have c1 : ContinuousAt (fun p : ℝ × ℝ => p.1) (ε, ε) := continuousAt_fst
    have c2 : ContinuousAt (fun p : ℝ × ℝ => p.2) (ε, ε) := continuousAt_snd
    have eg := (rpow_pos_of_pos e0 γ).ne'
    exact (((c1.rpow_const (Or.inr h0.le)).div (c2.rpow_const (Or.inr h0.le)) eg).sub continuousAt_const).abs.eventually_lt continuousAt_const (by
      change |ε ^ γ / ε ^ γ - 1| < r1; rw [div_self eg, sub_self, abs_zero]; exact hr1)
  obtain ⟨ξ, hξ, EV⟩ := Metric.eventually_nhds_iff.1 rat
  exact ⟨ξ, hξ, fun ε1 ε2 f1 f2 => EV (y := (ε1, ε2)) (by rw [dist_eq_norm, Prod.mk_sub_mk, Prod.norm_def]; exact max_lt f1 f2)⟩

set_option maxHeartbeats 2000000 in
/-- **The local conditions near the tie.** -/
theorem loc_ex : ∃ r0 > 0, ∀ ε Js : ℝ, 0 < ε → ε < r0 → 0 < Js → Js < r0 → L0 γ ε Js = L1 γ ε Js → ∃ Λ g0 : ℝ, 0 < Λ ∧ 0 < g0 ∧ ∀ ρ > 0, ∃ J1 J2 r ω c : ℝ, Js - ρ < J1 ∧ J1 < Js ∧ Js < J2 ∧ J2 < Js + ρ ∧ r < ρ ∧ ∃ ξ > 0,
    ∀ ε1 ε2 : ℝ, |ε1 - ε| < ξ → |ε2 - ε| < ξ → (1 / 2 ≤ γ ∨ ε1 = ε2) → Loc γ (Af γ ε1 ε2) (Bf γ ε1 ε2) (Gf γ ε1 ε2) J1 J2 r c ω Λ g0 ∧
      (∀ y, Mn (Af γ ε1 ε2) r J1 y → Af γ ε1 ε2 J1 y < Bf γ ε1 ε2 J1 y) ∧ (∀ y, Mn (Af γ ε1 ε2) r J2 y → Bf γ ε1 ε2 J2 y < Af γ ε1 ε2 J2 y) := by
  have bp := b0_pos h0 h1
  obtain ⟨c0, hc0, L, hL, r1, hr1, CV⟩ := Nt_conv h0 h1
  obtain ⟨r2, hr2, BL⟩ := Bf_least h0 h1
  obtain ⟨M, hM, r3, hr3, r4, hr4, TI⟩ := tie h0 h1 (ρ := b0 γ / 4) (by positivity) (by linarith)
  obtain ⟨r5, hr5, GP⟩ := pow_gap h0 h1
  obtain ⟨r6, hr6, GS⟩ := Gf_size h0 h1
  set q := min (min (min r1 r2) (min r3 r4)) (min (min r5 r6) (1 / 8)) / 2 with hq
  have q0 : 0 < q := by positivity
  have n1 : 2 * q ≤ r1 := by have := (min_le_left (min (min r1 r2) (min r3 r4)) (min (min r5 r6) (1 / 8))).trans ((min_le_left _ _).trans (min_le_left _ _)); linarith
  have n2 : 2 * q ≤ r2 := by have := (min_le_left (min (min r1 r2) (min r3 r4)) (min (min r5 r6) (1 / 8))).trans ((min_le_left _ _).trans (min_le_right _ _)); linarith
  have n3 : 2 * q ≤ r3 := by have := (min_le_left (min (min r1 r2) (min r3 r4)) (min (min r5 r6) (1 / 8))).trans ((min_le_right _ _).trans (min_le_left _ _)); linarith
  have n4 : 2 * q ≤ r4 := by have := (min_le_left (min (min r1 r2) (min r3 r4)) (min (min r5 r6) (1 / 8))).trans ((min_le_right _ _).trans (min_le_right _ _)); linarith
  have n5 : 2 * q ≤ r5 := by have := (min_le_right (min (min r1 r2) (min r3 r4)) (min (min r5 r6) (1 / 8))).trans ((min_le_left _ _).trans (min_le_left _ _)); linarith
  have n6 : 2 * q ≤ r6 := by have := (min_le_right (min (min r1 r2) (min r3 r4)) (min (min r5 r6) (1 / 8))).trans ((min_le_left _ _).trans (min_le_right _ _)); linarith
  have n7 : 2 * q ≤ 1 / 8 := by have := (min_le_right (min (min r1 r2) (min r3 r4)) (min (min r5 r6) (1 / 8))).trans (min_le_right _ _); linarith
  clear_value q
  refine ⟨q, q0, fun ε Js e0 e1 j0 j1 je => ?_⟩
  obtain ⟨SA, SB, SG⟩ := ABG_sd h0 h1 e0 (by linarith) j0 (by linarith)
  obtain ⟨g1, g2⟩ := GS ε Js e0 (by linarith) j0 (by linarith)
  have sy : ∀ᶠ y : ℝ in 𝓝 0, |y| < 1 / 4 := by
    have : ContinuousAt (fun y : ℝ => |y|) 0 := continuous_abs.continuousAt
    exact this.eventually_lt continuousAt_const (by simp)
  have yA := sy.mono fun y hy => (ABG_symm h0 h1 (ε1 := ε) (ε2 := ε) j0 (by linarith) hy).1
  have yB := sy.mono fun y hy => (ABG_symm h0 h1 (ε1 := ε) (ε2 := ε) j0 (by linarith) hy).2.1
  -- the third neighbour's payoff
  have LG : LL (fun p : P4 => Gf γ p.1 p.2.1 p.2.2.1 p.2.2.2) (ε, ε, Js, 0) := by
    obtain ⟨m, hm⟩ := SG; obtain ⟨K, s, hs, H⟩ := hm.exists_lipschitzOnWith; exact ⟨K, s, hs, H⟩
  obtain ⟨LG, pLG, sG, psG, NG⟩ := LG.num
  set Λ := 2 * L + LG with hΛ
  have Λ0 : 0 < Λ := by positivity
  set G0 := Gf γ ε ε Js 0 with hG0
  set g0 := G0 / 2 with hg0
  have g00 : 0 < g0 := by positivity
  set c := c0 * (ε / 2) ^ γ with hc
  have ep := rpow_pos_of_pos (by linarith : 0 < ε / 2) γ
  have cp : 0 < c := by positivity
  refine ⟨Λ, g0, Λ0, g00, fun ρ hρ => ?_⟩
  set ω := min (min (1 / (64 * Λ)) (c * g0 / (2 * Λ))) (min 1 (c * Js / 32)) with hω
  have ω0 : 0 < ω := by positivity
  have w1 : ω * (64 * Λ) ≤ 1 := (le_div_iff₀ (by positivity)).1 ((min_le_left _ _).trans (min_le_left _ _))
  have w2 : ω * (2 * Λ) ≤ c * g0 := (le_div_iff₀ (by positivity)).1 ((min_le_left _ _).trans (min_le_right _ _))
  have w3 : ω ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have w4 : ω ≤ c * Js / 32 := (min_le_right _ _).trans (min_le_right _ _)
  have w5 : ω ^ 2 ≤ c * Js / 32 := by
    have : ω ^ 2 ≤ ω * 1 := by rw [pow_two]; exact mul_le_mul_of_nonneg_left w3 ω0.le
    linarith
  clear_value ω
  obtain ⟨ζ1, hζ1, FA⟩ := flat SA yA (ω := 1 / 32) (by norm_num)
  obtain ⟨ζ2, hζ2, FB⟩ := flat SB yB (ω := min ω (1 / 32)) (by positivity)
  obtain ⟨ζ3, hζ3, WS⟩ := dust_small h0 h1 (d := (Js / 2) ^ γ / 256) (by have := rpow_pos_of_pos (by linarith : 0 < Js / 2) γ; positivity)
  -- the interval
  set s := min (min (min ζ1 ζ2) (min sG (min g0 (1 - G0) / LG))) (min (min (ζ3 / 2) ρ) (min (Js / 2) (q / 2))) with hs
  have gg : 0 < min g0 (1 - G0) := lt_min g00 (by linarith)
  have s0 : 0 < s := by positivity
  have s1 : s ≤ ζ1 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have s2 : s ≤ ζ2 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have s3 : s ≤ sG := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have s4 : s ≤ min g0 (1 - G0) / LG := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have s5 : s ≤ ζ3 / 2 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have s6 : s ≤ ρ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have s7 : s ≤ Js / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have s8 : s ≤ q / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  clear_value s
  set η := s / 2 with hη
  have η0 : 0 < η := by positivity
  -- the gap at the two ends
  have L0p : ∀ C C' : ℝ, 0 < C → C ≤ C' → C' < 2 * q → C' - C ≤ C' ^ γ - C ^ γ := fun C C' a b c => GP C C' a b (by linarith)
  obtain ⟨T1, -⟩ := TI ε e0 (by linarith)
  have L1b : ∀ C C' : ℝ, 0 < C → C ≤ C' → C' < 2 * q → (C' ^ γ - C ^ γ) / 4 ≤ L0 γ ε C' - L0 γ ε C ∧ L0 γ ε C' - L0 γ ε C ≤ 5 * (C' ^ γ - C ^ γ) ∧ |L1 γ ε C' - L1 γ ε C| ≤ (C' ^ γ - C ^ γ) / 8 := by
    intro C C' a b c
    obtain ⟨t1, t2, t3, t4⟩ := T1 C C' a b (by linarith)
    have := mul_le_mul_of_nonneg_right t4 (by have := L0p C C' a b c; linarith : 0 ≤ C' ^ γ - C ^ γ)
    exact ⟨t1, t2, by linarith⟩
  -- strictness at the ends, in a box around `(ε, ε, J, 0)`
  have end1 : L0 γ ε (Js - η) + 1 / 8 * η ≤ L1 γ ε (Js - η) := by
    obtain ⟨t1, -, t3⟩ := L1b (Js - η) Js (by linarith) (by linarith) (by linarith)
    have := L0p (Js - η) Js (by linarith) (by linarith) (by linarith)
    have := (abs_le.1 t3).2; linarith
  have end2 : L1 γ ε (Js + η) + 1 / 8 * η ≤ L0 γ ε (Js + η) := by
    obtain ⟨t1, -, t3⟩ := L1b Js (Js + η) j0 (by linarith) (by linarith)
    have := L0p Js (Js + η) j0 (by linarith) (by linarith)
    have := (abs_le.1 t3).2; linarith
  obtain ⟨ξ1, hξ1, EV1⟩ := ends_ev h0 h1 e0 (by linarith) (by linarith : 0 < Js - η) (by linarith) (e := η / 64) (by positivity)
  obtain ⟨ξ2, hξ2, EV2⟩ := ends_ev h0 h1 e0 (by linarith) (by linarith : 0 < Js + η) (by linarith) (e := η / 64) (by positivity)
  obtain ⟨ξ3, hξ3, EV3⟩ := rat_ev h0 h1 e0 hr1
  set ξ := min ξ1 (min ξ2 ξ3) with hξd
  have hξ : 0 < ξ := by positivity
  have ξa : ξ ≤ ξ1 := min_le_left _ _
  have ξb : ξ ≤ ξ2 := (min_le_right _ _).trans (min_le_left _ _)
  have ξc : ξ ≤ ξ3 := (min_le_right _ _).trans (min_le_right _ _)
  clear_value ξ
  refine ⟨Js - η, Js + η, s / 4, ω, c, by linarith, by linarith, by linarith, by linarith, by linarith, min (min ξ (s / 2)) (min (ε / 2) (q / 2)), by positivity, fun ε1 ε2 f1 f2 hs' => ?_⟩
  have o1 := (min_le_left (min ξ (s / 2)) (min (ε / 2) (q / 2))).trans (min_le_left _ _); have o2 := (min_le_left (min ξ (s / 2)) (min (ε / 2) (q / 2))).trans (min_le_right _ _)
  have o3 := (min_le_right (min ξ (s / 2)) (min (ε / 2) (q / 2))).trans (min_le_left _ _); have o4 := (min_le_right (min ξ (s / 2)) (min (ε / 2) (q / 2))).trans (min_le_right _ _)
  obtain ⟨x1, x2⟩ := EV1 ε1 ε2 (by linarith) (by linarith)
  obtain ⟨x3, x4⟩ := EV2 ε1 ε2 (by linarith) (by linarith)
  have x5 := EV3 ε1 ε2 (by linarith) (by linarith)
  obtain ⟨f3, f4⟩ := abs_lt.1 f1; obtain ⟨f5, f6⟩ := abs_lt.1 f2
  have ab : ∀ {C : ℝ}, Js - η ≤ C → C ≤ Js + η → |C - Js| < s := fun {C} a b => by rw [abs_lt]; constructor <;> linarith
  have yy : ∀ {y : ℝ}, |y| ≤ s / 4 → |y| < s := fun {y} a => by linarith
  have A1 : ∀ C y y', Js - η ≤ C → C ≤ Js + η → |y| ≤ s / 4 → |y'| ≤ s / 4 → |Af γ ε1 ε2 C y - Af γ ε1 ε2 C y'| ≤ 1 / 32 * |y - y'| := fun C y y' a b a' b' =>
    (FA ε1 ε2 C C y y' (by linarith) (by linarith) ((ab a b).trans_le s1) ((ab a b).trans_le s1) ((yy a').trans_le s1) ((yy b').trans_le s1)).1
  have B1 : ∀ C y y', Js - η ≤ C → C ≤ Js + η → |y| ≤ s / 4 → |y'| ≤ s / 4 → |Bf γ ε1 ε2 C y - Bf γ ε1 ε2 C y'| ≤ min ω (1 / 32) * |y - y'| := fun C y y' a b a' b' =>
    (FB ε1 ε2 C C y y' (by linarith) (by linarith) ((ab a b).trans_le s2) ((ab a b).trans_le s2) ((yy a').trans_le s2) ((yy b').trans_le s2)).1
  have z0 : |(0:ℝ)| ≤ s / 4 := by rw [abs_zero]; positivity
  have e2p := rpow_le_rpow (by positivity) (by linarith : ε / 2 ≤ ε2) h0.le
  have con : ∀ C y y', Js - η ≤ C → C ≤ Js + η → |y| ≤ s / 4 → |y'| ≤ s / 4 → c * (y - y') ^ 2 ≤ Af γ ε1 ε2 C y + Af γ ε1 ε2 C y' - 2 * Af γ ε1 ε2 C ((y + y') / 2) := by
    intro C y y' a b a' b'
    have := (CV ε1 ε2 (by linarith) (by linarith) (by linarith) (by linarith) x5).1 C y y' (by linarith) (by linarith) (by linarith) (by linarith)
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2p hc0.le) (sq_nonneg (y - y'))
    unfold Af; rw [hc]; linarith
  have gn : ∀ C y : ℝ, Js - η ≤ C → C ≤ Js + η → |y| ≤ s / 4 → ‖((ε1, ε2, C, y) : P4) - (ε, ε, Js, 0)‖ < s := fun C y a b a' => by
    rw [Prod.mk_sub_mk, Prod.mk_sub_mk, Prod.mk_sub_mk, nE4, sub_zero]
    exact max_lt (by linarith) (max_lt (by linarith) (max_lt (ab a b) (yy a')))
  refine ⟨⟨by linarith, by linarith, by positivity, cp, ω0, Λ0, g00, ?_, ?_, ?_, con, ?_, ?_, ?_, ?_, ?_, by linarith, by linarith, ?_⟩, ?_, ?_⟩
  · intro C C' y a b d hy
    obtain ⟨t1, t2, t3⟩ := L1b C C' (by linarith) b (by linarith)
    have g := L0p C C' (by linarith) b (by linarith)
    have u1 := (FA ε1 ε2 C C' y y (by linarith) (by linarith) ((ab a (by linarith)).trans_le s1) ((ab (by linarith) d).trans_le s1) ((yy hy).trans_le s1) ((yy hy).trans_le s1)).2
    have u2 := (FB ε1 ε2 C C' y y (by linarith) (by linarith) ((ab a (by linarith)).trans_le s2) ((ab (by linarith) d).trans_le s2) ((yy hy).trans_le s2) ((yy hy).trans_le s2)).2
    obtain ⟨v1, v2⟩ := ABf_L h0 h1 e0 (by linarith : 0 < C) (by linarith); obtain ⟨v3, v4⟩ := ABf_L h0 h1 e0 (by linarith : 0 < C') (by linarith)
    simp only at u1 u2
    rw [v1, v3, abs_of_nonneg (by linarith : 0 ≤ C' - C)] at u1; rw [v2, v4, abs_of_nonneg (by linarith : 0 ≤ C' - C)] at u2
    have u3 : min ω (1 / 32) * (C' - C) ≤ 1 / 32 * (C' - C) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
    obtain ⟨p1, p2⟩ := abs_le.1 u1; obtain ⟨p3, p4⟩ := abs_le.1 u2; obtain ⟨p5, p6⟩ := abs_le.1 t3
    refine ⟨by linarith, by linarith, by rw [abs_le]; constructor <;> linarith⟩
  · intro C C' a b d; exact L0p C C' (by linarith) b (by linarith)
  · intro C y y' a b a' b'
    exact (B1 C y y' a b a' b').trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _))
  · intro C C' y y' a b d hy hy'
    have m : |(y + y') / 2| ≤ s / 4 := by
      obtain ⟨a1, a2⟩ := abs_le.1 hy.1; obtain ⟨a3, a4⟩ := abs_le.1 hy'.1
      rw [abs_le]; constructor <;> linarith
    have k1 := hy.2 _ m; have k2 := hy'.2 _ m
    unfold Af at k1 k2
    have := (CV ε1 ε2 (by linarith) (by linarith) (by linarith) (by linarith) x5).2 C C' y y' (by linarith) (by linarith) (by linarith) (by linarith) (by linarith [hy.1]) (by linarith [hy'.1]) (by linarith) (by linarith)
    refine this.trans ?_
    have g := L0p C C' (by linarith) b (by linarith)
    rw [abs_sub_comm C, abs_sub_comm (C ^ γ), abs_of_nonneg (by linarith : 0 ≤ C' - C), abs_of_nonneg (by linarith : 0 ≤ C' ^ γ - C ^ γ)]
    have a1 := mul_le_mul_of_nonneg_left g hL.le
    have a2 : 0 ≤ LG * (C' ^ γ - C ^ γ) := mul_nonneg pLG.le (by linarith)
    rw [hΛ]; linarith
  · intro C a b
    refine Metric.continuousOn_iff.2 fun y hy e he => ⟨e, he, fun y' hy' hd => ?_⟩
    rw [Real.dist_eq] at hd ⊢
    have := A1 C y' y a b (abs_le.2 hy') (abs_le.2 hy)
    have := abs_nonneg (y' - y); linarith
  · intro C C' y y' a b d hy hy'
    have := NG (ε1, ε2, C, y) (ε1, ε2, C', y') ((gn C y a (by linarith) hy).trans_le s3) ((gn C' y' (by linarith) d hy').trans_le s3)
    simp only at this
    rw [Prod.mk_sub_mk, Prod.mk_sub_mk, Prod.mk_sub_mk, nE4, sub_self, sub_self, abs_zero, abs_sub_comm C, abs_of_nonneg (by linarith : 0 ≤ C' - C)] at this
    refine this.trans ?_
    have g := L0p C C' (by linarith) b (by linarith)
    have := abs_nonneg (y - y')
    refine mul_le_mul (by linarith) ?_ (le_max_left _ _) Λ0.le
    exact max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (by linarith)))
  · intro C y a b hy
    have := NG (ε1, ε2, C, y) (ε, ε, Js, 0) ((gn C y a b hy).trans_le s3) (by rw [sub_self, norm_zero]; exact psG)
    have n := gn C y a b hy
    have k := mul_le_mul_of_nonneg_left (n.le.trans s4) pLG.le
    rw [mul_div_cancel₀ _ pLG.ne'] at k
    have k1 := min_le_left g0 (1 - G0); have k2 := min_le_right g0 (1 - G0)
    obtain ⟨p1, p2⟩ := abs_le.1 (this.trans k)
    simp only at p1 p2
    constructor <;> linarith
  · intro t J t0 a b
    have Jp : 0 < J := by linarith
    rcases t0.eq_or_lt with e | e
    · rw [← e, twin, zero_rpow h0.ne', zero_div]; norm_num
    · refine (win_up h0 h1 e Jp).trans ?_
      have k1 := (WS t e (by linarith)).1
      have k2 := rpow_le_rpow (by linarith) (by linarith : Js / 2 ≤ J) h0.le
      rw [div_le_iff₀ (rpow_pos_of_pos Jp γ)]; linarith
  · rcases hs' with hγ | rfl
    · refine Or.inl ⟨hγ, w5.trans ?_⟩
      have := mul_le_mul_of_nonneg_left (by linarith : Js / 2 ≤ Js - η) cp.le
      linarith
    · refine Or.inr fun C y t a b hy ht => ?_
      have y0 : y = 0 := by
        have e := (ABG_symm h0 h1 (ε1 := ε1) (ε2 := ε1) (C := C) (y := y) (by linarith) (by linarith) (by linarith [hy.1])).1
        have k := con C y (-y) a b hy.1 (by rw [abs_neg]; exact hy.1)
        rw [← e, add_neg_cancel, zero_div, sub_neg_eq_add] at k
        have := hy.2 0 z0
        have k2 : c * (y + y) ^ 2 ≤ 0 := by linarith
        have k3 : (y + y) ^ 2 ≤ 0 := by
          by_contra hn; push Not at hn; have := mul_pos cp hn; linarith
        have := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm k3 (sq_nonneg _)); linarith
      rw [y0]
      exact BL ε1 C t (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  · intro y hy
    have k1 := hy.2 0 z0
    have k2 := (abs_le.1 (B1 (Js - η) y 0 le_rfl (by linarith) hy.1 z0)).1
    rw [sub_zero] at k2
    have k3 : min ω (1 / 32) * |y| ≤ 1 / 32 * (s / 4) := mul_le_mul (min_le_right _ _) hy.1 (abs_nonneg _) (by norm_num)
    have k4 := (abs_lt.1 x1).2; have k5 := (abs_lt.1 x2).1
    linarith
  · intro y hy
    have k1 := (abs_le.1 (A1 (Js + η) y 0 (by linarith) le_rfl hy.1 z0)).1
    have k2 := (abs_le.1 (B1 (Js + η) y 0 (by linarith) le_rfl hy.1 z0)).2
    rw [sub_zero] at k1 k2
    have k3 : min ω (1 / 32) * |y| ≤ 1 / 32 * (s / 4) := mul_le_mul (min_le_right _ _) hy.1 (abs_nonneg _) (by norm_num)
    have k4 := (abs_lt.1 x3).1; have k5 := (abs_lt.1 x4).2
    have := hy.1
    linarith

end

end SR06
