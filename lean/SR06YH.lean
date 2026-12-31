/- SR06YH: **the jump of the third neighbour's payoff**, for the best plans of the middle ruler. -/
import SR06YF
import SR06YG

open Filter Topology

set_option linter.unusedSectionVars false

namespace SR06

open Real SR03 SR04 SR05
open SR01 hiding stk
open Set (Icc)
open Finset (insert_subset singleton_subset_iff mem_insert mem_singleton empty_subset)

variable {γ : ℝ}

section
variable (h0 : 0 < γ) (h1 : γ < 1)
include h0 h1

theorem ph_half {y : ℝ} (a : 0 ≤ y) (b : y ≤ 1 / 2) : ph γ y ≤ 1 / 2 := by
  have e : ph γ (1 / 2) = 1 / 2 := by unfold ph; have := kk_pos (γ := γ); rw [Ph_half, SR05.half_pow]; field_simp
  rw [← e]; exact ph_mono h0 h1 ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ (by linarith)

/-- Everything needed from the numbers near the tie. -/
theorem war_box {ε Js d η rS : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4) (hJ : 0 < Js) (hJ' : Js < 1 / 4) (hd : 0 < d) (hη : 0 < η) (hr : 0 < rS) (jb : |Js ^ γ / ε ^ γ - b0 γ| < rS)
    (hL : L0 γ ε Js < (2 * kk γ + d) * ε ^ γ) : ∃ s > 0, ∀ ε1 ε2 C y : ℝ, |ε1 - ε| < s → |ε2 - ε| < s → |C - Js| < s → |y| < s →
      Hf γ ε1 ε2 C y (1 / 2 - C / 2 + y) < Hf γ ε ε Js 0 (1 / 2 - Js / 2) + η ∧ Hf γ ε1 ε2 C y (1 / 2 - C / 2 - y) < Hf γ ε ε Js 0 (1 / 2 - Js / 2) + η ∧
      Gf γ ε1 ε2 C y < Gf γ ε ε Js 0 + η ∧ Af γ ε1 ε2 C y < (2 * kk γ + d) * ε1 ^ γ ∧ |C ^ γ / ε1 ^ γ - b0 γ| < rS ∧ |ε2 ^ γ - ε1 ^ γ| < rS * ε1 ^ γ ∧ (1 - d / 8) * Js ^ γ < C ^ γ := by
  obtain ⟨c1, c2⟩ := Hf_cont h0 h1 hε hε' hJ hJ'
  obtain ⟨SA, -, SG⟩ := ABG_sd h0 h1 hε hε' hJ hJ'
  have e0 := rpow_pos_of_pos hε γ
  have j0 := rpow_pos_of_pos hJ γ
  have p1 : ContinuousAt (fun p : P4 => p.1 ^ γ) (ε, ε, Js, 0) := (show ContinuousAt (fun p : P4 => p.1) _ by fun_prop).rpow_const (Or.inr h0.le)
  have p2 : ContinuousAt (fun p : P4 => p.2.1 ^ γ) (ε, ε, Js, 0) := (show ContinuousAt (fun p : P4 => p.2.1) _ by fun_prop).rpow_const (Or.inr h0.le)
  have p3 : ContinuousAt (fun p : P4 => p.2.2.1 ^ γ) (ε, ε, Js, 0) := (show ContinuousAt (fun p : P4 => p.2.2.1) _ by fun_prop).rpow_const (Or.inr h0.le)
  have k := fun a : ℝ => @continuousAt_const P4 ℝ _ _ (ε, ε, Js, 0) a
  have E1 := c1.eventually_lt (k (Hf γ ε ε Js 0 (1 / 2 - Js / 2) + η)) (by change Hf γ ε ε Js 0 (1 / 2 - Js / 2 + 0) < _; rw [add_zero]; linarith)
  have E2 := c2.eventually_lt (k (Hf γ ε ε Js 0 (1 / 2 - Js / 2) + η)) (by change Hf γ ε ε Js 0 (1 / 2 - Js / 2 - 0) < _; rw [sub_zero]; linarith)
  have E3 := SG.cont.eventually_lt (k (Gf γ ε ε Js 0 + η)) (by dsimp only; linarith)
  have E4 := SA.cont.eventually_lt ((k (2 * kk γ + d)).mul p1) (by dsimp only; rw [(ABf_L h0 h1 hε hJ hJ').1]; exact hL)
  have E5 := (((p3.div p1 e0.ne').sub (k (b0 γ))).abs).eventually_lt (k rS) jb
  have E6 := ((p2.sub p1).abs).eventually_lt ((k rS).mul p1) (by change |ε ^ γ - ε ^ γ| < rS * ε ^ γ; rw [sub_self, abs_zero]; positivity)
  have E7 := (k ((1 - d / 8) * Js ^ γ)).eventually_lt p3 (by have := mul_pos hd j0; linarith)
  obtain ⟨s, hs, EV⟩ := Metric.eventually_nhds_iff.1 (E1.and (E2.and (E3.and (E4.and (E5.and (E6.and E7))))))
  refine ⟨s, hs, fun ε1 ε2 C y f1 f2 f3 f4 => ?_⟩
  exact EV (y := (ε1, ε2, C, y)) (by
    rw [dist_eq_norm, Prod.mk_sub_mk, Prod.mk_sub_mk, Prod.mk_sub_mk, nE4, sub_zero]
    exact max_lt f1 (max_lt f2 (max_lt f3 f4)))

set_option maxHeartbeats 4000000 in
theorem war_sw {d : ℝ} (d0 : 0 < d) (hd : 40 * d ≤ 1 - kk γ) {rS : ℝ} (hrS : 0 < rS) : ∃ r0 > 0, ∀ ε Js : ℝ, 0 < ε → ε < r0 → 0 < Js → Js < r0 → |Js ^ γ / ε ^ γ - b0 γ| < r0 → L0 γ ε Js = L1 γ ε Js →
    ∃ Λ g0 : ℝ, 0 < Λ ∧ 0 < g0 ∧ ∀ η > 0, ∃ ζ > 0, ∃ J1 > 0, ∀ ρ > 0, ∃ ξ > 0, ∀ ε1 ε2 : ℝ, |ε1 - ε| < ξ → |ε2 - ε| < ξ → (1 / 2 ≤ γ ∨ ε1 = ε2) → ∃ J' y' : ℝ, |J' - Js| < ρ ∧ |y'| < ρ ∧
      ∀ J X : ℝ, |J - Js| < ζ → |J ^ γ / ε1 ^ γ - b0 γ| < rS ∧ |ε2 ^ γ - ε1 ^ γ| ≤ rS * ε1 ^ γ ∧
        ∀ {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c : Config V} {i j k m : V} {K : Config V → Finset V → Set (V → ℝ)},
          Sys M K → Full K → Nice M → M.f = tullock γ → Good c → total c = 1 → Fan M c j i k m X J ε1 ε2 →
          (∃ a l, ValidPlan M j c (a :: l) ∧ ∀ A ∈ Phi M (fun c' => K c' ∅) j (a :: l) c, 1 - A j ≤ (2 * kk γ + d) * ε1 ^ γ) ∧
          ∀ A, War M K c j A → (A k ≤ ((kk γ + 2) / 3 + d) * ε1 ^ γ ∧ A m ≤ ((kk γ + 2) / 3 + d) * ε2 ^ γ ∧ A i ≤ (1 + d) * J ^ γ) ∧
            |A j - (1 - Af γ ε1 ε2 J' y')| ≤ 6 * |J ^ γ - J' ^ γ| ∧ (J ≤ J' → A i ≤ Hf γ ε ε Js 0 (1 / 2 - Js / 2) + η) ∧
            (J' < J → (∀ a : Attack V, a.Valid M.G c j → a.targets = {i, k, m} → a.stake i < a.stake k → a.stake i < a.stake m → M.heir c j a = i) →
              A i ≤ Gf γ ε1 ε2 J' y' + 2 * Λ * (1 + Λ) * (J ^ γ - J' ^ γ) ∧
              Gf γ ε1 ε2 J' y' - (2 * Λ * (1 + Λ) * (J ^ γ - J' ^ γ) + (1 + g0) * ((J ^ γ - J' ^ γ) / J1) ^ γ) ≤ A i) := by
  have k0 := kk_pos (γ := γ); have k1 := kk_lt h1; have k2 := kk_half h0
  have d1 : d ≤ 1 / 16 := by linarith
  obtain ⟨r1, hr1, CL⟩ := centre_loc h0 h1
  obtain ⟨r2, hr2, LE⟩ := loc_ex h0 h1
  obtain ⟨r3, hr3, VA⟩ := val_all h0 h1
  obtain ⟨r4, hr4, MS⟩ := min_small h0 h1
  obtain ⟨r5, hr5, CI⟩ := centre_i3 h0 h1
  obtain ⟨r6, hr6, XU⟩ := xq_ub h0 h1 d0
  obtain ⟨r7, hr7, BN⟩ := base_nums h0 h1 (ρ := 1) one_pos
  obtain ⟨r8, hr8, DS⟩ := dust_small h0 h1 d0
  have bp := b0_pos h0 h1
  obtain ⟨M4, hM4, r9, hr9, r10, hr10, TI⟩ := tie h0 h1 (ρ := min (d / 8) (b0 γ / 4)) (by positivity) (by have := min_le_right (d / 8) (b0 γ / 4); linarith)
  have w1 := min_le_left (d / 8) (b0 γ / 4)
  set r0 := min (min (min r1 r2) (min r3 r4)) (min (min r5 r6) (min (min r7 r8) (min (min r9 r10) (min (min (d / 8) (b0 γ / 4)) (min rS (1 / 16)))))) with hr0
  have r00 : 0 < r0 := by positivity
  have n1 : r0 ≤ r1 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have n2 : r0 ≤ r2 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have n3 : r0 ≤ r3 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have n4 : r0 ≤ r4 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have n5 : r0 ≤ r5 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have n6 : r0 ≤ r6 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have nn : r0 ≤ min (min r7 r8) (min (min r9 r10) (min (min (d / 8) (b0 γ / 4)) (min rS (1 / 16)))) := (min_le_right _ _).trans (min_le_right _ _)
  have n7 : r0 ≤ r7 := nn.trans ((min_le_left _ _).trans (min_le_left _ _))
  have n8 : r0 ≤ r8 := nn.trans ((min_le_left _ _).trans (min_le_right _ _))
  have n9 : r0 ≤ r9 := nn.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have n10 : r0 ≤ r10 := nn.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have n11 : r0 ≤ min (d / 8) (b0 γ / 4) := nn.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have n12 : r0 ≤ rS := nn.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have n13 : r0 ≤ 1 / 16 := nn.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  clear_value r0
  refine ⟨r0 / 2, by positivity, fun ε Js e0 e1 j0 j1 jb je => ?_⟩
  have eg := rpow_pos_of_pos e0 γ
  have jg := rpow_pos_of_pos j0 γ
  obtain ⟨-, T2, -⟩ := TI ε e0 (by linarith)
  have LT := T2 Js j0 (by linarith) (by linarith)
  have LT' : L0 γ ε Js < (2 * kk γ + d) * ε ^ γ := by
    have := mul_le_mul_of_nonneg_right (by linarith : 2 * kk γ + 4 * min (d / 8) (b0 γ / 4) ≤ 2 * kk γ + d) eg.le
    linarith
  obtain ⟨b1, b2, b3, b4, b5⟩ := BN ε Js e0 (by linarith) j0 (by linarith) (by
    have := (DS ε e0 (by linarith)).1
    have := mul_le_mul_of_nonneg_right (by linarith : 2 * kk γ + d ≤ 3) eg.le
    linarith)
  obtain ⟨Λ, g0, Λ0, g00, LE⟩ := LE ε Js e0 (by linarith) j0 (by linarith) je
  obtain ⟨ξV, hξV, VA⟩ := VA ε Js e0 (by linarith) j0 (by linarith)
  have CL := CL ε Js e0 (by linarith) j0 (by linarith) (by linarith) je
  refine ⟨Λ, g0, Λ0, g00, fun η hη => ?_⟩
  obtain ⟨s, hs, BX⟩ := war_box h0 h1 (η := min η (d / 2 * Js ^ γ)) e0 (by linarith) j0 (by linarith) d0 (by positivity) hrS (by linarith) LT'
  set σ := min (min s ξV) (min (Js / 8) (r0 / 4)) with hσ
  have σ0 : 0 < σ := by positivity
  have s1 : σ ≤ s := (min_le_left _ _).trans (min_le_left _ _)
  have s2 : σ ≤ ξV := (min_le_left _ _).trans (min_le_right _ _)
  have s3 : σ ≤ Js / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have s4 : σ ≤ r0 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  clear_value σ
  obtain ⟨J1, J2, r, ω, c, a1, a2, a3, a4, a5, ξL, hξL, LC⟩ := LE σ σ0
  have rp : 0 < r := (LC ε ε (by simpa using hξL) (by simpa using hξL) (Or.inr rfl)).1.r0
  set r' := min r ((J2 - Js) / 2) with hr'
  have r'0 : 0 < r' := lt_min rp (by linarith)
  have q1 : r' ≤ r := min_le_left _ _
  have q2 : r' ≤ (J2 - Js) / 2 := min_le_right _ _
  clear_value r'
  obtain ⟨ξC, hξC, CL⟩ := CL r' r'0
  set ζ := min (min ξC (Js - J1)) ((J2 - Js) / 2) with hζ
  have ζ0 : 0 < ζ := lt_min (lt_min hξC (by linarith)) (by linarith)
  have z1 : ζ ≤ ξC := (min_le_left _ _).trans (min_le_left _ _)
  have z2 : ζ ≤ Js - J1 := (min_le_left _ _).trans (min_le_right _ _)
  have z3 : ζ ≤ (J2 - Js) / 2 := min_le_right _ _
  clear_value ζ
  refine ⟨ζ, ζ0, J1, by linarith, fun ρ hρ => ?_⟩
  set ρ' := min (min ρ r) (min (Js - J1) (J2 - Js)) with hρ'
  have ρ0 : 0 < ρ' := lt_min (lt_min hρ rp) (lt_min (by linarith) (by linarith))
  have o1 : ρ' ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
  have o2 : ρ' ≤ r := (min_le_left _ _).trans (min_le_right _ _)
  have o3 : ρ' ≤ Js - J1 := (min_le_right _ _).trans (min_le_left _ _)
  have o4 : ρ' ≤ J2 - Js := (min_le_right _ _).trans (min_le_right _ _)
  clear_value ρ'
  obtain ⟨J1', J2', rr, ω', c', a1', a2', a3', a4', a5', ξL', hξL', LC'⟩ := LE ρ' ρ0
  have rrp : 0 < rr := (LC' ε ε (by simpa using hξL') (by simpa using hξL') (Or.inr rfl)).1.r0
  obtain ⟨ξM, hξM, MS⟩ := MS ε e0 (by linarith) rr rrp
  set ξ := min (min (min ξL ξL') (min ξM ξC)) (min σ (ε / 2)) with hξ
  have ξ0 : 0 < ξ := by positivity
  have x1 : ξ ≤ ξL := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have x2 : ξ ≤ ξL' := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have x3 : ξ ≤ ξM := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have x4 : ξ ≤ ξC := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have x5 : ξ ≤ σ := (min_le_right _ _).trans (min_le_left _ _)
  have x6 : ξ ≤ ε / 2 := (min_le_right _ _).trans (min_le_right _ _)
  clear_value ξ
  refine ⟨ξ, ξ0, fun ε1 ε2 f1 f2 hs' => ?_⟩
  obtain ⟨LO, S1, S2⟩ := LC ε1 ε2 (f1.trans_le x1) (f2.trans_le x1) hs'
  obtain ⟨LO', S1', S2'⟩ := LC' ε1 ε2 (f1.trans_le x2) (f2.trans_le x2) hs'
  obtain ⟨J', y', t1, t2, t3, t4, SW⟩ := LO.switch h0 h1 S1 S2
  have z0 : |(0:ℝ)| ≤ r := by rw [abs_zero]; exact rp.le
  have ms : ∀ C y, J1 ≤ C → C ≤ J2 → Mn (Af γ ε1 ε2) r C y → |y| < rr := fun C y a b h =>
    MS ε1 ε2 C y (f1.trans_le x3) (f2.trans_le x3) (by linarith) (by linarith) (by have := h.1; linarith) (h.2 0 z0)
  have rest : ∀ C y, |y| < rr → Mn (Af γ ε1 ε2) r C y → Mn (Af γ ε1 ε2) rr C y := fun C y hy h => ⟨hy.le, fun s hs => h.2 s (by linarith)⟩
  have p1 : J1' < J' := by
    obtain ⟨y, hy⟩ := LO.ex h0 h1 (C := J1') (by linarith) (by linarith)
    exact (t4 J1' y (by linarith) (by linarith) hy).1 (S1' y (rest _ _ (ms _ _ (by linarith) (by linarith) hy) hy))
  have p2 : J' < J2' := by
    obtain ⟨y, hy⟩ := LO.ex h0 h1 (C := J2') (by linarith) (by linarith)
    exact (t4 J2' y (by linarith) (by linarith) hy).2 (S2' y (rest _ _ (ms _ _ (by linarith) (by linarith) hy) hy))
  have yr := ms J' y' t1.le t2.le t3
  refine ⟨J', y', by rw [abs_lt]; constructor <;> linarith, by linarith, fun J X hJ => ?_⟩
  obtain ⟨g1, g2⟩ := abs_lt.1 hJ; obtain ⟨g3, g4⟩ := abs_lt.1 f1; obtain ⟨g5, g6⟩ := abs_lt.1 f2
  have J0 : 0 < J := by linarith
  have e10 : 0 < ε1 := by linarith
  have e20 : 0 < ε2 := by linarith
  have e1g := rpow_pos_of_pos e10 γ; have e2g := rpow_pos_of_pos e20 γ
  have Bx := fun C y (hC : |C - Js| < σ) (hy : |y| < σ) => BX ε1 ε2 C y (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨-, -, -, m4, m5, m6, m7⟩ := Bx J 0 (by linarith) (by rw [abs_zero]; exact σ0)
  refine ⟨m5, m6.le, fun {V} _ _ {M c i j k m K} H F hM hf hc hT hF => ?_⟩
  have tot : X + J + ε1 + ε2 = 1 := by rw [← hT]; exact (hF.sumR hc).symm
  -- plans near two halves
  have plan : ∀ t y, 0 ≤ t → J + t ≤ J2 → |y| ≤ r → ∃ a : Attack V, ValidPlan M j c [a] ∧ ∀ B ∈ Phi M (fun c' => K c' ∅) j [a] c, B j = 1 - Fl γ (Af γ ε1 ε2) (Bf γ ε1 ε2) J t y := by
    intro t y t0 tJ hy
    obtain ⟨y1, y2⟩ := abs_le.1 hy
    obtain ⟨a, ha, e1, e2, e3, -⟩ := hF.plan hM (zi := t) (zk := 1 / 2 - (J + t) / 2 + y - ε1) (zm := 1 / 2 - (J + t) / 2 - y - ε2) t0 (by linarith) (by linarith) (by linarith) (by linarith)
    refine ⟨a, ha, fun B hB => ?_⟩
    have := (VA ε1 ε2 J X y (by linarith) (by linarith) J0 H hM hf hc hT hF ha hB (by rw [e1, abs_lt]; constructor <;> linarith) (by linarith) (by rw [e1, e2]; ring) (by rw [e1, e3]; ring)).1
    rwa [e1] at this
  constructor
  · obtain ⟨a, ha, hB⟩ := plan 0 0 le_rfl (by linarith) z0
    refine ⟨a, [], ha, fun A hA => ?_⟩
    rw [hB A hA]
    unfold Fl
    rw [win_zero_left h0, sub_zero, one_mul, zero_mul, add_zero, add_zero]
    linarith
  intro A hA
  obtain ⟨a, l, y, W, hl, hA', hk, hm, u1, u2, u3, u4, -, -⟩ := CL ε1 ε2 J X (f1.trans_le x4) (f2.trans_le x4) (hJ.trans_le z1) H F hM hf hc hT hF hA
  have hv := hl.1
  have ti := stk_nonneg hv i
  have Cn : |J + stk a i - Js| < σ := by rw [abs_lt]; constructor <;> linarith
  have yn : |y| < σ := by linarith
  obtain ⟨y1, y2⟩ := abs_lt.1 yn
  obtain ⟨v1, -, -, R⟩ := VA ε1 ε2 J X y (by linarith) (by linarith) J0 H hM hf hc hT hF hl hA' (by linarith) (by linarith) u3 u4
  have opt : ∀ t' y', 0 ≤ t' → J + t' ≤ J2 → |y'| ≤ r → Fl γ (Af γ ε1 ε2) (Bf γ ε1 ε2) J (stk a i) y ≤ Fl γ (Af γ ε1 ε2) (Bf γ ε1 ε2) J t' y' := by
    intro t' y' a b c
    obtain ⟨a', ha, hB⟩ := plan t' y' a b c
    have := hA.ge ha (T := 1 - Fl γ (Af γ ε1 ε2) (Bf γ ε1 ε2) J t' y') fun B hB' => (hB B hB').ge
    linarith
  obtain ⟨w1, w2, w3⟩ := SW J (stk a i) y (by linarith) (by linarith) ti (by linarith) (by linarith) opt
  obtain ⟨c1, c2⟩ := CI ε1 ε2 J X e10 (by linarith) e20 (by linarith) J0 H hM hf hc hT hF hl hA' (J + stk a i) y rfl u3 u4 (by linarith) (by linarith) R
  obtain ⟨h₁, h₂, h₃, -, -, -, -⟩ := Bx (J + stk a i) y Cn yn
  have mη := min_le_left η (d / 2 * Js ^ γ); have mη' := min_le_right η (d / 2 * Js ^ γ)
  have Jd : (1 + d / 2) * Js ^ γ ≤ (1 + d) * J ^ γ := by
    have a := mul_le_mul_of_nonneg_left m7.le (by linarith : 0 ≤ 1 + d)
    have b : (1 + d / 2) * Js ^ γ ≤ (1 + d) * ((1 - d / 8) * Js ^ γ) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by nlinarith) jg.le
    linarith
  have T0 : 0 ≤ win (tullock γ) (stk a i) J := win_nonneg ti J0.le
  have T1 : win (tullock γ) (stk a i) J ≤ 1 := win_le_one ti J0
  have top : 0 ≤ (1 + d) * J ^ γ := by have := rpow_pos_of_pos J0 γ; positivity
  have fin : ∀ {x}, x < (1 + d / 2) * Js ^ γ → (1 - win (tullock γ) (stk a i) J) * x ≤ (1 + d) * J ^ γ := fun {x} hx => by
    rcases le_total 0 x with h | h
    · have := mul_le_of_le_one_left h (by linarith : 1 - win (tullock γ) (stk a i) J ≤ 1); linarith
    · have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1 - win (tullock γ) (stk a i) J) h; linarith
  refine ⟨⟨?_, ?_, ?_⟩, ?_, fun hJ' => ?_, fun hJ' hR => ?_⟩
  · -- the first leaf
    have g := centre_k2 h0 h1 e10 e20 J0 H hM hf hc hT hF hl hA' hk hm (by linarith)
    have dB : |1 / 2 - (J + stk a i) / 2 + y - 1 / 2| < r6 := by rw [abs_lt]; constructor <;> linarith
    have dB' : |1 / 2 - (J + stk a i) / 2 - y - 1 / 2| < r6 := by rw [abs_lt]; constructor <;> linarith
    obtain ⟨u1', u2'⟩ := XU _ ε1 dB e10 (by linarith)
    obtain ⟨u3', u4'⟩ := XU _ ε2 dB' e20 (by linarith)
    have l1 := lose_xq h0 h1 e10 (by linarith : ε1 ≤ 1 / 2 - (J + stk a i) / 2 + y)
    have l2 := lose_xq h0 h1 e20 (by linarith : ε2 ≤ 1 / 2 - (J + stk a i) / 2 - y)
    rw [← u3, add_sub_cancel_left, u3] at l1; rw [← u4, add_sub_cancel_left, u4] at l2
    rw [l1, l2] at g
    have ph1 := (ph_mem h0 h1 (y := ε1 + stk a k) ⟨by linarith, by linarith⟩)
    have dS := (DS ε2 e20 (by linarith)).1
    have hp : ph γ (ε1 + stk a k) ≤ 1 / 2 := ph_half h0 h1 (by linarith) (by linarith)
    refine g.trans ?_
    have a0 : xq γ (1 / 2 - (J + stk a i) / 2 - y) ε2 (ε2 ^ γ) ≤ 3 * d := u4'.trans (mul_le_mul (by linarith) dS.le e2g.le (by norm_num))
    have a1 := mul_le_mul u2' (by linarith : ph γ (ε1 + stk a k) + xq γ (1 / 2 - (J + stk a i) / 2 - y) ε2 (ε2 ^ γ) ≤ 1 / 2 + 3 * d) (by linarith [ph1.1]) (by positivity)
    have a2 : (2 * kk γ + d) * (1 / 2 + 3 * d) ≤ (kk γ + 2) / 3 + d := by nlinarith
    have := mul_le_mul_of_nonneg_right a2 e1g.le
    linarith
  · have g := centre_k2 h0 h1 e20 e10 J0 H hM hf hc hT hF.swap' hl hA' hm hk (by linarith)
    have dB : |1 / 2 - (J + stk a i) / 2 + y - 1 / 2| < r6 := by rw [abs_lt]; constructor <;> linarith
    have dB' : |1 / 2 - (J + stk a i) / 2 - y - 1 / 2| < r6 := by rw [abs_lt]; constructor <;> linarith
    obtain ⟨u1', u2'⟩ := XU _ ε1 dB e10 (by linarith)
    obtain ⟨u3', u4'⟩ := XU _ ε2 dB' e20 (by linarith)
    have l1 := lose_xq h0 h1 e10 (by linarith : ε1 ≤ 1 / 2 - (J + stk a i) / 2 + y)
    have l2 := lose_xq h0 h1 e20 (by linarith : ε2 ≤ 1 / 2 - (J + stk a i) / 2 - y)
    rw [← u3, add_sub_cancel_left, u3] at l1; rw [← u4, add_sub_cancel_left, u4] at l2
    rw [l1, l2] at g
    have ph1 := (ph_mem h0 h1 (y := ε2 + stk a m) ⟨by linarith, by linarith⟩)
    have dS := (DS ε1 e10 (by linarith)).1
    have hp : ph γ (ε2 + stk a m) ≤ 1 / 2 := ph_half h0 h1 (by linarith) (by linarith)
    refine g.trans ?_
    have a0 : xq γ (1 / 2 - (J + stk a i) / 2 + y) ε1 (ε1 ^ γ) ≤ 3 * d := u2'.trans (mul_le_mul (by linarith) dS.le e1g.le (by norm_num))
    have a1 := mul_le_mul u4' (by linarith : ph γ (ε2 + stk a m) + xq γ (1 / 2 - (J + stk a i) / 2 + y) ε1 (ε1 ^ γ) ≤ 1 / 2 + 3 * d) (by linarith [ph1.1]) (by positivity)
    have a2 : (2 * kk γ + d) * (1 / 2 + 3 * d) ≤ (kk γ + 2) / 3 + d := by nlinarith
    have := mul_le_mul_of_nonneg_right a2 e2g.le
    linarith
  · by_cases hi : i ∈ a.targets
    · obtain ⟨-, B, hB, e⟩ := c2 hi
      rw [e]
      rcases hB with rfl | rfl | rfl
      · rw [sub_self, mul_zero, sub_zero]; exact fin (by linarith)
      · exact fin (x := Hf γ ε1 ε2 (J + stk a i) y (1 / 2 - (J + stk a i) / 2 + y)) (by linarith)
      · exact fin (x := Hf γ ε1 ε2 (J + stk a i) y (1 / 2 - (J + stk a i) / 2 - y)) (by linarith)
    · rcases c1 hi with e | e <;> rw [e] <;> linarith
  · rw [v1, show 1 - Fl γ (Af γ ε1 ε2) (Bf γ ε1 ε2) J (stk a i) y - (1 - Af γ ε1 ε2 J' y') = -(Fl γ (Af γ ε1 ε2) (Bf γ ε1 ε2) J (stk a i) y - Af γ ε1 ε2 J' y') by ring, abs_neg]
    exact w1
  · have t0 := w2 hJ'
    have hi : i ∉ a.targets := fun hi => by
      have := hv.pos i hi
      rw [stk, ite_eq_left hi] at t0; linarith
    rcases c1 hi with e | e <;> rw [e] <;> linarith
  · obtain ⟨t0, w4, w5⟩ := w3 hJ'
    have hi : i ∈ a.targets := by
      by_contra hn; rw [stk, ite_eq_right hn] at t0; exact lt_irrefl _ t0
    have ht : a.targets = {i, k, m} := subset_antisymm (hF.targets hv) (insert_subset hi (insert_subset hk (singleton_subset_iff.2 hm)))
    have ei : a.stake i = stk a i := by rw [stk, ite_eq_left hi]
    have ek : a.stake k = stk a k := by rw [stk, ite_eq_left hk]
    have em : a.stake m = stk a m := by rw [stk, ite_eq_left hm]
    rw [(c2 hi).1 (hR a hv ht (by rw [ei, ek]; linarith) (by rw [ei, em]; linarith))]
    exact ⟨w4, w5⟩

end

end SR06
