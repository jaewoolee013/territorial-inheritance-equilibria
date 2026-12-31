/- SR06YG: the third neighbour's payoff near the tie: continuity, numbers, and small deviations from equal halves. -/
import SR06YE
import SR06YD
import SR06S

open Filter Topology

set_option linter.unusedSectionVars false

namespace SR06

open Real SR03 SR04 SR05
open SR01 hiding stk
open Set (Icc)

variable {γ : ℝ}

/-- What the third neighbour gets when he or one of the leaves is asked first. -/
noncomputable def Oi (γ J a b : ℝ) : ℝ := own γ J a b + oth γ a J b + oth γ b J a

section
variable (h0 : 0 < γ) (h1 : γ < 1)
include h0 h1

theorem Oi_LL : ∃ r > 0, ∀ ε J : ℝ, 0 < ε → ε < r → 0 < J → J < r → |J ^ γ / ε ^ γ - b0 γ| < r → LL (fun p : P4 => Oi γ p.2.2.1 p.1 p.2.1) (ε, ε, J, 0) := by
  have bp := b0_pos h0 h1
  obtain ⟨r2, hr2, H2⟩ := LL.us_dust h0 h1 (E := P4) (b := 1) (by norm_num)
  obtain ⟨r3, hr3, H3⟩ := LL.us_dust h0 h1 (E := P4) bp
  refine ⟨min (min r2 r3) (1 / 16), by positivity, fun ε J hε hεr hJ hJr hb => ?_⟩
  have m1 := (min_le_left (min r2 r3) (1 / 16)).trans (min_le_left _ _); have m2 := (min_le_left (min r2 r3) (1 / 16)).trans (min_le_right _ _)
  have m3 := min_le_right (min r2 r3) (1 / 16)
  set p : P4 := (ε, ε, J, 0) with hp
  have cQ : LL (fun p : P4 => p.1) p := LL.of_cd (by fun_prop)
  have cS : LL (fun p : P4 => p.2.1) p := LL.of_cd (by fun_prop)
  have cJ : LL (fun p : P4 => p.2.2.1) p := LL.of_cd (by fun_prop)
  have e0 := rpow_pos_of_pos hε γ
  have uQS := H2 cQ cS hε (by simp only [hp]; linarith) hε (by simp only [hp]; linarith) (by simp only [hp]; rw [div_self e0.ne', sub_self, abs_zero]; exact hr2)
  have uJS := H3 cJ cS hJ (by simp only [hp]; linarith) hε (by simp only [hp]; linarith) (by simp only [hp]; linarith)
  have uJQ := H3 cJ cQ hJ (by simp only [hp]; linarith) hε (by simp only [hp]; linarith) (by simp only [hp]; linarith)
  have g1 := LL.group h0 h1 cJ cQ cS hJ hε hε (by simp only [hp]; linarith) uQS
  have g2 := LL.group h0 h1 cQ cJ cS hε hJ hε (by simp only [hp]; linarith) uJS
  have g4 := LL.group h0 h1 cS cJ cQ hε hJ hε (by simp only [hp]; linarith) uJQ
  exact (g1.1.add g2.2.2).add g4.2.2

theorem Hf_cont {ε C : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4) (hC : 0 < C) (hC' : C < 1 / 4) :
    ContinuousAt (fun p : P4 => Hf γ p.1 p.2.1 p.2.2.1 p.2.2.2 (1 / 2 - p.2.2.1 / 2 + p.2.2.2)) (ε, ε, C, 0) ∧
    ContinuousAt (fun p : P4 => Hf γ p.1 p.2.1 p.2.2.1 p.2.2.2 (1 / 2 - p.2.2.1 / 2 - p.2.2.2)) (ε, ε, C, 0) := by
  have c1 : SD (fun p : P4 => p.1) (ε, ε, C, 0) := .of_cd (by fun_prop)
  have c2 : SD (fun p : P4 => p.2.1) (ε, ε, C, 0) := .of_cd (by fun_prop)
  have cC : SD (fun p : P4 => p.2.2.1) (ε, ε, C, 0) := .of_cd (by fun_prop)
  have cA : SD (fun p : P4 => 1 / 2 - p.2.2.1 / 2 + p.2.2.2) (ε, ε, C, 0) := .of_cd (by fun_prop)
  have cB : SD (fun p : P4 => 1 / 2 - p.2.2.1 / 2 - p.2.2.2) (ε, ε, C, 0) := .of_cd (by fun_prop)
  obtain ⟨-, -, G⟩ := ABG_sd h0 h1 hε hε' hC hC'
  have x1 := SD.xq h0 h1 cA c1 hε (by simp only; linarith)
  have x2 := SD.xq h0 h1 cB c2 hε (by simp only; linarith)
  have em := SD.EmV h0 h1 cA cB (by simp only; linarith) (by simp only; linarith) (by simp only; linarith)
  have i1 := SD.iv h0 h1 cA cC (by simp only; linarith) hC (by simp only; linarith)
  have i2 := SD.iv h0 h1 cB cC (by simp only; linarith) hC (by simp only; linarith)
  exact ⟨(G.sub ((x1.mul x2).mul (em.sub i1))).cont, (G.sub ((x1.mul x2).mul (em.sub i2))).cont⟩

theorem GH_psi {ε C : ℝ} (hC : 0 < C) (hC' : C < 1 / 4) : Gf γ ε ε C 0 = psi1 γ ε C ∧ Hf γ ε ε C 0 (1 / 2 - C / 2) = psi0 γ ε C := by
  have e : (1 - C) / 2 = 1 / 2 - C / 2 := by ring
  have em : EmV γ (1 / 2 - C / 2) (1 / 2 - C / 2) = ph γ C := by
    unfold EmV; rw [← e, us_half h0 h1 (by linarith) (by linarith), (cut_half h0 h1 hC (by linarith)).1, sub_sub_cancel]
  have x : xq γ (1 / 2 - C / 2) ε (ε ^ γ) = SR05.qq γ ε C := by unfold xq SR05.qq; rw [e]
  have i : iv γ (1 / 2 - C / 2) C = vd γ C := by unfold iv vd; rw [e]
  constructor
  · unfold Gf psi1; rw [add_zero, sub_zero, em, x, i]; ring
  · unfold Hf Gf psi0; rw [add_zero, sub_zero, em, x, i]; ring

/-- The numbers at the tie. -/
theorem base_nums {ρ : ℝ} (hρ : 0 < ρ) : ∃ r > 0, ∀ ε J : ℝ, 0 < ε → ε < r → 0 < J → J < r → L0 γ ε J ≤ ρ →
    0 ≤ Hf γ ε ε J 0 (1 / 2 - J / 2) ∧ Hf γ ε ε J 0 (1 / 2 - J / 2) < Gf γ ε ε J 0 ∧ Gf γ ε ε J 0 ≤ J ^ γ ∧ 4 / 5 * J ^ γ ≤ Oi γ J ε ε ∧ 4 - 2 * ρ ≤ WM γ (ε, ε, J, 0) := by
  obtain ⟨r1, hr1, P⟩ := psi_lp h0 h1
  obtain ⟨r2, hr2, S⟩ := g_size h0 h1 (d := 1 / 16) (by norm_num) le_rfl
  obtain ⟨r3, hr3, N⟩ := star_nums h0 h1 hρ
  refine ⟨min (min r1 r2) (min r3 (1 / 8)), by positivity, fun ε J e0 e1 j0 j1 hL => ?_⟩
  have m1 := (min_le_left (min r1 r2) (min r3 (1 / 8))).trans (min_le_left _ _); have m2 := (min_le_left (min r1 r2) (min r3 (1 / 8))).trans (min_le_right _ _)
  have m3 := (min_le_right (min r1 r2) (min r3 (1 / 8))).trans (min_le_left _ _); have m4 := (min_le_right (min r1 r2) (min r3 (1 / 8))).trans (min_le_right _ _)
  obtain ⟨-, -, p1, -, -, p2⟩ := P ε J e0 (by linarith) j0 (by linarith)
  obtain ⟨g1, g2⟩ := GH_psi h0 h1 (ε := ε) j0 (by linarith)
  obtain ⟨-, -, -, n⟩ := N ε J e0 (by linarith) j0 (by linarith) hL
  have o := (S ε J e0 (by linarith) j0 (by linarith)).1
  have psi0n : 0 ≤ psi0 γ ε J := by
    obtain ⟨-, q2, q3⟩ := qq_lp h0 h1 (Cs := J) e0 j0 (by linarith)
    obtain ⟨u1, u2⟩ := us_mem h0 h1 (B := (1 - J) / 2) (C := J) (by linarith) j0 (by linarith)
    have l0 : 0 ≤ SR05.lo γ J (1 - us γ ((1 - J) / 2) J) := by
      have m1 := Ph_pos h0 h1 (u := J / (1 - us γ ((1 - J) / 2) J)) ⟨div_nonneg j0.le (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
      have m2 := Ph_pos h0 h1 (u := 1 - us γ ((1 - J) / 2) J) ⟨by linarith, by linarith⟩
      unfold SR05.lo; positivity
    have l1 := (ph_mem h0 h1 (y := J) ⟨j0.le, by linarith⟩).1
    have : 0 ≤ vd γ J := by unfold vd; linarith
    have : 0 ≤ 1 - SR05.qq γ ε J := by linarith
    unfold psi0; positivity
  have eO : Oi γ J ε ε = gi γ ε J := by
    unfold Oi gi own oth wI vK Eme Ev Lw
    rw [show 1 - ε - J - ε = 1 - J - ε - ε by ring]; unfold wK; ring
  rw [g1, g2, eO]
  exact ⟨psi0n, p1, p2, by linarith, n⟩

/-- Best divisions are nearly equal when the leaves are. -/
theorem min_small : ∃ r0 > 0, ∀ ε : ℝ, 0 < ε → ε < r0 → ∀ η > 0, ∃ ξ > 0, ∀ ε1 ε2 C y : ℝ, |ε1 - ε| < ξ → |ε2 - ε| < ξ → 0 < C → C < r0 → |y| < r0 →
    Af γ ε1 ε2 C y ≤ Af γ ε1 ε2 C 0 → |y| < η := by
  obtain ⟨C0, hC0, r2, hr2, -, M2⟩ := Nt_move h0 h1
  obtain ⟨cv, hcv, Lv, hLv, r5, hr5, CV⟩ := Nt_conv h0 h1
  refine ⟨min r2 r5 / 2, by positivity, fun ε hε hεr η hη => ?_⟩
  have m1 := min_le_left r2 r5; have m2 := min_le_right r2 r5
  have e0 := rpow_pos_of_pos hε γ
  set D := (ε / 2) ^ (γ - 1) with hD
  have D0 : 0 < D := rpow_pos_of_pos (by linarith) _
  set ξ := min (min (ε / 2) (min r2 r5 / 4)) (cv * ε ^ γ * η ^ 2 / 2 / (C0 * (2 * (1 + D)))) with hξ
  have x0 : 0 < ξ := by positivity
  have k1 : ξ ≤ ε / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have k2 : ξ ≤ min r2 r5 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have k3 : ξ * (C0 * (2 * (1 + D))) ≤ cv * ε ^ γ * η ^ 2 / 2 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  clear_value ξ
  refine ⟨ξ, x0, fun ε1 ε2 C y f1 f2 c0 c1 hy hm => ?_⟩
  obtain ⟨a1, a2⟩ := abs_lt.1 f1; obtain ⟨a3, a4⟩ := abs_lt.1 f2
  have r0 : 0 < min r2 r5 := by positivity
  have gap : |ε1 - ε| + |ε1 ^ γ - ε ^ γ| + |ε2 - ε| + |ε2 ^ γ - ε ^ γ| ≤ ξ * (2 * (1 + D)) := by
    have g1 := pow_close h0 h1 hε (a := ε1) (b := ε) (by linarith) (by linarith)
    have g2 := pow_close h0 h1 hε (a := ε2) (b := ε) (by linarith) (by linarith)
    have g3 := mul_le_mul_of_nonneg_left f1.le D0.le
    have g4 := mul_le_mul_of_nonneg_left f2.le D0.le
    linarith
  have move : ∀ y : ℝ, |y| < r2 → |Nt γ ε1 ε2 C y - Nt γ ε ε C y| ≤ C0 * (ξ * (2 * (1 + D))) := fun y hy =>
    (M2 ε1 ε2 ε ε C y (by linarith) (by linarith) (by linarith) (by linarith) hε (by linarith) hε (by linarith) c0 (by linarith) hy).trans (mul_le_mul_of_nonneg_left gap hC0.le)
  have b1 := (abs_le.1 (move y (by linarith))).1
  have b2 := (abs_le.1 (move 0 (by rw [abs_zero]; exact hr2))).2
  have rr : |ε ^ γ / ε ^ γ - 1| < r5 := by rw [div_self e0.ne', sub_self, abs_zero]; exact hr5
  have b3 := (CV ε ε hε (by linarith) hε (by linarith) rr).1 C y (-y) c0 (by linarith) (by linarith) (by rw [abs_neg]; linarith)
  have b4 : Nt γ ε ε C (-y) = Nt γ ε ε C y := by rw [Nt_symm, neg_neg]
  rw [b4, add_neg_cancel, zero_div, sub_neg_eq_add] at b3
  unfold Af at hm
  have b5 : cv * ε ^ γ * (y + y) ^ 2 = 4 * (cv * ε ^ γ * y ^ 2) := by ring
  have cp : 0 < cv * ε ^ γ := by positivity
  have b6 : 0 < cv * ε ^ γ * η ^ 2 := by positivity
  have b7 : cv * ε ^ γ * y ^ 2 < cv * ε ^ γ * η ^ 2 := by linarith
  exact abs_lt_of_sq_lt_sq (lt_of_mul_lt_mul_left b7 cp.le) hη.le

set_option maxHeartbeats 1000000 in
/-- The middle ruler's payoff for every plan near the tie. -/
theorem val_all : ∃ r0 > 0, ∀ ε Js : ℝ, 0 < ε → ε < r0 → 0 < Js → Js < r0 → ∃ ξ > 0, ∀ ε1 ε2 J X y : ℝ, |ε1 - ε| < ξ → |ε2 - ε| < ξ → 0 < J →
    ∀ {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c : Config V} {i j k m : V} {K : Config V → Finset V → Set (V → ℝ)} {a : Attack V} {l : List (Attack V)} {A : V → ℝ},
    Sys M K → Nice M → M.f = tullock γ → Good c → total c = 1 → Fan M c j i k m X J ε1 ε2 → ValidPlan M j c (a :: l) → A ∈ Phi M (fun c' => K c' ∅) j (a :: l) c →
    |J + stk a i - Js| < ξ → |y| < ξ → ε1 + stk a k = 1 / 2 - (J + stk a i) / 2 + y → ε2 + stk a m = 1 / 2 - (J + stk a i) / 2 - y →
      A j = 1 - Fl γ (Af γ ε1 ε2) (Bf γ ε1 ε2) J (stk a i) y ∧ k ∈ a.targets ∧ m ∈ a.targets ∧
      Cl (tullock γ) (J + stk a i) (1 / 2 - (J + stk a i) / 2 + y) (1 / 2 - (J + stk a i) / 2 - y) (EmV γ (1 / 2 - (J + stk a i) / 2 + y) (1 / 2 - (J + stk a i) / 2 - y))
        (lo γ (1 / 2 - (J + stk a i) / 2 + y) (us γ (1 / 2 - (J + stk a i) / 2 + y) (1 / 2 - (J + stk a i) / 2 - y)))
        (lo γ (1 / 2 - (J + stk a i) / 2 - y) (1 - us γ (1 / 2 - (J + stk a i) / 2 + y) (1 / 2 - (J + stk a i) / 2 - y))) := by
  obtain ⟨r1, hr1, H1⟩ := centre_val2 h0 h1
  obtain ⟨r2, hr2, H2⟩ := mid_near h0 h1
  refine ⟨min (min r1 r2) (1 / 8) / 4, by positivity, fun ε Js e0 e1 j0 j1 => ?_⟩
  have m1 := (min_le_left (min r1 r2) (1 / 8)).trans (min_le_left _ _); have m2 := (min_le_left (min r1 r2) (1 / 8)).trans (min_le_right _ _); have m3 := min_le_right (min r1 r2) (1 / 8)
  have mp : 0 < min (min r1 r2) (1 / 8) := by positivity
  obtain ⟨ζ, hζ, H2⟩ := H2 Js j0 (by linarith)
  set ξ := min (min ζ (ε / 2)) (min (min r1 r2) (1 / 8) / 4) with hξ
  have x0 : 0 < ξ := by positivity
  have k1 : ξ ≤ ζ := (min_le_left _ _).trans (min_le_left _ _)
  have k2 : ξ ≤ ε / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have k3 : ξ ≤ min (min r1 r2) (1 / 8) / 4 := min_le_right _ _
  clear_value ξ
  refine ⟨ξ, x0, fun ε1 ε2 J X y f1 f2 hJ V _ _ M c i j k m K a l A H hM hf hc hT hF hl hA hC hy hBa hBb => ?_⟩
  obtain ⟨a1, a2⟩ := abs_lt.1 f1; obtain ⟨a3, a4⟩ := abs_lt.1 f2; obtain ⟨a5, a6⟩ := abs_lt.1 hC; obtain ⟨a7, a8⟩ := abs_lt.1 hy
  obtain ⟨c0, -, -, R⟩ := H2 (J + stk a i) y (hC.trans_le k1) (hy.trans_le k1)
  obtain ⟨-, hk, hm, W, hW, e⟩ := H1 ε1 ε2 J X (by linarith) (by linarith) (by linarith) (by linarith) hJ H hM hf hc hT hF hl hA (1 / 2 - (J + stk a i) / 2 + y) (1 / 2 - (J + stk a i) / 2 - y) (J + stk a i)
    hBa.symm hBb.symm rfl (by rw [abs_lt]; constructor <;> linarith) (by rw [abs_lt]; constructor <;> linarith) (by linarith)
  refine ⟨?_, hk, hm, R⟩
  rw [e]
  unfold Fl Af Bf
  by_cases hi : i ∈ a.targets
  · obtain ⟨v, hv, hw⟩ := hW hi
    have R' := R
    rw [← hf] at R'
    rw [hw, R'.val H hM (hc.after hM.heir hl.1 (Finset.singleton_subset_iff.2 hi)) ((hF.mid_one hl.1 hi).cong (add_comm _ _) hBa hBb) hv]
    rfl
  · have t0 : stk a i = 0 := by rw [stk, ite_eq_right hi]
    rw [t0, win_zero_left h0, sub_zero, one_mul, zero_mul, add_zero, one_mul, zero_mul, add_zero, add_zero]
    rfl

end

end SR06
