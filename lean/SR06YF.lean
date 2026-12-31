/- SR06YF: near the tie every best plan of the middle ruler sends almost nothing against the third neighbour and splits the rest almost equally. -/
import SR06L
import SR06YB

open Filter Topology

set_option linter.unusedSectionVars false

namespace SR06

open Real SR03 SR04 SR05
open SR01 hiding stk
open Set (Icc)
open Finset (insert_subset singleton_subset_iff mem_insert mem_singleton empty_subset sum_insert sum_pair)

variable {γ : ℝ}

section
variable (h0 : 0 < γ) (h1 : γ < 1)
include h0 h1

set_option maxHeartbeats 2000000 in
theorem centre_loc : ∃ η0 > 0, ∀ ε Js : ℝ, 0 < ε → ε < η0 → 0 < Js → Js < η0 → |Js ^ γ / ε ^ γ - b0 γ| < η0 → L0 γ ε Js = L1 γ ε Js → ∀ r' > 0, ∃ ξ > 0, ∀ ε1 ε2 J X : ℝ, |ε1 - ε| < ξ → |ε2 - ε| < ξ → |J - Js| < ξ →
    ∀ {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c : Config V} {i j k m : V} {K : Config V → Finset V → Set (V → ℝ)} {A : V → ℝ},
    Sys M K → Full K → Nice M → M.f = tullock γ → Good c → total c = 1 → Fan M c j i k m X J ε1 ε2 → War M K c j A →
    ∃ a l y W, ValidPlan M j c (a :: l) ∧ A ∈ Phi M (fun c' => K c' ∅) j (a :: l) c ∧ k ∈ a.targets ∧ m ∈ a.targets ∧ stk a i < r' ∧ |y| < r' ∧
      ε1 + stk a k = 1 / 2 - (J + stk a i) / 2 + y ∧ ε2 + stk a m = 1 / 2 - (J + stk a i) / 2 - y ∧ (i ∈ a.targets → ∃ v ∈ K (after M c j a {i}) ∅, W = v j) ∧
      1 - A j = (1 - win (tullock γ) (stk a i) J) * Af γ ε1 ε2 (J + stk a i) y + win (tullock γ) (stk a i) J * N1 γ (1 / 2 - (J + stk a i) / 2 + y) (1 / 2 - (J + stk a i) / 2 - y)
        (xq γ (1 / 2 - (J + stk a i) / 2 + y) ε1 (ε1 ^ γ)) (xq γ (1 / 2 - (J + stk a i) / 2 - y) ε2 (ε2 ^ γ)) W := by
  have bp := b0_pos h0 h1
  obtain ⟨r1, hr1, H1⟩ := centre_val2 h0 h1
  obtain ⟨C0, hC0, r2, hr2, M1, M2⟩ := Nt_move h0 h1
  obtain ⟨Cx, hCx, r3, hr3, X1⟩ := xq_lip h0 h1
  obtain ⟨r4, hr4, N1l⟩ := N1_least h0 h1
  obtain ⟨cv, hcv, Lv, hLv, r5, hr5, CV⟩ := Nt_conv h0 h1
  obtain ⟨r7, hr7, H7⟩ := pow_gap h0 h1
  set r := min (min (min r1 r2) (min r3 r4)) (min (min r5 r7) (1 / 8)) with hr
  have r0 : 0 < r := by positivity
  have n1 : r ≤ r1 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have n2 : r ≤ r2 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have n3 : r ≤ r3 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have n4 : r ≤ r4 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have n5 : r ≤ r5 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have n7 : r ≤ r7 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have n8 : r ≤ 1 / 8 := (min_le_right _ _).trans (min_le_right _ _)
  clear_value r
  obtain ⟨η1, hη1, H4⟩ := centre_near2 h0 h1 (r := r / 4) (by positivity)
  set ρ := min η1 (b0 γ) / 8 with hρ
  have ρ0 : 0 < ρ := by have : 0 < min η1 (b0 γ) := by positivity
                        positivity
  have p1 : 8 * ρ ≤ η1 := by have := min_le_left η1 (b0 γ); linarith
  have p2 : 8 * ρ ≤ b0 γ := by have := min_le_right η1 (b0 γ); linarith
  obtain ⟨M4, hM4, r8, hr8, r9, hr9, H8⟩ := tie h0 h1 ρ0 (by linarith)
  set η0 := min (min η1 ρ) (min (min r8 r9) (r / 4)) / 4 with hη0
  have η00 : 0 < η0 := by positivity
  have m1 : 4 * η0 ≤ η1 := by have := (min_le_left (min η1 ρ) (min (min r8 r9) (r / 4))).trans (min_le_left _ _); linarith
  have m2 : 4 * η0 ≤ ρ := by have := (min_le_left (min η1 ρ) (min (min r8 r9) (r / 4))).trans (min_le_right _ _); linarith
  have m3 : 4 * η0 ≤ r8 := by have := (min_le_right (min η1 ρ) (min (min r8 r9) (r / 4))).trans ((min_le_left _ _).trans (min_le_left _ _)); linarith
  have m4 : 4 * η0 ≤ r9 := by have := (min_le_right (min η1 ρ) (min (min r8 r9) (r / 4))).trans ((min_le_left _ _).trans (min_le_right _ _)); linarith
  have m5 : 4 * η0 ≤ r / 4 := by have := (min_le_right (min η1 ρ) (min (min r8 r9) (r / 4))).trans (min_le_right _ _); linarith
  clear_value η0
  refine ⟨η0, η00, fun ε Js hε hεr hJs hJsr hw je r' hr' => ?_⟩
  have e0 := rpow_pos_of_pos hε γ
  obtain ⟨A1, A2, -⟩ := H8 ε hε (by linarith)
  obtain ⟨ξ1, hξ1, H4⟩ := H4 ε hε (by linarith)
  set D := (ε / 2) ^ (γ - 1) with hD
  have D0 : 0 < D := rpow_pos_of_pos (by linarith) _
  set DJ := (Js / 2) ^ (γ - 1) with hDJ
  have DJ0 : 0 < DJ := rpow_pos_of_pos (by linarith) _
  set c' := cv * ε ^ γ with hc'
  have c'0 : 0 < c' := by positivity
  set σ := min (min (r' / 32) (c' * r' ^ 2 / 4)) (ρ * ε ^ γ) with hσ
  have σ0 : 0 < σ := by positivity
  have σ1 : σ ≤ r' / 32 := (min_le_left _ _).trans (min_le_left _ _)
  have σ2 : σ ≤ c' * r' ^ 2 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have σ3 : σ ≤ ρ * ε ^ γ := min_le_right _ _
  set N := (2 * C0 + 4 * Cx) * (2 * (1 + D)) + 6 * DJ with hN
  have N0 : 0 < N := by positivity
  set ξ := min (min ξ1 (ε / 2)) (min (min (Js / 2) η0) (σ / N)) with hξ
  have ξ0 : 0 < ξ := by positivity
  have k1 : ξ ≤ ξ1 := (min_le_left _ _).trans (min_le_left _ _)
  have k2 : ξ ≤ ε / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have k3 : ξ ≤ Js / 2 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have k6 : ξ ≤ η0 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have k4 : ξ * N ≤ σ := (le_div_iff₀ N0).1 ((min_le_right _ _).trans (min_le_right _ _))
  clear_value ξ σ
  refine ⟨ξ, ξ0, fun ε1 ε2 J X hε1 hε2 hJ' V _ _ M c i j k m K A H F hM hf hc hT hF hA => ?_⟩
  obtain ⟨f1, f2⟩ := abs_lt.1 hε1; obtain ⟨f3, f4⟩ := abs_lt.1 hε2; obtain ⟨f5, f6⟩ := abs_lt.1 hJ'
  have hε1' : 0 < ε1 := by linarith
  have hε2' : 0 < ε2 := by linarith
  have hJ : 0 < J := by linarith
  have hJr : J < 2 * η0 := by linarith
  have t1 : X + J + ε1 + ε2 = 1 := by rw [← hT]; exact (hF.sumR hc).symm
  have gap : |ε1 - ε| + |ε1 ^ γ - ε ^ γ| + |ε2 - ε| + |ε2 ^ γ - ε ^ γ| ≤ ξ * (2 * (1 + D)) := by
    have g1 := pow_close h0 h1 hε (a := ε1) (b := ε) (by linarith) (by linarith)
    have g2 := pow_close h0 h1 hε (a := ε2) (b := ε) (by linarith) (by linarith)
    have g3 := mul_le_mul_of_nonneg_left hε1.le D0.le
    have g4 := mul_le_mul_of_nonneg_left hε2.le D0.le
    linarith
  have gJ : |J ^ γ - Js ^ γ| ≤ DJ * ξ := by
    have g1 := pow_close h0 h1 hJs (a := J) (b := Js) (by linarith) (by linarith)
    exact g1.trans (mul_le_mul_of_nonneg_left hJ'.le DJ0.le)
  have pC : 0 ≤ C0 * (ξ * (2 * (1 + D))) := by positivity
  have pX : 0 ≤ Cx * (ξ * (2 * (1 + D))) := by positivity
  have pJ : 0 ≤ DJ * ξ := by positivity
  have eN : 2 * (C0 * (ξ * (2 * (1 + D)))) + 4 * (Cx * (ξ * (2 * (1 + D)))) + 6 * (DJ * ξ) ≤ σ := by
    have : ξ * N = 2 * (C0 * (ξ * (2 * (1 + D)))) + 4 * (Cx * (ξ * (2 * (1 + D)))) + 6 * (DJ * ξ) := by rw [hN]; ring
    linarith
  have hwJ : |J ^ γ / ε ^ γ - b0 γ| < ρ := by
    have a1 : |J ^ γ / ε ^ γ - Js ^ γ / ε ^ γ| ≤ ρ / 4 := by
      rw [← sub_div, abs_div, abs_of_pos e0, div_le_iff₀ e0]; linarith
    have := abs_sub_le (J ^ γ / ε ^ γ) (Js ^ γ / ε ^ γ) (b0 γ); linarith
  -- the gap at `J`
  have gapJ : L0 γ ε J - 6 * (DJ * ξ) ≤ L1 γ ε J := by
    have key : ∀ C C' : ℝ, 0 < C → C ≤ C' → C' < r8 → |(L1 γ ε C' - L0 γ ε C') - (L1 γ ε C - L0 γ ε C)| ≤ 6 * (C' ^ γ - C ^ γ) := fun C C' hC hCC hC' => by
      obtain ⟨a1, a2, a3, a4⟩ := A1 C C' hC hCC hC'
      have mo := rpow_le_rpow hC.le hCC h0.le
      have a5 := (abs_le.1 (a3.trans (mul_le_mul_of_nonneg_right a4 (by linarith))))
      rw [abs_le]; constructor <;> linarith
    obtain ⟨b4', b4''⟩ := abs_le.1 gJ
    rcases le_total J Js with hh | hh
    · have := (abs_le.1 (key J Js hJ hh (by linarith))).2; linarith
    · have := (abs_le.1 (key Js J hJs hh (by linarith))).1; linarith
  have move : ∀ C y : ℝ, 0 < C → C < r → |y| < r → |Nt γ ε1 ε2 C y - Nt γ ε ε C y| ≤ C0 * (ξ * (2 * (1 + D))) := fun C y hC hCr hy => by
    have := M2 ε1 ε2 ε ε C y hε1' (by linarith) hε2' (by linarith) hε (by linarith) hε (by linarith) hC (by linarith) (by linarith)
    exact this.trans (mul_le_mul_of_nonneg_left gap hC0.le)
  -- the plan with equal halves
  have base : 1 - A j ≤ L0 γ ε J + C0 * (ξ * (2 * (1 + D))) := by
    obtain ⟨a, ha, e1, e2, e3, -⟩ := hF.plan hM (zi := 0) (zk := 1 / 2 - J / 2 - ε1) (zm := 1 / 2 - J / 2 - ε2) le_rfl (by linarith) (by linarith) (by linarith) (by linarith)
    have := hA.ge ha (T := 1 - (fC γ J (J ^ γ) + Nt γ ε1 ε2 J 0)) fun B hB => by
      obtain ⟨-, -, -, W, -, e⟩ := H1 ε1 ε2 J X hε1' (by linarith) hε2' (by linarith) hJ H hM hf hc hT hF ha hB (1 / 2 - J / 2 + 0) (1 / 2 - J / 2 - 0) J (by rw [e2]; ring) (by rw [e3]; ring)
        (by rw [e1, add_zero]) (by rw [abs_lt]; constructor <;> linarith) (by rw [abs_lt]; constructor <;> linarith) (by linarith)
      rw [e1, win_zero_left h0, sub_zero, one_mul, zero_mul, add_zero] at e
      exact e.ge
    have mv := (abs_le.1 (move J 0 hJ (by linarith) (by rw [abs_zero]; exact r0))).2
    rw [← Nt_L0]; linarith
  have lw : 1 - A j < (2 * kk γ + η1) * ε ^ γ := by
    have := A2 J hJ (by linarith) hwJ
    have := mul_le_mul_of_nonneg_right (by linarith : 2 * kk γ + 5 * ρ ≤ 2 * kk γ + η1) e0.le
    linarith
  obtain ⟨⟨a, l, hl, hA'⟩, -⟩ := id hA
  obtain ⟨d1, d2, d3⟩ := H4 ε1 ε2 J X (by linarith) (by linarith) hJ (by linarith) (by linarith) H F hM hf hc hT hF hl hA' lw
  have hv := hl.1
  have sum := stk_sum hv (hF.targets hv)
  rw [sum_insert (by simp [hF.ik, hF.im]), sum_pair hF.km, hF.rj] at sum
  obtain ⟨t, ht⟩ : ∃ t, t = stk a i := ⟨_, rfl⟩
  have t0 : 0 ≤ t := by rw [ht]; exact stk_nonneg hv i
  have tJ : t < J := by
    obtain ⟨e1, -⟩ := abs_lt.1 d3
    rw [← ht] at e1
    have : 3 / 4 < J / (J + t) := by linarith
    rw [lt_div_iff₀ (by linarith)] at this; linarith
  obtain ⟨C, hC⟩ : ∃ C, C = J + t := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = ε1 + stk a k - (1 / 2 - C / 2) := ⟨_, rfl⟩
  have C00 : 0 < C := by linarith
  obtain ⟨d4, d5'⟩ := abs_lt.1 d1; obtain ⟨d6, d7⟩ := abs_lt.1 d2
  have hBa : 1 / 2 - C / 2 + y = ε1 + stk a k := by rw [hy]; ring
  have hBb : 1 / 2 - C / 2 - y = ε2 + stk a m := by linarith
  have yr : |y| < r / 2 := by rw [abs_lt]; constructor <;> linarith
  obtain ⟨-, hk, hm, W, hW, e⟩ := H1 ε1 ε2 J X hε1' (by linarith) hε2' (by linarith) hJ H hM hf hc hT hF hl hA' (1 / 2 - C / 2 + y) (1 / 2 - C / 2 - y) C hBa hBb (by rw [hC, ht])
    (by rw [hBa]; linarith) (by rw [hBb]; linarith) (by linarith)
  rw [← ht] at e
  have e : A j = 1 - ((1 - win (tullock γ) t J) * Af γ ε1 ε2 C y + win (tullock γ) t J * N1 γ (1 / 2 - C / 2 + y) (1 / 2 - C / 2 - y)
    (xq γ (1 / 2 - C / 2 + y) ε1 (ε1 ^ γ)) (xq γ (1 / 2 - C / 2 - y) ε2 (ε2 ^ γ)) W) := e
  have T0 : 0 ≤ win (tullock γ) t J := win_nonneg t0 hJ.le
  have tw : win (tullock γ) t J ≤ 1 / 2 := by
    unfold win; simp only [tullock_app]
    have a1 := rpow_nonneg t0 γ; have a2 := rpow_pos_of_pos hJ γ; have a3 := rpow_le_rpow t0 tJ.le h0.le
    rw [div_le_iff₀ (by linarith)]; linarith
  -- the loss when the third neighbour is beaten
  have two : win (tullock γ) t J * (L1 γ ε C - 4 * (Cx * (ξ * (2 * (1 + D))))) ≤ win (tullock γ) t J * N1 γ (1 / 2 - C / 2 + y) (1 / 2 - C / 2 - y)
      (xq γ (1 / 2 - C / 2 + y) ε1 (ε1 ^ γ)) (xq γ (1 / 2 - C / 2 - y) ε2 (ε2 ^ γ)) W := by
    by_cases hi : i ∈ a.targets
    swap
    · have : t = 0 := by rw [ht, stk, ite_eq_right hi]
      rw [this, win_zero_left h0, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ T0
    obtain ⟨v, hv', hWv⟩ := hW hi
    have gW : Good (after M c j a {i}) := hc.after hM.heir hv (singleton_subset_iff.2 hi)
    have R : Row M (after M c j a {i}) j k m C (1 / 2 - C / 2 + y) (1 / 2 - C / 2 - y) := (hF.mid_one hv hi).cong (by rw [hC, ht]; ring) hBa.symm hBb.symm
    have low := N1l ε C y hε (by linarith) C00 (by linarith) (by linarith) H hM hf gW R hv'
    rw [← hWv] at low
    have hWI : W ∈ Icc (0:ℝ) 1 := by
      have tot : total (after M c j a {i}) = 1 := by rw [← hT]; exact total_after hv (singleton_subset_iff.2 hi)
      have bx := H.box hM _ _ _ hv' j
      rw [show sumR (after M c j a {i}) = total (after M c j a {i}) from rfl, tot] at bx
      rw [hWv]; exact bx
    have Ba0 : ε < 1 / 2 - C / 2 + y ∧ 1 / 2 - C / 2 + y ≤ 1 := by constructor <;> linarith
    have Bb0 : ε < 1 / 2 - C / 2 - y ∧ 1 / 2 - C / 2 - y ≤ 1 := by constructor <;> linarith
    have Bay : |1 / 2 - C / 2 + y - 1 / 2| < r3 := by rw [abs_lt]; constructor <;> linarith
    have Bby : |1 / 2 - C / 2 - y - 1 / 2| < r3 := by rw [abs_lt]; constructor <;> linarith
    have pa := ph_mem h0 h1 (y := 1 / 2 - C / 2 + y) ⟨by linarith, Ba0.2⟩
    have pb := ph_mem h0 h1 (y := 1 / 2 - C / 2 - y) ⟨by linarith, Bb0.2⟩
    have x1 := X1 (1 / 2 - C / 2 + y) ε1 ε Bay hε1' (by linarith) hε (by linarith)
    have x2 := X1 (1 / 2 - C / 2 - y) ε2 ε Bby hε2' (by linarith) hε (by linarith)
    have xm : ∀ {B e : ℝ}, 0 < e → e ≤ B → xq γ B e (e ^ γ) ∈ Icc (0:ℝ) 1 := fun {B e} he hB => by
      rw [← lose_xq h0 h1 he hB]
      have := win_nonneg (γ := γ) (by linarith : 0 ≤ B - e) he.le; have := win_le_one (γ := γ) (by linarith : 0 ≤ B - e) he
      constructor <;> linarith
    have nl := N1_lip (x := xq γ (1 / 2 - C / 2 + y) ε1 (ε1 ^ γ)) (z := xq γ (1 / 2 - C / 2 - y) ε2 (ε2 ^ γ)) (x' := xq γ (1 / 2 - C / 2 + y) ε (ε ^ γ)) (z' := xq γ (1 / 2 - C / 2 - y) ε (ε ^ γ))
      ⟨pa.1, pa.2.1⟩ ⟨pb.1, pb.2.1⟩ hWI (xm hε1' (by linarith)) (xm hε (by linarith))
    rw [abs_sub_comm] at x1 x2
    have gap' := mul_le_mul_of_nonneg_left gap hCx.le
    unfold N1 at low ⊢
    linarith
  -- the loss when he is not beaten
  have one : L0 γ ε C + 2 * (c' * y ^ 2) - C0 * (ξ * (2 * (1 + D))) ≤ Af γ ε1 ε2 C y := by
    have a1 := (abs_le.1 (move C y C00 (by linarith) (by linarith))).1
    have rr : |ε ^ γ / ε ^ γ - 1| < r5 := by rw [div_self e0.ne', sub_self, abs_zero]; exact hr5
    have a2 := (CV ε ε hε (by linarith) hε (by linarith) rr).1 C y (-y) C00 (by linarith) (by linarith) (by rw [abs_neg]; linarith)
    have a3 : Nt γ ε ε C (-y) = Nt γ ε ε C y := by rw [Nt_symm, neg_neg]
    rw [a3, add_neg_cancel, zero_div, sub_neg_eq_add] at a2
    have a4 : cv * ε ^ γ * (y + y) ^ 2 = 4 * (c' * y ^ 2) := by rw [hc']; ring
    unfold Af; rw [← Nt_L0]; linarith
  obtain ⟨c1, -, c3, c4⟩ := A1 J C hJ (by linarith) (by linarith)
  have dp := H7 J C hJ (by linarith) (by linarith)
  have c5 := mul_le_mul_of_nonneg_right c4 (by linarith : 0 ≤ C ^ γ - J ^ γ)
  have c6 := (abs_le.1 (c3.trans c5)).1
  have y20 : 0 ≤ c' * y ^ 2 := by positivity
  set T := win (tullock γ) t J with hTd
  set Δ := C ^ γ - J ^ γ with hΔ
  have Δ0 : 0 ≤ Δ := by linarith
  set PC := C0 * (ξ * (2 * (1 + D))) with hPC
  set PX := Cx * (ξ * (2 * (1 + D))) with hPX
  have fin : Δ / 16 + c' * y ^ 2 ≤ σ := by
    set n1 := N1 γ (1 / 2 - C / 2 + y) (1 / 2 - C / 2 - y) (xq γ (1 / 2 - C / 2 + y) ε1 (ε1 ^ γ)) (xq γ (1 / 2 - C / 2 - y) ε2 (ε2 ^ γ)) W
    have v1 : (1 - T) * (L0 γ ε J + Δ / 4 + 2 * (c' * y ^ 2) - PC) ≤ (1 - T) * Af γ ε1 ε2 C y := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have v2 : T * (L0 γ ε J - 6 * (DJ * ξ) - Δ / 8 - 4 * PX) ≤ T * (L1 γ ε C - 4 * PX) := mul_le_mul_of_nonneg_left (by linarith) T0
    have v3 : T * Δ ≤ 1 / 2 * Δ := mul_le_mul_of_nonneg_right tw Δ0
    have v4 : T * (c' * y ^ 2) ≤ 1 / 2 * (c' * y ^ 2) := mul_le_mul_of_nonneg_right tw y20
    have v5 : 0 ≤ T * PC := mul_nonneg T0 pC
    have v6 : T * PX ≤ 1 * PX := mul_le_mul_of_nonneg_right (by linarith) pX
    have v7 : T * (DJ * ξ) ≤ 1 * (DJ * ξ) := mul_le_mul_of_nonneg_right (by linarith) pJ
    linarith
  have fC : J + stk a i = C := by rw [hC, ht]
  refine ⟨a, l, y, W, hl, hA', hk, hm, by rw [← ht]; linarith, ?_, by rw [fC]; exact hBa.symm, by rw [fC]; exact hBb.symm, hW, ?_⟩
  · have y3 : 0 < c' * r' ^ 2 := by positivity
    have y2 : c' * y ^ 2 < c' * r' ^ 2 := by linarith
    exact abs_lt_of_sq_lt_sq (lt_of_mul_lt_mul_left y2 c'0.le) hr'.le
  · rw [fC, ← ht, e]; ring

end

end SR06
