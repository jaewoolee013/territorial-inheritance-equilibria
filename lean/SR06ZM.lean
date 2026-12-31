/- SR06ZM: the middle ruler's best plans between two nearly equal leaves for a given plan (compare SR06L), and the plan with two equal halves in the game with a lottery for the heir. -/
import SR06ZF
import SR06Q

open Finset Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SR06

open Real SR03 SR04 SR05
open SR01 hiding stk
open Set (Icc)

variable {γ : ℝ}

section
variable (h0 : 0 < γ) (h1 : γ < 1)
include h0 h1

set_option maxHeartbeats 1000000 in
theorem centre_twoP : ∃ η0 > 0, ∀ ε : ℝ, 0 < ε → ε < η0 → ∃ L > 0, ∀ g > 0, ∀ r' > 0, ∃ ξ > 0, ξ ≤ ε / 2 ∧ ∀ ε1 ε2 J X : ℝ, |ε1 - ε| < ξ → |ε2 - ε| < ξ → 0 < J → J < η0 → |J ^ γ / ε ^ γ - b0 γ| < η0 →
    g ≤ L1 γ ε J - L0 γ ε J → ∀ {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c : Config V} {i j k m : V} {K : Config V → Finset V → Set (V → ℝ)} {A : V → ℝ} {a : Attack V} {l : List (Attack V)},
    Sys M K → Full K → Nice M → M.f = tullock γ → Good c → total c = 1 → Fan M c j i k m X J ε1 ε2 → War M K c j A → ValidPlan M j c (a :: l) → A ∈ SR03.Phi M (fun c' => K c' ∅) j (a :: l) c →
    ∃ y, i ∉ a.targets ∧ k ∈ a.targets ∧ m ∈ a.targets ∧
      ε1 + stk a k = 1 / 2 - J / 2 + y ∧ ε2 + stk a m = 1 / 2 - J / 2 - y ∧ |y| < r' ∧ |y| ≤ L * |ε1 - ε2| ∧ (ε1 < ε2 → 0 < y) ∧ (ε2 < ε1 → y < 0) ∧ (ε1 = ε2 → y = 0) ∧
      1 - A j = fC γ J (J ^ γ) + Nt γ ε1 ε2 J y ∧ 1 - A j ≤ fC γ J (J ^ γ) + Nt γ ε1 ε2 J 0 := by
  have bp := b0_pos h0 h1
  obtain ⟨r1, hr1, H1⟩ := centre_val2 h0 h1
  obtain ⟨C0, hC0, r2, hr2, M1, M2⟩ := Nt_move h0 h1
  obtain ⟨Cx, hCx, r3, hr3, X1⟩ := xq_lip h0 h1
  obtain ⟨r4, hr4, N1l⟩ := N1_least h0 h1
  obtain ⟨La, hLa, r5, hr5, H5⟩ := argmin_two h0 h1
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
  obtain ⟨η1, hη1, H4⟩ := centre_near2 h0 h1 (r := r / 4) (by positivity)
  set ρ := min η1 (b0 γ) / 8 with hρ
  have ρ0 : 0 < ρ := by have : 0 < min η1 (b0 γ) := by positivity
                        positivity
  have p1 : 8 * ρ ≤ η1 := by have := min_le_left η1 (b0 γ); linarith
  have p2 : 8 * ρ ≤ b0 γ := by have := min_le_right η1 (b0 γ); linarith
  obtain ⟨M4, hM4, r8, hr8, r9, hr9, H8⟩ := tie h0 h1 ρ0 (by linarith)
  set η0 := min (min η1 ρ) (min (min r8 r9) (r / 4)) / 2 with hη0
  have η00 : 0 < η0 := by positivity
  have m1 : 2 * η0 ≤ η1 := by have := (min_le_left (min η1 ρ) (min (min r8 r9) (r / 4))).trans (min_le_left _ _); linarith
  have m2 : 2 * η0 ≤ ρ := by have := (min_le_left (min η1 ρ) (min (min r8 r9) (r / 4))).trans (min_le_right _ _); linarith
  have m3 : 2 * η0 ≤ r8 := by have := (min_le_right (min η1 ρ) (min (min r8 r9) (r / 4))).trans ((min_le_left _ _).trans (min_le_left _ _)); linarith
  have m4 : 2 * η0 ≤ r9 := by have := (min_le_right (min η1 ρ) (min (min r8 r9) (r / 4))).trans ((min_le_left _ _).trans (min_le_right _ _)); linarith
  have m5 : 2 * η0 ≤ r / 4 := by have := (min_le_right (min η1 ρ) (min (min r8 r9) (r / 4))).trans (min_le_right _ _); linarith
  refine ⟨η0, η00, fun ε hε hεr => ?_⟩
  have e0 := rpow_pos_of_pos hε γ
  obtain ⟨A1, A2, -⟩ := H8 ε hε (by linarith)
  obtain ⟨ξ1, hξ1, H4⟩ := H4 ε hε (by linarith)
  set D := (ε / 2) ^ (γ - 1) with hD
  have D0 : 0 < D := rpow_pos_of_pos (by linarith) _
  set L := La * (2 / ε) with hL
  have L0' : 0 < L := by positivity
  refine ⟨L, L0', fun g hg r' hr' => ?_⟩
  set N := (C0 + 4 * Cx) * (2 * (1 + D)) with hN
  have N0 : 0 < N := by positivity
  set ξ := min (min ξ1 (ε / 2)) (min (min (ρ * ε ^ γ / N) (g / 4 / N)) (r' / (4 * L))) with hξ
  have ξ0 : 0 < ξ := by positivity
  have k1 : ξ ≤ ξ1 := (min_le_left _ _).trans (min_le_left _ _)
  have k2 : ξ ≤ ε / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have k3 : ξ * N ≤ ρ * ε ^ γ := (le_div_iff₀ N0).1 ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have k4 : ξ * N ≤ g / 4 := (le_div_iff₀ N0).1 ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have k5 : ξ * (4 * L) ≤ r' := (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ξ, ξ0, k2, fun ε1 ε2 J X hε1 hε2 hJ hJr hw hg' V _ _ M c i j k m K A a l H F hM hf hc hT hF hA hl hA' => ?_⟩
  obtain ⟨f1, f2⟩ := abs_lt.1 hε1; obtain ⟨f3, f4⟩ := abs_lt.1 hε2
  have hε1' : 0 < ε1 := by linarith
  have hε2' : 0 < ε2 := by linarith
  have t1 : X + J + ε1 + ε2 = 1 := by rw [← hT]; exact (hF.sumR hc).symm
  have gap : |ε1 - ε| + |ε1 ^ γ - ε ^ γ| + |ε2 - ε| + |ε2 ^ γ - ε ^ γ| ≤ ξ * (2 * (1 + D)) := by
    have g1 := pow_close h0 h1 hε (a := ε1) (b := ε) (by linarith) (by linarith)
    have g2 := pow_close h0 h1 hε (a := ε2) (b := ε) (by linarith) (by linarith)
    have g3 := mul_le_mul_of_nonneg_left hε1.le D0.le
    have g4 := mul_le_mul_of_nonneg_left hε2.le D0.le
    linarith
  have move : ∀ C : ℝ, 0 < C → C < r → Nt γ ε1 ε2 C 0 ≤ Nt γ ε ε C 0 + C0 * (ξ * (2 * (1 + D))) := fun C hC hCr => by
    have := M2 ε1 ε2 ε ε C 0 hε1' (by linarith) hε2' (by linarith) hε (by linarith) hε (by linarith) hC (by linarith) (by rw [abs_zero]; exact hr2)
    have := (le_abs_self _).trans (this.trans (mul_le_mul_of_nonneg_left gap hC0.le))
    linarith
  -- plans without an attack on the third neighbour
  have plan : ∀ y : ℝ, |y| < r / 2 → 1 - A j ≤ fC γ J (J ^ γ) + Nt γ ε1 ε2 J y := by
    intro y hy
    obtain ⟨y1, y2⟩ := abs_lt.1 hy
    obtain ⟨a, ha, e1, e2, e3, -⟩ := hF.plan hM (zi := 0) (zk := 1 / 2 - J / 2 + y - ε1) (zm := 1 / 2 - J / 2 - y - ε2) le_rfl (by linarith) (by linarith) (by linarith) (by linarith)
    have := hA.ge ha (T := 1 - (fC γ J (J ^ γ) + Nt γ ε1 ε2 J y)) fun B hB => by
      obtain ⟨-, -, -, W, -, e⟩ := H1 ε1 ε2 J X hε1' (by linarith) hε2' (by linarith) hJ H hM hf hc hT hF ha hB (1 / 2 - J / 2 + y) (1 / 2 - J / 2 - y) J (by rw [e2]; ring) (by rw [e3]; ring)
        (by rw [e1, add_zero]) (by rw [abs_lt]; constructor <;> linarith) (by rw [abs_lt]; constructor <;> linarith) (by linarith)
      rw [e1, win_zero_left h0, sub_zero, one_mul, zero_mul, add_zero] at e
      exact e.ge
    linarith
  have base := plan 0 (by rw [abs_zero]; positivity)
  have bas2 : 1 - A j ≤ L0 γ ε J + C0 * (ξ * (2 * (1 + D))) := by
    have := move J hJ (by linarith); rw [← Nt_L0]; linarith
  have eN : ξ * N = C0 * (ξ * (2 * (1 + D))) + 4 * Cx * (ξ * (2 * (1 + D))) := by rw [hN]; ring
  have pC : 0 ≤ C0 * (ξ * (2 * (1 + D))) := by positivity
  have pX : 0 ≤ 4 * Cx * (ξ * (2 * (1 + D))) := by positivity
  have lw : 1 - A j < (2 * kk γ + η1) * ε ^ γ := by
    have := A2 J hJ (by linarith) (by linarith)
    have := mul_le_mul_of_nonneg_right (by linarith : 2 * kk γ + 5 * ρ ≤ 2 * kk γ + η1) e0.le
    linarith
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
  have e : A j = 1 - ((1 - win (tullock γ) t J) * (fC γ C (C ^ γ) + Nt γ ε1 ε2 C y) + win (tullock γ) t J * N1 γ (1 / 2 - C / 2 + y) (1 / 2 - C / 2 - y)
    (xq γ (1 / 2 - C / 2 + y) ε1 (ε1 ^ γ)) (xq γ (1 / 2 - C / 2 - y) ε2 (ε2 ^ γ)) W) := e
  -- no attack on the third neighbour
  have tz : t = 0 := by
    by_contra hn
    have tp : 0 < t := lt_of_le_of_ne t0 (Ne.symm hn)
    have hi : i ∈ a.targets := by
      by_contra hi; rw [ht, stk, ite_eq_right hi] at tp; exact lt_irrefl _ tp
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
    have n1l : L1 γ ε C - 4 * Cx * (ξ * (2 * (1 + D))) ≤ N1 γ (1 / 2 - C / 2 + y) (1 / 2 - C / 2 - y) (xq γ (1 / 2 - C / 2 + y) ε1 (ε1 ^ γ)) (xq γ (1 / 2 - C / 2 - y) ε2 (ε2 ^ γ)) W := by
      unfold N1 at low ⊢
      linarith
    obtain ⟨-, -, c3, c4⟩ := A1 J C hJ (by linarith) (by linarith)
    have dp := H7 J C hJ (by linarith) (by linarith)
    have c5 := mul_le_mul_of_nonneg_right c4 (by linarith : 0 ≤ C ^ γ - J ^ γ)
    have c6 := (abs_le.1 (c3.trans c5)).1
    have mv := M1 ε1 ε2 J C y hε1' (by linarith) hε2' (by linarith) hJ (by linarith) (by linarith) (by linarith)
    have pl := plan y yr
    have tw : win (tullock γ) t J ≤ 1 / 2 := by
      unfold win; simp only [tullock_app]
      have a1 := rpow_nonneg t0 γ; have a2 := rpow_pos_of_pos hJ γ; have a3 := rpow_le_rpow t0 tJ.le h0.le
      rw [div_le_iff₀ (by linarith)]; linarith
    have t00 : 0 ≤ win (tullock γ) t J := win_nonneg t0 hJ.le
    set T := win (tullock γ) t J
    set Δ := C ^ γ - J ^ γ
    have Δ0 : 0 < Δ := by linarith
    set V' := 1 - A j with hV'
    have v1 : V' = (1 - T) * (fC γ C (C ^ γ) + Nt γ ε1 ε2 C y) + T * N1 γ (1 / 2 - C / 2 + y) (1 / 2 - C / 2 - y) (xq γ (1 / 2 - C / 2 + y) ε1 (ε1 ^ γ)) (xq γ (1 / 2 - C / 2 - y) ε2 (ε2 ^ γ)) W := by
      rw [hV', e]; ring
    have v2 : (1 - T) * (V' + Δ / 4) ≤ (1 - T) * (fC γ C (C ^ γ) + Nt γ ε1 ε2 C y) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have v3 := mul_le_mul_of_nonneg_left n1l t00
    have v4 : T * (V' - Δ / 8) ≤ T * (L1 γ ε C - 4 * Cx * (ξ * (2 * (1 + D)))) := mul_le_mul_of_nonneg_left (by linarith) t00
    have v5 : T * Δ ≤ 1 / 2 * Δ := mul_le_mul_of_nonneg_right tw Δ0.le
    linarith
  have CJ : C = J := by rw [hC, tz, add_zero]
  have hi : i ∉ a.targets := by
    intro hi
    have := hv.pos i hi
    rw [tz, stk, ite_eq_left hi] at ht; linarith
  rw [tz, win_zero_left h0, sub_zero, one_mul, zero_mul, add_zero] at e
  rw [CJ] at e hBa hBb
  have val : 1 - A j = fC γ J (J ^ γ) + Nt γ ε1 ε2 J y := by rw [e]; ring
  obtain ⟨z1, z2, z3, z4⟩ := H5 (r / 2) (by positivity) (by linarith) ε1 ε2 J y hε1' (by linarith) hε2' (by linarith) hJ (by linarith) yr (fun y' hy' => by have := plan y' hy'; linarith)
  have yL : |y| ≤ L * |ε1 - ε2| := by
    have q1 := pow_close h0 h1 hε (a := ε1) (b := ε2) (by linarith) (by linarith)
    have q2 : (ε / 2) ^ γ ≤ ε2 ^ γ := rpow_le_rpow (by linarith) (by linarith) h0.le
    have q3 : |y| * (ε / 2) ^ γ ≤ La * ((ε / 2) ^ (γ - 1) * |ε1 - ε2|) := (mul_le_mul_of_nonneg_left q2 (abs_nonneg y)).trans (z1.trans (mul_le_mul_of_nonneg_left q1 hLa.le))
    have q4 := rpow_pos_of_pos (by linarith : 0 < ε / 2) γ
    have q5 : (ε / 2) ^ (γ - 1) = (ε / 2) ^ γ * (2 / ε) := by rw [rpow_sub_one (by linarith)]; field_simp
    rw [q5] at q3
    have : (ε / 2) ^ γ * |y| ≤ (ε / 2) ^ γ * (L * |ε1 - ε2|) := by rw [hL]; linarith
    exact le_of_mul_le_mul_left this q4
  refine ⟨y, hi, hk, hm, hBa.symm, hBb.symm, ?_, yL, z2, z3, z4, val, base⟩
  have : |ε1 - ε2| < 2 * ξ := by rw [abs_lt]; constructor <;> linarith
  have := mul_lt_mul_of_pos_left this L0'
  linarith

/-- The plan with two equal halves in the game with a lottery for the heir. -/
theorem centre_baseL : ∃ r > 0, ∀ Q S I X : ℝ, 0 < Q → Q < r → 0 < S → S < r → 0 < I → I < r → ∀ {V : Type} [Fintype V] [DecidableEq V] {L : LModel V} {c : Config V} {i j k m : V},
    Lx γ L → Good c → total c = 1 → (∀ h, Fan (L.at h) c j i k m X I Q S) →
    ∃ b l, VP L j c (b :: l) ∧ ∀ A ∈ SR06.Phi L (fun c => SR06.EqS L c ∅) j (b :: l) c, 1 - A j ≤ fC γ I (I ^ γ) + Nt γ Q S I 0 := by
  obtain ⟨r1, hr1, H1⟩ := centre_val2 h0 h1
  refine ⟨min r1 (1 / 8), by positivity, fun Q S I X hQ hQr hS hSr hI hIr V _ _ L c i j k m hL hc hT h => ?_⟩
  have m1 := min_le_left r1 (1 / 8); have m2 := min_le_right r1 (1 / 8)
  have t1 : X + I + Q + S = 1 := by rw [← hT]; exact ((h i).sumR hc).symm
  have card4 : c.active.card ≤ 4 := by rw [(h i).act]; exact Finset.card_le_four
  obtain ⟨a, ha, e1, e2, e3, -⟩ := (h i).plan (hL.nice h0 h1 i) (zi := 0) (zk := 1 / 2 - I / 2 - Q) (zm := 1 / 2 - I / 2 - S) le_rfl (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨tg, htg⟩ := hL.rule.tag c j a ha.1
  have hv : VP L j c [(a, tg)] := ⟨ha.1, htg, trivial⟩
  refine ⟨(a, tg), [], hv, fun A hA => ?_⟩
  obtain ⟨B', -, h3⟩ := hL.split h0 h1 hc card4 hv hA
  obtain ⟨h', hh⟩ := ha.1.nonempty
  obtain ⟨h3, hB⟩ := h3 h' hh
  obtain ⟨-, -, -, W, -, e⟩ := H1 Q S I X hQ (by linarith) hS (by linarith) hI (hL.sys h0 h1 h') (hL.nice h0 h1 h') hL.f hc hT (h h') (VP.val (Mt.at L h') _ _ hv) hB
    (1 / 2 - I / 2 + 0) (1 / 2 - I / 2 - 0) I (by rw [e2]; ring) (by rw [e3]; ring)
    (by rw [e1, add_zero]) (by rw [abs_lt]; constructor <;> linarith) (by rw [abs_lt]; constructor <;> linarith) (by linarith)
  rw [e1, win_zero_left h0, sub_zero, one_mul, zero_mul, add_zero] at e
  have e : B' h' j = 1 - (fC γ I (I ^ γ) + Nt γ Q S I 0) := e
  linarith

end

end SR06
