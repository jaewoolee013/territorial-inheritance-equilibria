/- SR06ZD: three statements about the star near the tie, in the form needed for lotteries: the third neighbour's payoff for each heir (SR06YE), the best plans of the middle ruler, for a given
plan (SR06YF), and the conditions `Loc` for any payoff function of the third neighbour (SR06YD). -/
import SR06YG
import SR06YF

open Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SR06

open Real SR03 SR04 SR05
open SR01 hiding stk
open Set (Icc)
open Finset (insert_subset singleton_subset_iff mem_insert mem_singleton empty_subset sum_insert sum_pair)

variable {γ : ℝ}

section
variable (h0 : 0 < γ) (h1 : γ < 1)
include h0 h1

set_option maxHeartbeats 1000000 in
/-- **The third neighbour's payoff.** -/
theorem centre_i4 : ∃ r > 0, ∀ ε1 ε2 I X : ℝ, 0 < ε1 → ε1 < r → 0 < ε2 → ε2 < r → 0 < I → ∀ {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c : Config V} {i j k m : V}
    {K : Config V → Finset V → Set (V → ℝ)} {a : Attack V} {l : List (Attack V)} {A : V → ℝ}, Sys M K → Nice M → M.f = tullock γ → Good c → total c = 1 →
    Fan M c j i k m X I ε1 ε2 → ValidPlan M j c (a :: l) → A ∈ Phi M (fun c' => K c' ∅) j (a :: l) c → ∀ C y : ℝ, C = I + stk a i → ε1 + stk a k = 1 / 2 - C / 2 + y → ε2 + stk a m = 1 / 2 - C / 2 - y →
    C < r → |y| < r → Cl (tullock γ) C (1 / 2 - C / 2 + y) (1 / 2 - C / 2 - y) (EmV γ (1 / 2 - C / 2 + y) (1 / 2 - C / 2 - y)) (lo γ (1 / 2 - C / 2 + y) (us γ (1 / 2 - C / 2 + y) (1 / 2 - C / 2 - y)))
      (lo γ (1 / 2 - C / 2 - y) (1 - us γ (1 / 2 - C / 2 + y) (1 / 2 - C / 2 - y))) →
    (i ∉ a.targets → A i = Hf γ ε1 ε2 C y (1 / 2 - C / 2 + y) ∨ A i = Hf γ ε1 ε2 C y (1 / 2 - C / 2 - y)) ∧
    (i ∈ a.targets → (M.heir c j a = i → A i = (1 - win (tullock γ) (stk a i) I) * Gf γ ε1 ε2 C y) ∧
      (M.heir c j a = k → A i = (1 - win (tullock γ) (stk a i) I) * Hf γ ε1 ε2 C y (1 / 2 - C / 2 - y)) ∧
      (M.heir c j a = m → A i = (1 - win (tullock γ) (stk a i) I) * Hf γ ε1 ε2 C y (1 / 2 - C / 2 + y))) := by
  obtain ⟨r1, hr1, H1⟩ := half_val h0 h1
  refine ⟨min r1 (1 / 8) / 2, by positivity, fun ε1 ε2 I X hε hεr hε2 hεr2 hI V _ _ M c i j k m K a l A H hM hf hc hT h hl hA C y hC hBa hBb hCr hy R => ?_⟩
  have m1 := min_le_left r1 (1 / 8); have m2 := min_le_right r1 (1 / 8)
  obtain ⟨y1, y2⟩ := abs_lt.1 hy
  have hv := hl.1
  have z1 := stk_nonneg hv i
  have sum := stk_sum hv (h.targets hv)
  rw [sum_insert (by simp [h.ik, h.im]), sum_pair h.km, h.rj] at sum
  have t1 : X + I + ε1 + ε2 = 1 := by rw [← hT]; exact (h.sumR hc).symm
  have C0 : 0 < C := by linarith
  have dA : |1 / 2 - C / 2 + y - 1 / 2| < r1 := by rw [abs_lt]; constructor <;> linarith
  have dB : |1 / 2 - C / 2 - y - 1 / 2| < r1 := by rw [abs_lt]; constructor <;> linarith
  have mem : ∀ {t}, 0 < stk a t → t ∈ a.targets := fun {t} ht => by
    by_contra hn; rw [stk, ite_eq_right hn] at ht; exact lt_irrefl _ ht
  have hk : k ∈ a.targets := mem (by linarith)
  have hm : m ∈ a.targets := mem (by linarith)
  have gd : ∀ {W}, W ⊆ a.targets → Good (after M c j a W) := fun hW => hc.after hM.heir hv hW
  obtain ⟨v, b1, b2, b3, b4⟩ := phi_ext (l := l) hM.zero (h.targets hv) hA
  have tot := b4 i
  rw [pz_three _ _ h.ik h.im h.km] at tot
  simp only [pw, h.ri, h.rk, h.rm, hf] at tot
  have qk : win (tullock γ) (stk a k) ε1 = 1 - xq γ (1 / 2 - C / 2 + y) ε1 (ε1 ^ γ) := by
    have := lose_xq h0 h1 hε (by linarith : ε1 ≤ 1 / 2 - C / 2 + y)
    rw [show 1 / 2 - C / 2 + y - ε1 = stk a k by linarith] at this; linarith
  have qm : win (tullock γ) (stk a m) ε2 = 1 - xq γ (1 / 2 - C / 2 - y) ε2 (ε2 ^ γ) := by
    have := lose_xq h0 h1 hε2 (by linarith : ε2 ≤ 1 / 2 - C / 2 - y)
    rw [show 1 / 2 - C / 2 - y - ε2 = stk a m by linarith] at this; linarith
  rw [qk, qm] at tot
  have dead : ∀ W : Finset V, i ∈ W → win (tullock γ) (stk a i) I * v W i = 0 := by
    intro W hi
    by_cases hW : W ⊆ a.targets
    · have ac : i ∉ (after M c j a W).active := by rw [active_win hv hW ⟨i, hi⟩]; simp [hi]
      by_cases e : W = a.targets
      · rw [e] at ac ⊢
        rw [H.phi_zero hM (gd subset_rfl) hl.2.2 b2 ac, mul_zero]
      · rw [H.zero hM.heir _ ∅ _ (b1 W hW e) ac, mul_zero]
    · rw [b3 W hW]; simp
  have ne : ∀ {s t : V}, s ∈ a.targets → s ≠ t → ({t} : Finset V) ≠ a.targets := fun hs hn e => hn (by rw [← e, mem_singleton] at hs; exact hs)
  have v1 : v {k} i = iv γ (1 / 2 - C / 2 - y) C :=
    (H1 _ C dB C0 (by linarith) H hM hf (gd (singleton_subset_iff.2 hk)) ((h.swap.mid_one hv hk).cong (by linarith) hC.symm hBb)
      (b1 {k} (singleton_subset_iff.2 hk) (ne hm h.km.symm))).2
  have v2 : v {m} i = iv γ (1 / 2 - C / 2 + y) C :=
    (H1 _ C dA C0 (by linarith) H hM hf (gd (singleton_subset_iff.2 hm)) ((h.swap'.swap.mid_one hv hm).cong (by linarith) hC.symm hBa)
      (b1 {m} (singleton_subset_iff.2 hm) (ne hk h.km))).2
  have v3 : v {k, m} i = ph γ C := by
    have hW : ({k, m} : Finset V) ⊆ a.targets := insert_subset hk (singleton_subset_iff.2 hm)
    have D := (h.swap.swap'.mid_two hv hk hm).cong (X' := 1 - C) (Y' := C) (by linarith) hC.symm
    have val : win (tullock γ) C (1 - C) = ph γ C := win_ph C0.le
    by_cases e : ({k, m} : Finset V) = a.targets
    · have hl2 : ValidPlan M j (after M c j a {k, m}) l := by rw [e]; exact hl.2.2
      have h2' : v {k, m} ∈ Phi M (fun c' => K c' ∅) j l (after M c j a {k, m}) := by rw [e]; exact b2
      have := (duo_any H hM (gd hW) D hl2 h2').2
      rw [this, hf, val]; ring
    · have := (H.duo hM D (b1 _ hW e)).2
      rw [this, hf, val]; ring
  have e0 : (∅ : Finset V) ≠ a.targets := hv.nonempty.ne_empty.symm
  have k0 := b1 ∅ (empty_subset _) e0
  have g0 := gd (empty_subset a.targets)
  have v0k : M.heir c j a = k → v ∅ i = iv γ (1 / 2 - C / 2 - y) C := fun hr =>
    (H1 _ C dB C0 (by linarith) H hM hf g0 ((h.swap.mid_none hM.heir hv hr).cong (by linarith) hC.symm hBb) k0).2
  have v0m : M.heir c j a = m → v ∅ i = iv γ (1 / 2 - C / 2 + y) C := fun hr =>
    (H1 _ C dA C0 (by linarith) H hM hf g0 ((h.swap'.swap.mid_none hM.heir hv hr).cong (by linarith) hC.symm hBa) k0).2
  have v0i : M.heir c j a = i → v ∅ i = EmV γ (1 / 2 - C / 2 + y) (1 / 2 - C / 2 - y) := fun hr => by
    rw [← hf] at R
    exact R.val H hM g0 ((h.mid_none hM.heir hv hr).cong hC.symm hBa hBb) k0
  have hh := hM.heir c j a hv.nonempty
  have hh' := h.targets hv hh
  simp only [mem_insert, mem_singleton] at hh'
  constructor
  · intro hi
    have pi : win (tullock γ) (stk a i) I = 0 := by rw [← hf]; exact win_zero hM hi
    rw [pi, v1, v2, v3] at tot
    rcases hh' with hr | hr | hr
    · rw [hr] at hh; exact absurd hh hi
    · right; rw [tot, v0k hr]; unfold Hf Gf; ring
    · left; rw [tot, v0m hr]; unfold Hf Gf; ring
  · intro hi
    have d1 := dead {i} (by simp); have d2 := dead {i, k} (by simp); have d3 := dead {i, m} (by simp); have d4 := dead {i, k, m} (by simp)
    rw [v1, v2, v3] at tot
    set x := xq γ (1 / 2 - C / 2 + y) ε1 (ε1 ^ γ)
    set z := xq γ (1 / 2 - C / 2 - y) ε2 (ε2 ^ γ)
    have gen : ∀ B, v ∅ i = B → A i = (1 - win (tullock γ) (stk a i) I) * (Gf γ ε1 ε2 C y - x * z * (EmV γ (1 / 2 - C / 2 + y) (1 / 2 - C / 2 - y) - B)) := by
      intro B hB
      rw [hB] at tot
      rw [tot]; unfold Gf
      linear_combination (1 - (1 - x)) * (1 - (1 - z)) * d1 + (1 - x) * (1 - (1 - z)) * d2 + (1 - (1 - x)) * (1 - z) * d3 + (1 - x) * (1 - z) * d4
    exact ⟨fun hr => by rw [gen _ (v0i hr), sub_self, mul_zero, sub_zero], fun hr => gen _ (v0k hr), fun hr => gen _ (v0m hr)⟩

set_option maxHeartbeats 2000000 in
theorem centre_loc' : ∃ η0 > 0, ∀ ε Js : ℝ, 0 < ε → ε < η0 → 0 < Js → Js < η0 → |Js ^ γ / ε ^ γ - b0 γ| < η0 → L0 γ ε Js = L1 γ ε Js → ∀ r' > 0, ∃ ξ > 0, ∀ ε1 ε2 J X : ℝ, |ε1 - ε| < ξ → |ε2 - ε| < ξ → |J - Js| < ξ →
    ∀ {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c : Config V} {i j k m : V} {K : Config V → Finset V → Set (V → ℝ)} {A : V → ℝ},
    Sys M K → Full K → Nice M → M.f = tullock γ → Good c → total c = 1 → Fan M c j i k m X J ε1 ε2 → War M K c j A →
    ∀ a l, ValidPlan M j c (a :: l) → A ∈ Phi M (fun c' => K c' ∅) j (a :: l) c → ∃ y W, k ∈ a.targets ∧ m ∈ a.targets ∧ stk a i < r' ∧ |y| < r' ∧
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
  refine ⟨ξ, ξ0, fun ε1 ε2 J X hε1 hε2 hJ' V _ _ M c i j k m K A H F hM hf hc hT hF hA a l hl hA' => ?_⟩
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
  refine ⟨y, W, hk, hm, by rw [← ht]; linarith, ?_, by rw [fC]; exact hBa.symm, by rw [fC]; exact hBb.symm, hW, ?_⟩
  · have y3 : 0 < c' * r' ^ 2 := by positivity
    have y2 : c' * y ^ 2 < c' * r' ^ 2 := by linarith
    exact abs_lt_of_sq_lt_sq (lt_of_mul_lt_mul_left y2 c'0.le) hr'.le
  · rw [fC, ← ht, e]; ring

set_option maxHeartbeats 2000000 in
/-- **The local conditions near the tie.** -/
theorem loc_exF : ∃ r0 > 0, ∀ ε Js : ℝ, 0 < ε → ε < r0 → 0 < Js → Js < r0 → L0 γ ε Js = L1 γ ε Js → ∀ F : ℝ → ℝ → ℝ → ℝ → ℝ, LL (fun p : P4 => F p.1 p.2.1 p.2.2.1 p.2.2.2) (ε, ε, Js, 0) → 0 < F ε ε Js 0 → F ε ε Js 0 < 1 → ∃ Λ g0 : ℝ, 0 < Λ ∧ 0 < g0 ∧ ∀ ρ > 0, ∃ J1 J2 r ω c : ℝ, Js - ρ < J1 ∧ J1 < Js ∧ Js < J2 ∧ J2 < Js + ρ ∧ r < ρ ∧ ∃ ξ > 0,
    ∀ ε1 ε2 : ℝ, |ε1 - ε| < ξ → |ε2 - ε| < ξ → (1 / 2 ≤ γ ∨ ε1 = ε2) → Loc γ (Af γ ε1 ε2) (Bf γ ε1 ε2) (F ε1 ε2) J1 J2 r c ω Λ g0 ∧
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
  refine ⟨q, q0, fun ε Js e0 e1 j0 j1 je F LG g1 g2 => ?_⟩
  obtain ⟨SA, SB, -⟩ := ABG_sd h0 h1 e0 (by linarith) j0 (by linarith)
  have sy : ∀ᶠ y : ℝ in 𝓝 0, |y| < 1 / 4 := by
    have : ContinuousAt (fun y : ℝ => |y|) 0 := continuous_abs.continuousAt
    exact this.eventually_lt continuousAt_const (by simp)
  have yA := sy.mono fun y hy => (ABG_symm h0 h1 (ε1 := ε) (ε2 := ε) j0 (by linarith) hy).1
  have yB := sy.mono fun y hy => (ABG_symm h0 h1 (ε1 := ε) (ε2 := ε) j0 (by linarith) hy).2.1
  -- the third neighbour's payoff
  obtain ⟨LG, pLG, sG, psG, NG⟩ := LG.num
  set Λ := 2 * L + LG with hΛ
  have Λ0 : 0 < Λ := by positivity
  set G0 := F ε ε Js 0 with hG0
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
