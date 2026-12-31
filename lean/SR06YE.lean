/- SR06YE: the star near the tie with two different leaves: the dust ruler between two halves, and what a plan of the middle ruler leaves to the others. -/
import SR06YB
import SR06Q
import SR05S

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

set_option maxHeartbeats 1000000 in
/-- The dust ruler attacks, two nearly equal halves wait. -/
theorem mid_near : ∃ r0 > 0, ∀ C0 : ℝ, 0 < C0 → C0 < r0 → ∃ ζ > 0, ∀ C y : ℝ, |C - C0| < ζ → |y| < ζ → 0 < C ∧ C < 1 / 4 ∧ |y| < 1 / 4 ∧
    Cl (tullock γ) C (1 / 2 - C / 2 + y) (1 / 2 - C / 2 - y) (EmV γ (1 / 2 - C / 2 + y) (1 / 2 - C / 2 - y)) (lo γ (1 / 2 - C / 2 + y) (us γ (1 / 2 - C / 2 + y) (1 / 2 - C / 2 - y)))
      (lo γ (1 / 2 - C / 2 - y) (1 - us γ (1 / 2 - C / 2 + y) (1 / 2 - C / 2 - y))) := by
  obtain ⟨r, hr, H⟩ := mid_Cl h0 h1
  refine ⟨min r (1 / 8), by positivity, fun C0 hC hCr => ?_⟩
  have m1 := min_le_left r (1 / 8); have m2 := min_le_right r (1 / 8)
  obtain ⟨⟨-, -, -, i1, -⟩, i0, i2, -⟩ := H C0 hC (by linarith)
  have B : (1 - C0) / 2 = 1 / 2 - C0 / 2 := by ring
  rw [B] at i1 i2
  have ch := cut_half h0 h1 hC (by linarith)
  have uh := us_half h0 h1 (B := (1 - C0) / 2) (by linarith) (by linarith)
  rw [B] at ch uh
  set p : ℝ × ℝ := (C0, 0) with hp
  have cC : SD (fun q : ℝ × ℝ => q.1) p := .of_cd (by fun_prop)
  have cA : SD (fun q : ℝ × ℝ => 1 / 2 - q.1 / 2 + q.2) p := .of_cd (by fun_prop)
  have cB : SD (fun q : ℝ × ℝ => 1 / 2 - q.1 / 2 - q.2) p := .of_cd (by fun_prop)
  have lC : LL (fun q : ℝ × ℝ => q.1) p := .of_cd (by fun_prop)
  have lA : LL (fun q : ℝ × ℝ => 1 / 2 - q.1 / 2 + q.2) p := .of_cd (by fun_prop)
  have lB : LL (fun q : ℝ × ℝ => 1 / 2 - q.1 / 2 - q.2) p := .of_cd (by fun_prop)
  have vA : 1 / 2 - p.1 / 2 + p.2 = 1 / 2 - C0 / 2 := by simp [hp]
  have vB : 1 / 2 - p.1 / 2 - p.2 = 1 / 2 - C0 / 2 := by simp [hp]
  have pA : 1 / 4 < 1 / 2 - p.1 / 2 + p.2 := by rw [vA]; linarith
  have pB : 1 / 4 < 1 / 2 - p.1 / 2 - p.2 := by rw [vB]; linarith
  have pS : (1 / 2 - p.1 / 2 + p.2) + (1 / 2 - p.1 / 2 - p.2) < 1 := by rw [vA, vB]; linarith
  have u := SD.us h0 h1 cA cB pA (by linarith) pS
  have vu : us γ (1 / 2 - p.1 / 2 + p.2) (1 / 2 - p.1 / 2 - p.2) = 1 / 2 := by rw [vA, vB]; exact uh
  have em := (SD.EmV h0 h1 cA cB pA (by linarith) pS).cont
  have ep := (SD.lo h0 h1 cA u (by linarith) (by rw [vu, vA]; linarith) (by rw [vu]; norm_num)).cont
  have eq := (SD.lo h0 h1 cB ((SD.const 1).sub u) (by linarith) (by rw [vu, vB]; linarith) (by rw [vu]; norm_num)).cont
  have a1 := (LL.am h0 h1 lC lA lB hC (by linarith) (by linarith)).cont
  have a2 := (LL.am h0 h1 lC lB lA hC (by linarith) (by linarith)).cont
  have a3 := (LL.ae h0 h1 lC lA lB hC (by linarith) (by linarith)).cont
  have a4 := (LL.ae h0 h1 lC lB lA hC (by linarith) (by linarith)).cont
  have vm : EmV γ (1 / 2 - p.1 / 2 + p.2) (1 / 2 - p.1 / 2 - p.2) = ph γ C0 := by rw [vA, vB]; unfold EmV; rw [uh, ch.1]; ring
  have vp : lo γ (1 / 2 - p.1 / 2 + p.2) (us γ (1 / 2 - p.1 / 2 + p.2) (1 / 2 - p.1 / 2 - p.2)) = (1 - ph γ C0) / 2 := by rw [vu, vA]; exact ch.2
  have vq : lo γ (1 / 2 - p.1 / 2 - p.2) (1 - us γ (1 / 2 - p.1 / 2 + p.2) (1 / 2 - p.1 / 2 - p.2)) = (1 - ph γ C0) / 2 := by rw [vu, vB, show (1:ℝ) - 1 / 2 = 1 / 2 by norm_num]; exact ch.2
  have e1 := a1.eventually_lt em (by rw [vm, vA, vB]; exact i1)
  have e2 := a2.eventually_lt em (by rw [vm, vA, vB]; exact i1)
  have e3 := a3.eventually_lt ep (by rw [vp, vA, vB]; exact i2)
  have e4 := a4.eventually_lt eq (by rw [vq, vA, vB]; exact i2)
  have e0 := cC.cont.eventually_lt em (by rw [vm]; exact i0)
  obtain ⟨ζ, hζ, E⟩ := Metric.eventually_nhds_iff.1 (e0.and (e1.and (e2.and (e3.and e4))))
  refine ⟨min ζ (C0 / 2), by positivity, fun C y hC' hy => ?_⟩
  have k1 := min_le_left ζ (C0 / 2); have k2 := min_le_right ζ (C0 / 2)
  obtain ⟨c1, c2⟩ := abs_lt.1 hC'; obtain ⟨y1, y2⟩ := abs_lt.1 hy
  obtain ⟨f0, f1, f2, f3, f4⟩ := E (y := (C, y)) (by rw [dist_eq_norm, hp, Prod.mk_sub_mk, Prod.norm_def, sub_zero]; exact max_lt (hC'.trans_le k1) (hy.trans_le k1))
  dsimp only at f0 f1 f2 f3 f4
  obtain ⟨ex, b⟩ := us_row h0 h1 (X := C) (Y := 1 / 2 - C / 2 + y) (Z := 1 / 2 - C / 2 - y) (by linarith) (by linarith) (by linarith) (by ring)
  exact ⟨by linarith, by linarith, by linarith, ⟨⟨by ring, ex, b, f1, f2⟩, f0, f3, f4⟩⟩

set_option maxHeartbeats 1000000 in
/-- What a beaten front leaves to `k`. -/
theorem centre_k2 {ε1 ε2 I X : ℝ} (hε : 0 < ε1) (hε2 : 0 < ε2) (hI : 0 < I) {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c : Config V} {i j k m : V}
    {K : Config V → Finset V → Set (V → ℝ)} {a : Attack V} {l : List (Attack V)} {A : V → ℝ} (H : Sys M K) (hM : Nice M) (hf : M.f = tullock γ) (hc : Good c) (hT : total c = 1)
    (h : Fan M c j i k m X I ε1 ε2) (hl : ValidPlan M j c (a :: l)) (hA : A ∈ Phi M (fun c' => K c' ∅) j (a :: l) c) (hk : k ∈ a.targets) (hm : m ∈ a.targets)
    (hB : ε1 + stk a k ≤ 1 / 2) :
    A k ≤ (1 - win (tullock γ) (stk a k) ε1) * (ph γ (ε1 + stk a k) + (1 - win (tullock γ) (stk a m) ε2)) := by
  have hv := hl.1
  have zi := stk_nonneg hv i; have zk := stk_nonneg hv k; have zm := stk_nonneg hv m
  have sum := stk_sum hv (h.targets hv)
  rw [sum_insert (by simp [h.ik, h.im]), sum_pair h.km, h.rj] at sum
  have t1 : X + I + ε1 + ε2 = 1 := by rw [← hT]; exact (h.sumR hc).symm
  have gd : ∀ {W}, W ⊆ a.targets → Good (after M c j a W) := fun hW => hc.after hM.heir hv hW
  have tt : ∀ {W}, W ⊆ a.targets → sumR (after M c j a W) = 1 := fun {W} hW => by
    have : total (after M c j a W) = 1 := by rw [← hT]; exact total_after hv hW
    exact this
  obtain ⟨v, b1, b2, b3, b4⟩ := phi_ext (l := l) hM.zero (h.targets hv) hA
  have tot := b4 k
  rw [pz_three _ _ h.ik h.im h.km] at tot
  simp only [pw, h.ri, h.rk, h.rm, hf] at tot
  have ne : ∀ {W : Finset V}, k ∉ W → W ≠ a.targets := fun hn e => hn (by rw [e]; exact hk)
  have dead : ∀ W : Finset V, k ∈ W → v W k = 0 := by
    intro W hi
    by_cases hW : W ⊆ a.targets
    · have ac : k ∉ (after M c j a W).active := by rw [active_win hv hW ⟨k, hi⟩]; simp [hi]
      by_cases e : W = a.targets
      · rw [e] at ac ⊢
        exact H.phi_zero hM (gd subset_rfl) hl.2.2 b2 ac
      · exact H.zero hM.heir _ ∅ _ (b1 W hW e) ac
    · rw [b3 W hW]; simp
  have B0 : 0 < ε1 + stk a k := by linarith
  have pB : 0 ≤ ph γ (ε1 + stk a k) := (ph_mem h0 h1 ⟨B0.le, by linarith⟩).1
  have v1 : v {i} k ≤ ph γ (ε1 + stk a k) := by
    by_cases hi : i ∈ a.targets
    · exact outer_ub h0 h1 H hM hf (gd (singleton_subset_iff.2 hi)) (h.mid_one hv hi) (by linarith) hB (b1 _ (singleton_subset_iff.2 hi) (ne (by simp [h.ik.symm])))
    · rw [b3 _ (by simpa using hi)]; exact pB
  have v2 : v {m} k ≤ ph γ (ε1 + stk a k) :=
    outer_ub h0 h1 H hM hf (gd (singleton_subset_iff.2 hm)) (h.swap'.swap.mid_one hv hm).symm (by linarith) hB (b1 _ (singleton_subset_iff.2 hm) (ne (by simp [h.km])))
  have v3 : v {i, m} k ≤ ph γ (ε1 + stk a k) := by
    by_cases hi : i ∈ a.targets
    · have hW : ({i, m} : Finset V) ⊆ a.targets := insert_subset hi (singleton_subset_iff.2 hm)
      have D := (h.swap'.mid_two hv hi hm).cong (X' := 1 - (ε1 + stk a k)) (Y' := ε1 + stk a k) (by linarith) rfl
      have := (H.duo hM D (b1 _ hW (ne (by simp [h.ik.symm, h.km])))).2
      rw [this, hf, win_ph B0.le]
      exact le_of_eq (by unfold ph; ring)
    · rw [b3 _ (fun e => hi (e (by simp)))]; exact pB
  have v0 : v ∅ k ≤ 1 := by rw [← tt (empty_subset a.targets)]; exact (H.box hM _ ∅ _ (b1 ∅ (empty_subset _) (ne (by simp))) k).2
  have d1 := dead {k} (by simp); have d2 := dead {i, k} (by simp); have d3 := dead {k, m} (by simp); have d4 := dead {i, k, m} (by simp)
  rw [d1, d2, d3, d4] at tot
  have p0 := win_nonneg (γ := γ) zi hI.le; have p1 := win_le_one (γ := γ) zi hI
  have q0 := win_nonneg (γ := γ) zk hε.le; have q1 := win_le_one (γ := γ) zk hε
  have r0 := win_nonneg (γ := γ) zm hε2.le; have r1 := win_le_one (γ := γ) zm hε2
  set p := win (tullock γ) (stk a i) I
  set q := win (tullock γ) (stk a k) ε1
  set r := win (tullock γ) (stk a m) ε2
  set φ := ph γ (ε1 + stk a k)
  have e0 : 0 ≤ 1 - p := by linarith
  have e1 : 0 ≤ 1 - q := by linarith
  have e2 : 0 ≤ 1 - r := by linarith
  have a1 := mul_le_mul_of_nonneg_left v1 (mul_nonneg (mul_nonneg p0 e1) e2)
  have a2 := mul_le_mul_of_nonneg_left v2 (mul_nonneg (mul_nonneg e0 e1) r0)
  have a3 := mul_le_mul_of_nonneg_left v3 (mul_nonneg (mul_nonneg p0 e1) r0)
  have a4 := mul_le_mul_of_nonneg_left v0 (mul_nonneg (mul_nonneg e0 e1) e2)
  have a5 : (1 - p) * (1 - q) * (1 - r) ≤ (1 - q) * (1 - r) := by
    have := mul_le_of_le_one_left (mul_nonneg e1 e2) (by linarith : 1 - p ≤ 1); linarith
  have a6 : 0 ≤ (1 - p) * (1 - q) * (1 - r) * φ := by positivity
  rw [tot]
  have : (1 - q) * φ = p * (1 - q) * (1 - r) * φ + (1 - p) * (1 - q) * r * φ + p * (1 - q) * r * φ + (1 - p) * (1 - q) * (1 - r) * φ := by ring
  linarith

/-- The third neighbour's payoff when he does not inherit; `B` is one of the two halves. -/
noncomputable def Hf (γ ε1 ε2 C y B : ℝ) : ℝ :=
  Gf γ ε1 ε2 C y - xq γ (1 / 2 - C / 2 + y) ε1 (ε1 ^ γ) * xq γ (1 / 2 - C / 2 - y) ε2 (ε2 ^ γ) * (EmV γ (1 / 2 - C / 2 + y) (1 / 2 - C / 2 - y) - iv γ B C)

set_option maxHeartbeats 1000000 in
/-- **The third neighbour's payoff.** -/
theorem centre_i3 : ∃ r > 0, ∀ ε1 ε2 I X : ℝ, 0 < ε1 → ε1 < r → 0 < ε2 → ε2 < r → 0 < I → ∀ {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c : Config V} {i j k m : V}
    {K : Config V → Finset V → Set (V → ℝ)} {a : Attack V} {l : List (Attack V)} {A : V → ℝ}, Sys M K → Nice M → M.f = tullock γ → Good c → total c = 1 →
    Fan M c j i k m X I ε1 ε2 → ValidPlan M j c (a :: l) → A ∈ Phi M (fun c' => K c' ∅) j (a :: l) c → ∀ C y : ℝ, C = I + stk a i → ε1 + stk a k = 1 / 2 - C / 2 + y → ε2 + stk a m = 1 / 2 - C / 2 - y →
    C < r → |y| < r → Cl (tullock γ) C (1 / 2 - C / 2 + y) (1 / 2 - C / 2 - y) (EmV γ (1 / 2 - C / 2 + y) (1 / 2 - C / 2 - y)) (lo γ (1 / 2 - C / 2 + y) (us γ (1 / 2 - C / 2 + y) (1 / 2 - C / 2 - y)))
      (lo γ (1 / 2 - C / 2 - y) (1 - us γ (1 / 2 - C / 2 + y) (1 / 2 - C / 2 - y))) →
    (i ∉ a.targets → A i = Hf γ ε1 ε2 C y (1 / 2 - C / 2 + y) ∨ A i = Hf γ ε1 ε2 C y (1 / 2 - C / 2 - y)) ∧
    (i ∈ a.targets → (M.heir c j a = i → A i = (1 - win (tullock γ) (stk a i) I) * Gf γ ε1 ε2 C y) ∧
      ∃ B, (B = EmV γ (1 / 2 - C / 2 + y) (1 / 2 - C / 2 - y) ∨ B = iv γ (1 / 2 - C / 2 + y) C ∨ B = iv γ (1 / 2 - C / 2 - y) C) ∧
        A i = (1 - win (tullock γ) (stk a i) I) * (Gf γ ε1 ε2 C y - xq γ (1 / 2 - C / 2 + y) ε1 (ε1 ^ γ) * xq γ (1 / 2 - C / 2 - y) ε2 (ε2 ^ γ) * (EmV γ (1 / 2 - C / 2 + y) (1 / 2 - C / 2 - y) - B))) := by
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
    refine ⟨fun hr => ?_, ?_⟩
    · rw [gen _ (v0i hr), sub_self, mul_zero, sub_zero]
    · rcases hh' with hr | hr | hr
      · exact ⟨_, Or.inl rfl, gen _ (v0i hr)⟩
      · exact ⟨_, Or.inr (Or.inr rfl), gen _ (v0k hr)⟩
      · exact ⟨_, Or.inr (Or.inl rfl), gen _ (v0m hr)⟩

end

end SR06
