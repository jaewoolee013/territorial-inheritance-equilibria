/- SR06N: what a plan of the middle ruler against the two leaves alone leaves to the others. The heir of a lost land gains by a fixed amount. -/
import SR06I
import SR05S

open Finset

set_option linter.unusedSectionVars false

namespace SR06

open Real SR03 SR04 SR05
open SR01 hiding stk
open Set (Icc)

variable {γ : ℝ}

/-- The dust `C` next to a middle ruler who faces a half `B` as well. -/
noncomputable def iv (γ B C : ℝ) : ℝ := (lo γ C (1 - us γ B C) + ph γ C) / 2
/-- The half `B` itself. -/
noncomputable def hv (γ B C : ℝ) : ℝ := aa γ B (us γ B C) C (C ^ γ) - iv γ B C
/-- The payoff of the leaf with `Q`, when he inherits. -/
noncomputable def CkH (γ Ba Bb Q S C : ℝ) : ℝ :=
  xq γ Ba Q (Q ^ γ) * xq γ Bb S (S ^ γ) * (1 - aa γ Bb (us γ Bb C) C (C ^ γ)) + xq γ Ba Q (Q ^ γ) * (1 - xq γ Bb S (S ^ γ)) * hv γ Ba C
/-- The payoff of the leaf with `Q`, when he does not inherit. -/
noncomputable def CkN (γ Ba Q C : ℝ) : ℝ := xq γ Ba Q (Q ^ γ) * hv γ Ba C

section
variable (h0 : 0 < γ) (h1 : γ < 1)
include h0 h1

set_option maxHeartbeats 1000000 in
theorem centre_pay : ∃ r > 0, ∀ Q S I X : ℝ, 0 < Q → Q < r → 0 < S → S < r → 0 < I → I < r → ∀ {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c : Config V} {i j k m : V}
    {K : Config V → Finset V → Set (V → ℝ)} {a : Attack V} {l : List (Attack V)} {A : V → ℝ}, Sys M K → Full K → Nice M → M.f = tullock γ → Good c → total c = 1 →
    Fan M c j i k m X I Q S → ValidPlan M j c (a :: l) → A ∈ Phi M (fun c' => K c' ∅) j (a :: l) c → i ∉ a.targets → k ∈ a.targets → m ∈ a.targets → ∀ Ba Bb : ℝ, Ba = Q + stk a k → Bb = S + stk a m →
    |Ba - 1 / 2| < r → |Bb - 1 / 2| < r →
      (M.heir c j a = k → A k = CkH γ Ba Bb Q S I) ∧ (M.heir c j a = m → A k = CkN γ Ba Q I) ∧ A i ≤ ph γ I ∧
      (Ba ≤ 1 / 2 → A k ≤ xq γ Ba Q (Q ^ γ) * (1 / 2 + xq γ Bb S (S ^ γ))) := by
  obtain ⟨r1, hr1, H1⟩ := half_val h0 h1
  refine ⟨min r1 (1 / 8), by positivity, fun Q S I X hQ hQr hS hSr hI hIr V _ _ M c i j k m K a l A H F hM hf hc hT h hl hA hi hk hm Ba Bb hBa hBb da db => ?_⟩
  have m1 := min_le_left r1 (1 / 8); have m2 := min_le_right r1 (1 / 8)
  have hv' := hl.1
  have si : stk a i = 0 := by rw [stk, ite_eq_right hi]
  have sum := stk_sum hv' (h.targets hv')
  rw [sum_insert (by simp [h.ik, h.im]), sum_pair h.km, h.rj, si] at sum
  have t1 : X + I + Q + S = 1 := by rw [← hT]; exact (h.sumR hc).symm
  have T1 : Ba + Bb + I = 1 := by linarith
  obtain ⟨a1, a2⟩ := abs_lt.1 da; obtain ⟨b1', b2'⟩ := abs_lt.1 db
  have gd : ∀ {W}, W ⊆ a.targets → Good (after M c j a W) := fun hW => hc.after hM.heir hv' hW
  have tt : ∀ {W}, W ⊆ a.targets → total (after M c j a W) = 1 := fun {W} hW => by rw [← hT]; exact total_after hv' hW
  obtain ⟨v, b1, b2, b3, b4⟩ := phi_ext (l := l) hM.zero (h.targets hv') hA
  have ne : ∀ {s t : V}, s ∈ a.targets → s ≠ t → ({t} : Finset V) ≠ a.targets := fun hs hn e => hn (by rw [← e, mem_singleton] at hs; exact hs)
  have pi : win (tullock γ) (stk a i) I = 0 := by rw [← hf]; exact win_zero hM hi
  have qk : win (tullock γ) (stk a k) Q = 1 - xq γ Ba Q (Q ^ γ) := by
    rw [← lose_xq h0 h1 hQ (by linarith : Q ≤ Ba), show Ba - Q = stk a k by linarith]; ring
  have qm : win (tullock γ) (stk a m) S = 1 - xq γ Bb S (S ^ γ) := by
    rw [← lose_xq h0 h1 hS (by linarith : S ≤ Bb), show Bb - S = stk a m by linarith]; ring
  have k0 : 0 ≤ xq γ Ba Q (Q ^ γ) := by have := win_le_one (γ := γ) (stk_nonneg hv' k) hQ; linarith
  have k1 : xq γ Ba Q (Q ^ γ) ≤ 1 := by have := win_nonneg (γ := γ) (stk_nonneg hv' k) hQ.le; linarith
  have n0 : 0 ≤ xq γ Bb S (S ^ γ) := by have := win_le_one (γ := γ) (stk_nonneg hv' m) hS; linarith
  have n1 : xq γ Bb S (S ^ γ) ≤ 1 := by have := win_nonneg (γ := γ) (stk_nonneg hv' m) hS.le; linarith
  -- the rows
  have row : ∀ {W : Finset V} {x z : V} {B : ℝ}, W ⊆ a.targets → |B - 1 / 2| < r1 → Row M (after M c j a W) x i z (1 - B - I) I B → v W ∈ K (after M c j a W) ∅ →
      v W x = 1 - aa γ B (us γ B I) I (I ^ γ) ∧ v W i = iv γ B I ∧ v W z = hv γ B I ∧ v W i ≤ ph γ I ∧ (B ≤ 1 / 2 → v W z ≤ 1 / 2) := by
    intro W x z B hW hB R hK
    obtain ⟨e1, e2⟩ := H1 B I hB hI (by linarith) H hM hf (gd hW) R hK
    have s := row_sum hM.heir H F R hK
    rw [tt hW] at s
    refine ⟨e1, e2, by unfold hv iv; linarith, outer_ub h0 h1 H hM hf (gd hW) R (by ring) (by linarith) hK, fun hB' => ?_⟩
    have B0 : 0 < B := (R.pos (gd hW)).2.2
    refine (outer_ub h0 h1 H hM hf (gd hW) R.symm (by ring) hB' hK).trans ?_
    have e : ph γ (1 / 2) = 1 / 2 := by unfold ph; rw [Ph_half, SR05.half_pow]; have := kk_pos (γ := γ); field_simp
    rw [← e]; exact ph_mono h0 h1 ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ hB'
  have Rk := row (singleton_subset_iff.2 hk) (B := Bb) (x := j) (z := m) (by linarith) ((h.swap.mid_one hv' hk).cong (by linarith) (by linarith) (by linarith)) (b1 _ (singleton_subset_iff.2 hk) (ne hm h.km.symm))
  have Rm := row (singleton_subset_iff.2 hm) (B := Ba) (x := j) (z := k) (by linarith) ((h.swap'.swap.mid_one hv' hm).cong (by linarith) (by linarith) (by linarith)) (b1 _ (singleton_subset_iff.2 hm) (ne hk h.km))
  have e0 : (∅ : Finset V) ≠ a.targets := hv'.nonempty.ne_empty.symm
  have K0 := b1 ∅ (empty_subset _) e0
  have hh : M.heir c j a = k ∨ M.heir c j a = m := by
    have hh := hM.heir c j a hv'.nonempty
    have := h.targets hv' hh
    simp only [mem_insert, mem_singleton] at this
    exact this.resolve_left fun e => hi (e ▸ hh)
  have Nk : M.heir c j a = k → _ := fun hr => row (empty_subset _) (B := Bb) (x := k) (z := m) (by linarith) ((h.swap.mid_none hM.heir hv' hr).cong (by linarith) (by linarith) (by linarith)) K0
  have Nm : M.heir c j a = m → _ := fun hr => row (empty_subset _) (B := Ba) (x := m) (z := k) (by linarith) ((h.swap'.swap.mid_none hM.heir hv' hr).cong (by linarith) (by linarith) (by linarith)) K0
  have v3 : v {k, m} i = ph γ I := by
    have hW : ({k, m} : Finset V) ⊆ a.targets := insert_subset hk (singleton_subset_iff.2 hm)
    have D := (h.swap.swap'.mid_two hv' hk hm).cong (X' := 1 - I) (Y' := I) (by linarith) (by linarith)
    have val : win (tullock γ) I (1 - I) = ph γ I := win_ph hI.le
    by_cases e : ({k, m} : Finset V) = a.targets
    · have hl2 : ValidPlan M j (after M c j a {k, m}) l := by rw [e]; exact hl.2.2
      have h2' : v {k, m} ∈ Phi M (fun c' => K c' ∅) j l (after M c j a {k, m}) := by rw [e]; exact b2
      have := (duo_any H hM (gd hW) D hl2 h2').2
      rw [this, hf, val]; ring
    · have := (H.duo hM D (b1 _ hW e)).2
      rw [this, hf, val]; ring
  have dead : ∀ W : Finset V, k ∈ W → v W k = 0 := by
    intro W hi
    by_cases hW : W ⊆ a.targets
    · have ac : k ∉ (after M c j a W).active := by rw [active_win hv' hW ⟨k, hi⟩]; simp [hi]
      by_cases e : W = a.targets
      · rw [e] at ac ⊢
        exact H.phi_zero hM (gd subset_rfl) hl.2.2 b2 ac
      · exact H.zero hM.heir _ ∅ _ (b1 W hW e) ac
    · rw [b3 W hW]; simp
  have totk := b4 k
  have toti := b4 i
  rw [pz_three _ _ h.ik h.im h.km] at totk toti
  simp only [pw, h.ri, h.rk, h.rm, hf] at totk toti
  rw [pi, qk, qm] at totk toti
  rw [dead {k} (by simp), dead {i, k} (by simp), dead {k, m} (by simp), dead {i, k, m} (by simp), Rm.2.2.1] at totk
  rw [v3, Rk.2.1, Rm.2.1] at toti
  set x := xq γ Ba Q (Q ^ γ)
  set z := xq γ Bb S (S ^ γ)
  refine ⟨fun hr => ?_, fun hr => ?_, ?_, fun hB => ?_⟩
  · rw [totk, (Nk hr).1]; unfold CkH; ring
  · rw [totk, (Nm hr).2.2.1]; unfold CkN; ring
  · have l1 : v ∅ i ≤ ph γ I := by
      rcases hh with hr | hr
      · exact (Nk hr).2.2.2.1
      · exact (Nm hr).2.2.2.1
    have l2 := Rk.2.2.2.1; have l3 := Rm.2.2.2.1
    rw [Rk.2.1] at l2; rw [Rm.2.1] at l3
    have f1 := mul_le_mul_of_nonneg_left l1 (mul_nonneg k0 n0)
    have f2 := mul_le_mul_of_nonneg_left l2 (mul_nonneg (by linarith : 0 ≤ 1 - x) n0)
    have f3 := mul_le_mul_of_nonneg_left l3 (mul_nonneg k0 (by linarith : 0 ≤ 1 - z))
    rw [toti]; linarith
  · have l1 : v ∅ k ≤ 1 := by
      have := (H.box hM _ ∅ _ K0 k).2
      rwa [show sumR (after M c j a ∅) = total (after M c j a ∅) from rfl, tt (empty_subset _)] at this
    have l3 := Rm.2.2.2.2 hB
    rw [Rm.2.2.1] at l3
    have f1 := mul_le_mul_of_nonneg_left l1 (mul_nonneg k0 n0)
    have f3 := mul_le_mul_of_nonneg_left l3 (mul_nonneg k0 (by linarith : 0 ≤ 1 - z))
    have f4 : 0 ≤ x * z := mul_nonneg k0 n0
    rw [totk]; linarith

/-- Chances to lose a front against dust are about `2κ` times its strength. -/
theorem xq_ub {d : ℝ} (hd : 0 < d) : ∃ r > 0, ∀ B ε : ℝ, |B - 1 / 2| < r → 0 < ε → ε < r → 0 < xq γ B ε (ε ^ γ) ∧ xq γ B ε (ε ^ γ) ≤ (2 * kk γ + d) * ε ^ γ := by
  have cd : ContinuousAt (fun p : ℝ × ℝ × ℝ => pr γ (1 / 2 + p.1) p.2.1 p.2.2) 0 := by
    have c1 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ => 1 / 2 + p.1) 0 := by fun_prop
    have c2 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ => p.2.1) 0 := by fun_prop
    have c3 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ => p.2.2) 0 := by fun_prop
    exact (pr_cd c1 c2 c3 (by simp) (by simp)).continuousAt
  have e : pr γ (1 / 2 + 0) 0 0 = 2 * kk γ := by
    unfold pr kk
    rw [add_zero, sub_zero, zero_add, one_div, ← inv_rpow (by norm_num), rpow_sub_one (by norm_num)]; norm_num; ring
  have ev := cd.eventually_lt continuousAt_const (by change pr γ (1 / 2 + 0) 0 0 < 2 * kk γ + d; rw [e]; linarith)
  obtain ⟨r1, hr1, H⟩ := Metric.eventually_nhds_iff.1 ev
  obtain ⟨r2, hr2, D⟩ := dust_small h0 h1 hr1
  refine ⟨min (min r1 r2) (1 / 4), by positivity, fun B ε hB a1 a2 => ?_⟩
  have m1 := (min_le_left (min r1 r2) (1 / 4)).trans (min_le_left _ _); have m2 := (min_le_left (min r1 r2) (1 / 4)).trans (min_le_right _ _); have m3 := min_le_right (min r1 r2) (1 / 4)
  have e0 := rpow_pos_of_pos a1 γ
  have := H (y := (B - 1 / 2, ε, ε ^ γ)) (by
    rw [dist_eq_norm, sub_zero]
    simp only [Prod.norm_def, Real.norm_eq_abs, max_lt_iff]
    exact ⟨by linarith, by rw [abs_of_pos a1]; linarith, by rw [abs_of_pos e0]; exact (D ε a1 (by linarith)).1⟩)
  simp only [show 1 / 2 + (B - 1 / 2) = B by ring] at this
  obtain ⟨b1, b2⟩ := abs_lt.1 hB
  have p : 0 < pr γ B ε (ε ^ γ) := by have := rpow_pos_of_pos (by linarith : 0 < B - ε) γ; unfold pr; positivity
  unfold xq
  exact ⟨by positivity, by have := mul_le_mul_of_nonneg_left this.le e0.le; linarith⟩

end

end SR06
