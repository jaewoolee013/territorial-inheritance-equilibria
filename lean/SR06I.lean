/- SR06I: four rulers, one in the middle, two leaves with different armies: the exact payoff near two halves. -/
import SR06HA

open Finset

set_option linter.unusedSectionVars false

namespace SR06

open Real SR03 SR04 SR05
open SR01 hiding stk
open Set (Icc)

variable {γ B C X Y Z ε : ℝ}

theorem centre_id2 (Ba ua Bb ub ε1 e1 ε2 e2 C τ T W : ℝ) :
    G3 T (1 - xq γ Ba ε1 e1) (1 - xq γ Bb ε2 e2) W (1 - aa γ Bb ub C τ) (1 - aa γ Ba ua C τ) (1 - fC γ Bb (Bb ^ γ)) (1 - fC γ Ba (Ba ^ γ)) (1 - fC γ C τ) =
      1 - ((1 - T) * (fC γ C τ + FF γ Ba ua Bb ub ε1 e1 ε2 e2 C τ) + T * (xq γ Ba ε1 e1 * fC γ Ba (Ba ^ γ) + xq γ Bb ε2 e2 * fC γ Bb (Bb ^ γ) -
        xq γ Ba ε1 e1 * xq γ Bb ε2 e2 * (fC γ Ba (Ba ^ γ) + fC γ Bb (Bb ^ γ)) + xq γ Ba ε1 e1 * xq γ Bb ε2 e2 * (1 - W))) := by
  unfold G3 FF; ring

/-- The loss when the third neighbour is beaten. -/
noncomputable def N1 (γ Ba Bb x z W : ℝ) : ℝ := x * ph γ Ba + z * ph γ Bb - x * z * (ph γ Ba + ph γ Bb) + x * z * (1 - W)

section
variable (h0 : 0 < γ) (h1 : γ < 1)
include h0 h1

theorem lose_xq {B : ℝ} (hε : 0 < ε) (hB : ε ≤ B) : 1 - win (tullock γ) (B - ε) ε = xq γ B ε (ε ^ γ) := lose_pr h0 h1 hε hB

/-- The payoff of the middle ruler for a plan near two halves. -/
theorem centre_val2 : ∃ r > 0, ∀ ε1 ε2 I X : ℝ, 0 < ε1 → ε1 < r → 0 < ε2 → ε2 < r → 0 < I → ∀ {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c : Config V} {i j k m : V}
    {K : Config V → Finset V → Set (V → ℝ)} {a : Attack V} {l : List (Attack V)} {A : V → ℝ}, Sys M K → Nice M → M.f = tullock γ → Good c → total c = 1 →
    Fan M c j i k m X I ε1 ε2 → ValidPlan M j c (a :: l) → A ∈ Phi M (fun c' => K c' ∅) j (a :: l) c → ∀ Ba Bb C : ℝ, Ba = ε1 + stk a k → Bb = ε2 + stk a m → C = I + stk a i →
    |Ba - 1 / 2| < r → |Bb - 1 / 2| < r → C < r → Ba + Bb + C = 1 ∧ k ∈ a.targets ∧ m ∈ a.targets ∧
    ∃ W, (i ∈ a.targets → ∃ v ∈ K (after M c j a {i}) ∅, W = v j) ∧
      A j = 1 - ((1 - win (tullock γ) (stk a i) I) * (fC γ C (C ^ γ) + FF γ Ba (us γ Ba C) Bb (us γ Bb C) ε1 (ε1 ^ γ) ε2 (ε2 ^ γ) C (C ^ γ)) +
        win (tullock γ) (stk a i) I * N1 γ Ba Bb (xq γ Ba ε1 (ε1 ^ γ)) (xq γ Bb ε2 (ε2 ^ γ)) W) := by
  obtain ⟨r, hr, HV⟩ := half_val h0 h1
  refine ⟨min r (1 / 8), by positivity, fun ε1 ε2 I X hε hεr hε2 hεr2 hI V _ _ M c i j k m K a l A H hM hf hc hT h hl hA Ba Bb C hBa hBb hC da db dC => ?_⟩
  have m1 := min_le_left r (1 / 8); have m2 := min_le_right r (1 / 8)
  have hv := hl.1
  have z1 := stk_nonneg hv i
  have sum := stk_sum hv (h.targets hv)
  rw [sum_insert (by simp [h.ik, h.im]), sum_pair h.km, h.rj] at sum
  have t1 : X + I + ε1 + ε2 = 1 := by rw [← hT]; exact (h.sumR hc).symm
  obtain ⟨a1, a2⟩ := abs_lt.1 da; obtain ⟨b1, b2⟩ := abs_lt.1 db
  have C0 : 0 < C := by linarith
  have T1 : Ba + Bb + C = 1 := by linarith
  have mem : ∀ {t}, 0 < stk a t → t ∈ a.targets := fun {t} ht => by
    by_contra hn; rw [stk, ite_eq_right hn] at ht; exact lt_irrefl _ ht
  have hk : k ∈ a.targets := mem (by linarith)
  have hm : m ∈ a.targets := mem (by linarith)
  obtain ⟨w1, w2, w3, q1, q2, q3, e⟩ := fanG H hM hc hT h hl hA
  have ne : ∀ {s t : V}, s ∈ a.targets → s ≠ t → a.targets ≠ {t} := fun hs hn e => hn (by rw [e, mem_singleton] at hs; exact hs)
  have r2 : w2 = 1 - aa γ Bb (us γ Bb C) C (C ^ γ) := by
    rcases q2 hk with ⟨-, v, hv', e'⟩ | ⟨e', -⟩
    · rw [e']
      have g := hc.after hM.heir hv (singleton_subset_iff.2 hk)
      exact (HV Bb C (by linarith) C0 (by linarith) H hM hf g ((h.swap.mid_one hv hk).cong (by linarith) (by linarith) (by linarith)) hv').1
    · exact absurd e' (ne hm h.km.symm)
  have r3 : w3 = 1 - aa γ Ba (us γ Ba C) C (C ^ γ) := by
    rcases q3 hm with ⟨-, v, hv', e'⟩ | ⟨e', -⟩
    · rw [e']
      have g := hc.after hM.heir hv (singleton_subset_iff.2 hm)
      exact (HV Ba C (by linarith) C0 (by linarith) H hM hf g ((h.swap'.swap.mid_one hv hm).cong (by linarith) (by linarith) (by linarith)) hv').1
    · exact absurd e' (ne hk h.km)
  refine ⟨T1, hk, hm, w1, fun hi => ?_, ?_⟩
  · rcases q1 hi with ⟨-, h⟩ | ⟨e', -⟩
    · exact h
    · exact absurd e' (ne hk h.ik.symm)
  · have ka : win (tullock γ) (stk a k) ε1 = 1 - xq γ Ba ε1 (ε1 ^ γ) := by
      rw [← lose_xq h0 h1 hε (by linarith : ε1 ≤ Ba), show Ba - ε1 = stk a k by linarith]; ring
    have kb : win (tullock γ) (stk a m) ε2 = 1 - xq γ Bb ε2 (ε2 ^ γ) := by
      rw [← lose_xq h0 h1 hε2 (by linarith : ε2 ≤ Bb), show Bb - ε2 = stk a m by linarith]; ring
    rw [e, hf, ← hBa, ← hBb, ← hC, r2, r3, ka, kb, duel_ph h0 h1 C0 (by linarith), duel_ph h0 h1 (by linarith : 0 < Ba) (by linarith), duel_ph h0 h1 (by linarith : 0 < Bb) (by linarith)]
    unfold N1
    simp only [← fC_self]
    exact centre_id2 _ _ _ _ _ _ _ _ _ _ _ _

end

end SR06
