/- SR05N: four rulers, one in the middle: exact payoffs of an attack from outside, and the loss of the middle ruler near two halves. -/
import SR05M
import SR05C

open Finset

set_option linter.unusedSectionVars false

namespace SR05

open Real SR03 SR04
open SR01 hiding stk
open Set (Icc)

variable {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c : Config V} {i j k m x y z t : V} {a : Attack V} {l : List (Attack V)}
  {K : Config V → Finset V → Set (V → ℝ)} {A v w : V → ℝ} {γ X Y Z I J Q S Em Ep Eq ε : ℝ}

/-- The middle ruler of three who may attack at once or rest. -/
theorem row_exact (H : Sys M K) (hM : Nice M) (hc : Good c) (h : Row M c x y z X Y Z) (R : Al M.f X Y Z Em Ep Eq) (hl : ValidPlan M x c l)
    (hA : A ∈ Phi M (fun c' => K c' ∅) x l c) : A x ≤ Em ∧ (A x = Em → A y = Ep ∧ A z = Eq) := by
  cases l with
  | nil =>
    have e := (R.val H hM hc h (w := A) hA).1
    have := R.m1; have := R.m2
    exact ⟨by linarith, fun h' => by linarith⟩
  | cons a l =>
    obtain ⟨s0, hs0⟩ := R.ex
    obtain ⟨r1, r2, r3, r4, r5⟩ := row_mid H hM hc h hl hA
    rw [R.T, one_mul] at r3 r4 r5
    have e0 := (R.b _ hs0).1
    refine ⟨by rw [r3, ← e0]; exact hs0.2.2 _ r1 r2, fun h' => ?_⟩
    have : Bst M.f X Y Z (stk a y) := ⟨r1, r2, fun s' a1 a2 => (hs0.2.2 s' a1 a2).trans (by rw [e0, ← h', r3])⟩
    exact ⟨by rw [r4, (R.b _ this).2.1], by rw [r5, (R.b _ this).2.2]⟩

theorem row_best (H : Sys M K) (hM : Nice M) (hc : Good c) (h : Row M c x y z X Y Z) (R : Al M.f X Y Z Em Ep Eq) :
    ∃ b, ValidPlan M x c [b] ∧ ∀ A ∈ Phi M (fun c' => K c' ∅) x [b] c, A x = Em := by
  obtain ⟨s0, hs0⟩ := R.ex
  obtain ⟨b, hb, hs⟩ := row_plan hM hc h hs0.1 hs0.2.1
  exact ⟨b, hb, fun A hA => by rw [(row_mid H hM hc h hb hA).2.2.1, hs, R.T, one_mul, (R.b _ hs0).1]⟩

/-- **An outer ruler attacks the middle one**: the payoffs of all four. -/
theorem leaf_al (H : Sys M K) (hM : Nice M) (hc : Good c) (h : Fan M c j i k m J I Q S) (R : Al M.f (I + J) Q S Em Ep Eq) :
    (∃ a l, ValidPlan M i c (a :: l) ∧ ∀ A ∈ Phi M (fun c' => K c' ∅) i (a :: l) c, A i = win M.f I J * Em) ∧
    ∀ A, War M K c i A → A i = win M.f I J * Em ∧ A j = (1 - win M.f I J) * ((Em + am M.f (I + J) Q S + am M.f (I + J) S Q) / 3) ∧
      A k = win M.f I J * Ep + (1 - win M.f I J) * ((Ep + ae M.f (I + J) Q S + ah M.f (I + J) S Q) / 3) ∧
      A m = win M.f I J * Eq + (1 - win M.f I J) * ((Eq + ah M.f (I + J) Q S + ae M.f (I + J) S Q) / 3) := by
  obtain ⟨J0, I0, Q0, S0⟩ := h.pos hc
  have w0 : 0 < win M.f I J := by
    have := hM.poor.pos I I0; have := hM.poor.pos J J0; unfold win; positivity
  have gen : ∀ a l, ValidPlan M i c (a :: l) → ∀ A ∈ Phi M (fun c' => K c' ∅) i (a :: l) c, ∃ v1 v0 : V → ℝ,
      (v1 i ≤ Em ∧ v1 j = 0 ∧ (v1 i = Em → v1 k = Ep ∧ v1 m = Eq)) ∧ v0 i = 0 ∧ (3 * v0 j = Em + am M.f (I + J) Q S + am M.f (I + J) S Q ∧
        3 * v0 k = Ep + ae M.f (I + J) Q S + ah M.f (I + J) S Q ∧ 3 * v0 m = Eq + ah M.f (I + J) Q S + ae M.f (I + J) S Q) ∧
      ∀ t, A t = win M.f I J * v1 t + (1 - win M.f I J) * v0 t := by
    intro a l hl A hA
    obtain ⟨v1, v0, h1, h0, e⟩ := h.leaf_phi hl.1 hA
    have ht := (h.leaf_targets hl.1).1
    have r1 := h.leaf_win hl.1
    have r0 := h.leaf_lose hM.heir hl.1
    rw [add_comm J I] at r0
    have l1 : ValidPlan M i (after M c i a {j}) l := by have := hl.2.2; rw [ht] at this; exact this
    have g1 : Good (after M c i a {j}) := hc.after hM.heir hl.1 (by rw [ht])
    have g0 : Good (after M c i a ∅) := hc.after hM.heir hl.1 (empty_subset _)
    obtain ⟨e1, e2⟩ := row_exact H hM g1 r1 R l1 h1
    refine ⟨v1, v0, ⟨e1, H.phi_zero hM g1 l1 h1 (by rw [r1.act]; simp [h.ji, h.jk, h.jm]), e2⟩,
      H.zero hM.heir _ ∅ _ h0 (by rw [r0.act]; simp [h.ji.symm, h.ik, h.im]), R.val H hM g0 r0 h0, e⟩
  have ub : ∀ a l, ValidPlan M i c (a :: l) → ∀ A ∈ Phi M (fun c' => K c' ∅) i (a :: l) c, A i ≤ win M.f I J * Em := by
    intro a l hl A hA
    obtain ⟨v1, v0, ⟨a1, -, -⟩, b2, -, e⟩ := gen a l hl A hA
    rw [e i, b2, mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_left a1 w0.le
  have ex : ∃ a l, ValidPlan M i c (a :: l) ∧ ∀ A ∈ Phi M (fun c' => K c' ∅) i (a :: l) c, A i = win M.f I J * Em := by
    have va := allIn_valid hM hc (SR01.Nbr.symm h.ni)
    have ht := (h.leaf_targets va.1).1
    have r1 := h.leaf_win va.1
    have g1 : Good (after M c i (allIn c i j) {j}) := hc.after hM.heir va.1 (by rw [ht])
    obtain ⟨b, hb, hB⟩ := row_best H hM g1 r1 R
    refine ⟨allIn c i j, [b], ⟨va.1, va.2.1, by rw [ht]; exact hb⟩, fun A hA => ?_⟩
    obtain ⟨v1, v0, h1, h0, e⟩ := h.leaf_phi va.1 hA
    have r0 := h.leaf_lose hM.heir va.1
    rw [e i, hB v1 h1, H.zero hM.heir _ ∅ _ h0 (by rw [r0.act]; simp [h.ji.symm, h.ik, h.im]), mul_zero, add_zero]
  refine ⟨ex, fun A hw => ?_⟩
  obtain ⟨a0, l0, ha0, hb0⟩ := ex
  have eq : A i = win M.f I J * Em := by
    refine le_antisymm ?_ (hw.ge ha0 fun B hB => (hb0 B hB).ge)
    obtain ⟨⟨a, l, hl, hA⟩, -⟩ := hw
    exact ub a l hl A hA
  obtain ⟨⟨a, l, hl, hA⟩, -⟩ := hw
  obtain ⟨v1, v0, ⟨a1, a2, a3⟩, b2, ⟨b3, b4, b5⟩, e⟩ := gen a l hl A hA
  have e1 : v1 i = Em := by
    have h5 := e i
    rw [eq, b2, mul_zero, add_zero] at h5
    exact (mul_left_cancel₀ w0.ne' h5).symm
  obtain ⟨a4, a5⟩ := a3 e1
  refine ⟨eq, ?_, ?_, ?_⟩
  · rw [e j, a2, ← b3]; ring
  · rw [e k, a4, ← b4]; ring
  · rw [e m, a5, ← b5]; ring

/-! ### The middle ruler near two halves -/

section
variable (h0 : 0 < γ) (h1 : γ < 1)
include h0 h1

theorem lose_pr {B : ℝ} (hε : 0 < ε) (hB : ε ≤ B) : 1 - win (tullock γ) (B - ε) ε = ε ^ γ * pr γ B ε (ε ^ γ) := by
  rw [lose_eq h0 hε (by linarith)]; unfold pr; rw [add_comm]; ring

theorem lose_ph {B : ℝ} (hε : 0 < ε) (hB : ε ≤ B) : 1 - win (tullock γ) (B - ε) ε = ph γ (ε / B) := by
  have B0 : 0 < B := by linarith
  rw [lose_eq h0 hε (by linarith)]
  unfold ph Ph gg
  rw [show 1 - ε / B = (B - ε) / B by field_simp, div_rpow hε.le B0.le, div_rpow (by linarith) B0.le]
  have := rpow_pos_of_pos B0 γ
  field_simp; ring

theorem duel_ph {B : ℝ} (hB : 0 < B) (hB' : B < 1) : win (tullock γ) (1 - B) B = 1 - ph γ B := win_ph' h0 hB hB'

end

end SR05
