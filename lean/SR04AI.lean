/- SR04AI: attacks that are really chosen, bounds for all states of a round, and the attack of an outer ruler. -/
import SR04AF

open Finset

namespace SR04

open SR01 SR03

variable {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c : Config V} {i j k m r t x y z : V} {P W R : Finset V} {a : Attack V}
  {l : List (Attack V)} {K : Config V → Finset V → Set (V → ℝ)} {v A D : V → ℝ} {C : Set (V → ℝ)} {J I Q S X Y Z T b : ℝ}

/-- `A` are payoffs of an attack plan of `r` that is not worse for him than any other attack. -/
def War (M : Model V) (K : Config V → Finset V → Set (V → ℝ)) (c : Config V) (r : V) (A : V → ℝ) : Prop :=
  (∃ a l, ValidPlan M r c (a :: l) ∧ A ∈ Phi M (fun c' => K c' ∅) r (a :: l) c) ∧
    ∀ a l, ValidPlan M r c (a :: l) → ∃ B ∈ Phi M (fun c' => K c' ∅) r (a :: l) c, B r ≤ A r

theorem War.ge (h : War M K c r A) (ha : ValidPlan M r c (a :: l)) (hb : ∀ B ∈ Phi M (fun c' => K c' ∅) r (a :: l) c, T ≤ B r) : T ≤ A r := by
  obtain ⟨B, h1, h2⟩ := h.2 a l ha; exact (hb B h1).trans h2

/-- Bounds after peace and after every optimal attack are bounds for the answer. -/
theorem Ask.hull (h : Ask M (fun c' => K c' ∅) C r c D) (hw : ∀ w ∈ C, w t ≤ b) (hA : ∀ A, War M K c r A → A t ≤ b) : D t ≤ b := by
  obtain ⟨A, a1, a2, a3, a4, a5⟩ := h
  have ph : ∀ a l, ValidPlan M r c (a :: l) → A (a :: l) ∈ Phi M (fun c' => K c' ∅) r (a :: l) c := fun a l hl =>
    ((att_iff.1 (a1 _ hl)).resolve_left (by simp)).2
  refine a4 t b fun l hl e => ?_
  rcases l with _ | ⟨a, l⟩
  · exact hw _ ((a1 [] trivial).1 rfl)
  · exact hA _ ⟨⟨a, l, hl, ph a l hl⟩, fun a' l' hl' => ⟨_, ph a' l' hl', by rw [e]; exact a2 _ hl'⟩⟩

/-- If waiting is worse than some attack, the answer is a mixture of optimal attacks. -/
theorem Ask.war (h : Ask M (fun c' => K c' ∅) C r c D) (hw : ∀ w ∈ C, w r < T)
    (ha : ∃ a l, ValidPlan M r c (a :: l) ∧ ∀ A ∈ Phi M (fun c' => K c' ∅) r (a :: l) c, T ≤ A r) :
    (∀ t b, (∀ A, War M K c r A → A t ≤ b) → D t ≤ b) ∧ (∀ t b, (∀ A, War M K c r A → b ≤ A t) → b ≤ D t) ∧
      ∃ A, War M K c r A ∧ A r = D r := by
  obtain ⟨b1, b2, ⟨a, l, hl, A, hA, e⟩, b4, b5⟩ := Ask.attack h hw ha
  have wr : ∀ a l, ValidPlan M r c (a :: l) → ∀ A ∈ Phi M (fun c' => K c' ∅) r (a :: l) c, A r = D r → War M K c r A := by
    intro a l hl A hA e
    refine ⟨⟨a, l, hl, hA⟩, fun a' l' hl' => ?_⟩
    obtain ⟨B, h1, h2⟩ := b2 a' l' hl'
    exact ⟨B, h1, by rw [e]; exact h2⟩
  exact ⟨fun t b h => b4 t b fun a l hl A hA e => h A (wr a l hl A hA e), fun t b h => b5 t b fun a l hl A hA e => h A (wr a l hl A hA e),
    A, wr a l hl A hA e, e⟩

/-- A bound for the resources of `t` and for every optimal attack of the rulers outside `R` holds as long as only rulers in `R` have waited or more. -/
theorem Sys.bound (H : Sys M K) (h0 : c.res t ≤ b) (hA : ∀ r ∈ c.active, r ∉ R → ∀ A, War M K c r A → A t ≤ b) :
    ∀ P, R ⊆ P → ∀ w ∈ K c P, w t ≤ b := by
  refine round_ind c fun P ih hR w hw => ?_
  by_cases hd : c.active \ P = ∅
  · rw [H.done _ _ _ hw hd]; exact h0
  obtain ⟨D, h1, h2⟩ := H.step c P w hw hd
  refine avg_le (ne_empty_iff_nonempty.1 hd) (h1 t) fun r hr => ?_
  obtain ⟨hr1, hr2⟩ := mem_sdiff.1 hr
  exact Ask.hull (h2 r hr) (ih r hr1 hr2 (hR.trans (subset_insert _ _))) (hA r hr1 fun e => hr2 (hR e))

/-! ### Payoffs of plans -/

theorem Sys.phi_box (H : Sys M K) (hM : Nice M) (hc : Good c) (hl : ValidPlan M r c l) (hA : A ∈ Phi M (fun c' => K c' ∅) r l c) (t : V) :
    0 ≤ A t ∧ A t ≤ sumR c :=
  SR03.phi_box hM l c (fun c' _ _ w hw j => H.box hM c' ∅ w hw j) (fun _ w hw j => H.box hM c ∅ w hw j) hc hl _ hA t

theorem Sys.phi_zero (H : Sys M K) (hM : Nice M) (hc : Good c) (hl : ValidPlan M r c l) (hA : A ∈ Phi M (fun c' => K c' ∅) r l c) (ht : t ∉ c.active) :
    A t = 0 :=
  SR04.phi_zero hM.heir l c (fun c' _ _ w hw h => H.zero hM.heir c' ∅ w hw h) (fun _ w hw h => H.zero hM.heir c ∅ w hw h) hc hl _ hA ht

theorem Fan.cong {J' I' Q' S S' : ℝ} (h : Fan M c j i k m J I Q S) (h1 : J = J') (h2 : I = I') (h3 : Q = Q') (h4 : S = S') : Fan M c j i k m J' I' Q' S' := by
  subst h1; subst h2; subst h3; subst h4; exact h

end SR04
