/- SR04Y: three rulers in a row, continued: the middle ruler attacks with a best division and the outer rulers wait. -/
import SR04X

open Finset

namespace SR04

open SR01 SR03

variable {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c : Config V} {i j x y z b : V} {P W S : Finset V} {a : Attack V}
  {l : List (Attack V)} {K : Config V → Finset V → Set (V → ℝ)} {v A D : V → ℝ} {X Y Z T s : ℝ} {f : ℝ → ℝ} {C : Set (V → ℝ)}

/-- A best division for the middle ruler. -/
def Bst (f : ℝ → ℝ) (X Y Z s : ℝ) : Prop := 0 ≤ s ∧ s ≤ X ∧ ∀ s', 0 ≤ s' → s' ≤ X → GG f X Y Z s' ≤ GG f X Y Z s

theorem win_contOn (hp : ∀ x, 0 < x → 0 < f x) (h0 : f 0 = 0) (hc : ContinuousOn f (Set.Ici 0)) {S : Set ℝ} {g h : ℝ → ℝ}
    (hg : ContinuousOn g S) (hh : ContinuousOn h S) (g0 : ∀ s ∈ S, 0 ≤ g s) (hh0 : ∀ s ∈ S, 0 < h s) :
    ContinuousOn (fun s => win f (g s) (h s)) S := by
  have c1 : ContinuousOn (fun s => f (g s)) S := hc.comp hg g0
  have c2 : ContinuousOn (fun s => f (h s)) S := hc.comp hh fun s hs => (hh0 s hs).le
  refine c1.div (c1.add c2) fun s hs => ?_
  have h1 := hp _ (hh0 s hs)
  have h2 : 0 ≤ f (g s) := by
    rcases (g0 s hs).eq_or_lt with e | e
    · rw [← e, h0]
    · exact (hp _ e).le
  positivity

theorem best_exists (hp : ∀ x, 0 < x → 0 < f x) (h0 : f 0 = 0) (hc : ContinuousOn f (Set.Ici 0)) (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) :
    ∃ s, Bst f X Y Z s := by
  have co : ContinuousOn (GG f X Y Z) (Set.Icc 0 X) := by
    have i1 : ContinuousOn (fun s : ℝ => s) (Set.Icc 0 X) := continuousOn_id
    have i2 : ContinuousOn (fun s : ℝ => X - s) (Set.Icc 0 X) := (continuous_const.sub continuous_id).continuousOn
    have w1 := win_contOn hp h0 hc i1 (continuousOn_const (c := Y)) (fun s hs => hs.1) fun _ _ => hY
    have w2 := win_contOn hp h0 hc i2 (continuousOn_const (c := Z)) (fun s hs => sub_nonneg.2 hs.2) fun _ _ => hZ
    have w3 := win_contOn hp h0 hc (i1.add (continuousOn_const (c := Y))) (i2.add (continuousOn_const (c := Z)))
      (fun s hs => by have := hs.1; show 0 ≤ s + Y; linarith) fun s hs => by have := hs.2; show 0 < X - s + Z; linarith
    exact (w1.mul w3).add (w2.mul (continuousOn_const.sub w3))
  obtain ⟨s, hs, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hX.le⟩ co
  exact ⟨s, hs.1, hs.2, fun s' h1 h2 => hm ⟨h1, h2⟩⟩

/-! ### Asked rulers -/

/-- If every attack is worse than waiting, then the ruler waits. -/
theorem Ask.wait (h : Ask M (fun c' => K c' ∅) C i c D)
    (hw : ∀ a l, ValidPlan M i c (a :: l) → ∀ A ∈ Phi M (fun c' => K c' ∅) i (a :: l) c, ∀ w ∈ C, A i < w i) : D ∈ C := by
  obtain ⟨A, a1, a2, a3, a4, a5⟩ := h
  have w0 : A [] ∈ C := (a1 [] trivial).1 rfl
  have only : ∀ l, ValidPlan M i c l → A l i = D i → l = [] := by
    intro l hl e
    rcases l with _ | ⟨a, l⟩
    · rfl
    · have := hw a l hl _ ((att_iff.1 (a1 _ hl)).resolve_left (by simp)).2 _ w0
      have := a2 [] trivial
      linarith
  have : D = A [] := by
    funext j
    exact le_antisymm (a4 j _ fun l hl e => by rw [only l hl e]) (a5 j _ fun l hl e => by rw [only l hl e])
  rw [this]; exact w0

/-- If waiting is worse than some attack, then every optimal plan is an attack. -/
theorem Ask.attack (h : Ask M (fun c' => K c' ∅) C i c D) {t : ℝ} (hw : ∀ w ∈ C, w i < t)
    (ha : ∃ a l, ValidPlan M i c (a :: l) ∧ ∀ A ∈ Phi M (fun c' => K c' ∅) i (a :: l) c, t ≤ A i) :
    t ≤ D i ∧ (∀ a l, ValidPlan M i c (a :: l) → ∃ A ∈ Phi M (fun c' => K c' ∅) i (a :: l) c, A i ≤ D i) ∧
    (∃ a l, ValidPlan M i c (a :: l) ∧ ∃ A ∈ Phi M (fun c' => K c' ∅) i (a :: l) c, A i = D i) ∧
    (∀ j k, (∀ a l, ValidPlan M i c (a :: l) → ∀ A ∈ Phi M (fun c' => K c' ∅) i (a :: l) c, A i = D i → A j ≤ k) → D j ≤ k) ∧
    (∀ j k, (∀ a l, ValidPlan M i c (a :: l) → ∀ A ∈ Phi M (fun c' => K c' ∅) i (a :: l) c, A i = D i → k ≤ A j) → k ≤ D j) := by
  obtain ⟨A, a1, a2, a3, a4, a5⟩ := h
  have ph : ∀ a l, ValidPlan M i c (a :: l) → A (a :: l) ∈ Phi M (fun c' => K c' ∅) i (a :: l) c := fun a l hl =>
    ((att_iff.1 (a1 _ hl)).resolve_left (by simp)).2
  obtain ⟨a, l, hl, hA⟩ := ha
  have lo : t ≤ D i := (hA _ (ph a l hl)).trans (a2 _ hl)
  have no : A [] i ≠ D i := fun e => by have := hw _ ((a1 [] trivial).1 rfl); linarith
  refine ⟨lo, fun a l hl => ⟨_, ph a l hl, a2 _ hl⟩, ?_, fun j k hk => a4 j k ?_, fun j k hk => a5 j k ?_⟩
  · obtain ⟨l, h1, h2⟩ := a3
    rcases l with _ | ⟨a, l⟩
    · exact absurd h2 no
    · exact ⟨a, l, h1, _, ph a l h1, h2⟩
  · intro l hl e
    rcases l with _ | ⟨a, l⟩
    · exact absurd e no
    · exact hk a l hl _ (ph a l hl) e
  · intro l hl e
    rcases l with _ | ⟨a, l⟩
    · exact absurd e no
    · exact hk a l hl _ (ph a l hl) e

/-- Induction over the rulers that have not yet been asked. -/
theorem round_ind (c : Config V) {Q : Finset V → Prop} (h : ∀ P, (∀ i ∈ c.active, i ∉ P → Q (insert i P)) → Q P) : ∀ P, Q P := by
  have key : ∀ n P, (c.active \ P).card = n → Q P := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro P hP
      refine h P fun i hi hiP => ih _ ?_ _ rfl
      rw [← hP]
      apply card_lt_card
      rw [ssubset_iff_of_subset]
      · exact ⟨i, mem_sdiff.2 ⟨hi, hiP⟩, by simp⟩
      · intro k hk
        simp only [mem_sdiff, mem_insert, not_or] at hk ⊢
        exact ⟨hk.1, hk.2.2⟩
  exact fun P => key _ P rfl

/-- An average of numbers that are at most `k` is at most `k`. -/
theorem avg_le {S : Finset V} (hS : S.Nonempty) {g : V → ℝ} {t k : ℝ} (h : t * (S.card : ℝ) = ∑ i ∈ S, g i) (hk : ∀ i ∈ S, g i ≤ k) : t ≤ k := by
  have hc : (0:ℝ) < (S.card : ℝ) := by exact_mod_cast card_pos.2 hS
  have : ∑ i ∈ S, g i ≤ (S.card : ℝ) * k := by rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ hk
  rw [← h, mul_comm] at this
  exact le_of_mul_le_mul_left this hc

end SR04
