/- SR04AL: in the four-ruler states with a very small ruler in the middle everybody attacks at once; the payoffs. -/
import SR04AJ

open Finset

namespace SR04

open SR01 SR03

variable {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c : Config V} {i j k m r t : V} {P W R : Finset V} {a : Attack V}
  {l : List (Attack V)} {K : Config V → Finset V → Set (V → ℝ)} {v A : V → ℝ} {y e b : ℝ}

theorem Fan.sum4 {J I Q S : ℝ} (h : Fan M c j i k m J I Q S) (g : V → ℝ) : c.active \ ∅ ≠ ∅ ∧ ((c.active \ ∅).card : ℝ) = 4 ∧ ∑ r ∈ c.active \ ∅, g r = g j + g i + g k + g m := by
  have n1 : j ∉ ({i, k, m} : Finset V) := by simp [h.ji, h.jk, h.jm]
  have n2 : i ∉ ({k, m} : Finset V) := by simp [h.ik, h.im]
  rw [sdiff_empty, h.act]
  refine ⟨insert_ne_empty _ _, ?_, by rw [sum_insert n1, sum_insert n2, sum_pair h.km]; ring⟩
  rw [card_insert_of_notMem n1, card_insert_of_notMem n2, card_pair h.km]; norm_num

theorem Fan.sum3 {J I Q S : ℝ} (h : Fan M c j i k m J I Q S) (g : V → ℝ) : c.active \ {k} ≠ ∅ ∧ ((c.active \ {k}).card : ℝ) = 3 ∧ ∑ r ∈ c.active \ {k}, g r = g j + g i + g m := by
  have e : c.active \ {k} = {j, i, m} := by
    rw [h.act]; ext w
    simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, h2⟩ <;> simp_all
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inl rfl, h.jk⟩
      · exact ⟨Or.inr (Or.inl rfl), h.ik⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), h.km.symm⟩
  have n1 : j ∉ ({i, m} : Finset V) := by simp [h.ji, h.jm]
  rw [e]
  refine ⟨insert_ne_empty _ _, ?_, by rw [sum_insert n1, sum_pair h.im]; ring⟩
  rw [card_insert_of_notMem n1, card_pair h.im]; norm_num

/-- The answer `D` of ruler `r` is a mixture of optimal attacks. -/
structure Fights (M : Model V) (K : Config V → Finset V → Set (V → ℝ)) (c : Config V) (r : V) (D : V → ℝ) : Prop where
  le : ∀ t b, (∀ A, War M K c r A → A t ≤ b) → D t ≤ b
  ge : ∀ t b, (∀ A, War M K c r A → b ≤ A t) → b ≤ D t
  ex : ∃ A, War M K c r A ∧ A r = D r

theorem Fights.eq {D : V → ℝ} (h : Fights M K c r D) (hA : ∀ A, War M K c r A → A t = b) : D t = b :=
  le_antisymm (h.le t b fun A hw => (hA A hw).le) (h.ge t b fun A hw => (hA A hw).ge)

end SR04
