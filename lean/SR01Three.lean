/- SR01Three: the outcome of a plan with a single attack against two rulers. -/
import SR01Few

open Finset

namespace SR01

variable {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c c₀ : Config V} {i : V}
  {a : Attack V} {W : Finset V}

/-- Outcome of a simultaneous attack on two neighbours. -/
theorem exec_pair (hf : ∀ x, 0 < x → 0 < M.f x) (hc : Good c) (F : Config V → ℝ) {x y : V}
    (hxy : x ≠ y) (hv : a.Valid M.G c i) (ht : a.targets = {x, y}) :
    exec M F i [a] c =
      win M.f (a.stake x) (c.res x) * win M.f (a.stake y) (c.res y) * F (after M c i a {x, y})
      + win M.f (a.stake x) (c.res x) * win M.f (c.res y) (a.stake y) * F (after M c i a {x})
      + win M.f (c.res x) (a.stake x) * win M.f (a.stake y) (c.res y) * F (after M c i a {y})
      + win M.f (c.res x) (a.stake x) * win M.f (c.res y) (a.stake y) * F (after M c i a ∅) := by
  have hx : x ∈ a.targets := by rw [ht]; simp
  have hy : y ∈ a.targets := by rw [ht]; simp
  have ox := one_sub_win hf (hv.pos x hx) (hc.pos x (hv.targets_active hx))
  have oy := one_sub_win hf (hv.pos y hy) (hc.pos y (hv.targets_active hy))
  have hpw : ({x, y} : Finset V).powerset = {∅, {x}, {y}, {x, y}} := by
    ext k
    simp only [mem_powerset, mem_insert, mem_singleton]
    constructor
    · intro h
      by_cases h1 : x ∈ k <;> by_cases h2 : y ∈ k
      · right; right; right
        exact Subset.antisymm h (insert_subset h1 (singleton_subset_iff.2 h2))
      · right; left
        refine Subset.antisymm (fun z hz => ?_) (singleton_subset_iff.2 h1)
        have := h hz
        rw [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl
        · exact mem_singleton_self _
        · exact absurd hz h2
      · right; right; left
        refine Subset.antisymm (fun z hz => ?_) (singleton_subset_iff.2 h2)
        have := h hz
        rw [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl
        · exact absurd hz h1
        · exact mem_singleton_self _
      · left
        rw [eq_empty_iff_forall_notMem]
        intro z hz
        have := h hz
        rw [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl
        · exact h1 hz
        · exact h2 hz
    · rintro (rfl | rfl | rfl | rfl) <;> intro z hz <;> simp_all
  have d1 : (∅ : Finset V) ∉ ({{x}, {y}, {x, y}} : Finset (Finset V)) := by
    simp only [mem_insert, mem_singleton, not_or]
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have := congrArg card h <;> simp [hxy] at this
  have d2 : ({x} : Finset V) ∉ ({{y}, {x, y}} : Finset (Finset V)) := by
    simp only [mem_insert, mem_singleton, not_or]
    constructor
    · intro h; exact hxy (singleton_injective h)
    · intro h; have := congrArg card h; simp [hxy] at this
  have d3 : ({y} : Finset V) ∉ ({{x, y}} : Finset (Finset V)) := by
    simp only [mem_singleton]
    intro h; have := congrArg card h; simp [hxy] at this
  have e1 : ({x} : Finset V) ≠ {x, y} := fun h => d2 (by rw [← h]; simp)
  have e2 : ({y} : Finset V) ≠ {x, y} := fun h => d3 (by rw [← h]; simp)
  have e0 : (∅ : Finset V) ≠ {x, y} := fun h => d1 (by rw [← h]; simp)
  have s1 : ({x, y} : Finset V) \ {x} = {y} := by
    ext z; simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd h1 h2
      · exact h1
    · rintro rfl; exact ⟨Or.inr rfl, hxy.symm⟩
  have s2 : ({x, y} : Finset V) \ {y} = {x} := by
    ext z; simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact h1
      · exact absurd h1 h2
    · rintro rfl; exact ⟨Or.inl rfl, hxy⟩
  simp only [exec, ht, hpw]
  rw [sum_insert d1, sum_insert d2, sum_insert d3, sum_singleton]
  simp only [ite_eq_right e0, ite_eq_right e1, ite_eq_right e2, ite_true]
  simp only [prob, ht, s1, s2, sdiff_empty, Finset.sdiff_self, prod_empty, prod_singleton,
    prod_pair hxy, ox, oy]
  ring

end SR01
