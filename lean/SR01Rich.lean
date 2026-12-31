/- SR01Rich: an attack does not change the total of all armies. -/
import SR01Exist

open Finset

namespace SR01

variable {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c c₀ : Config V} {i : V}
  {a : Attack V} {W : Finset V}

/-- An attack only moves resources around. -/
theorem total_after (hv : a.Valid M.G c i) (hW : W ⊆ a.targets) :
    ∑ j, (after M c i a W).res j = ∑ j, c.res j := by
  have hi := hv.not_mem
  have hiW : i ∉ W := fun h => hi (hW h)
  have e1 : ∑ j, (after M c i a W).res j = ∑ k ∈ W, (a.stake k + c.res k)
      + ∑ j ∈ univ.erase i, (if j ∈ W then 0 else if j ∈ a.targets then c.res j + a.stake j
          else c.res j) := by
    rw [← add_sum_erase _ _ (mem_univ i)]
    congr 1
    · simp [after]
    · refine sum_congr rfl fun j hj => ?_
      simp [after, (mem_erase.1 hj).1]
  have e2 : ∑ j ∈ univ.erase i, (if j ∈ W then 0 else if j ∈ a.targets then c.res j + a.stake j
          else c.res j) = ∑ j ∈ univ.erase i, (c.res j + (if j ∈ a.targets then a.stake j else 0)
            - (if j ∈ W then a.stake j + c.res j else 0)) := by
    refine sum_congr rfl fun j _ => ?_
    by_cases h1 : j ∈ W
    · simp [h1, hW h1]; ring
    · by_cases h2 : j ∈ a.targets <;> simp [h1, h2]
  have e3 : ∀ (S : Finset V) (g : V → ℝ), i ∉ S →
      ∑ j ∈ univ.erase i, (if j ∈ S then g j else 0) = ∑ j ∈ S, g j := by
    intro S g hS
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext j; simp only [mem_filter, mem_erase, mem_univ, and_true]
    exact ⟨fun h => h.2, fun h => ⟨fun e => hS (e ▸ h), h⟩⟩
  have e4 := e3 a.targets a.stake hi
  have e5 := e3 W (fun j => a.stake j + c.res j) hiW
  have e6 : ∑ j ∈ univ.erase i, (c.res j + (if j ∈ a.targets then a.stake j else 0))
      = ∑ j ∈ univ.erase i, c.res j + c.res i := by rw [sum_add_distrib, e4, hv.total]
  rw [e1, e2, sum_sub_distrib, e5, e6, ← add_sum_erase _ _ (mem_univ i)]
  ring

end SR01
