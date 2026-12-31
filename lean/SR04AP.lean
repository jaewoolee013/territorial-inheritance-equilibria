/- SR04AP: one lemma on armies that are divided inside a block of vertices. -/
import SR04AN
import SR02Fav
import SR02Four
import SR03MA
import SR02Exist4
import SR01Claims
import SR01Line
import Mathlib.Topology.Order.OrderClosed
import SR03T
import SR01Cont
import SR01Tullock
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import SR01Asym
import SR01Three
import SR03Z
import SR02Lift
import SR01Exist
import SR03W

open Finset

namespace SR04

open SR01 SR03 SR03.Mix

variable {n : ℕ} {G : SimpleGraph (Fin n)} {e : Fin 5 → Fin n} {q : Fin n → Fin 5}

/-- Resources that give the blocks the wanted totals. -/
theorem split_res (B : Blocks e q) {r0 : Fin 5 → ℝ} (h0 : ∀ u, 0 < r0 u) : ∃ r : Fin n → ℝ, (∀ v, 0 < r v) ∧ bsum q r = r0 := by
  have cp : ∀ u, (0:ℝ) < ((univ.filter fun v => q v = u).card : ℝ) := fun u => by
    exact_mod_cast card_pos.2 ⟨e u, by simp [B.id]⟩
  refine ⟨fun v => r0 (q v) / ((univ.filter fun w => q w = q v).card : ℝ), fun v => div_pos (h0 _) (cp _), ?_⟩
  funext u
  show ∑ v with q v = u, r0 (q v) / ((univ.filter fun w => q w = q v).card : ℝ) = r0 u
  have : ∀ v ∈ univ.filter (fun v => q v = u), r0 (q v) / ((univ.filter fun w => q w = q v).card : ℝ) =
      r0 u / ((univ.filter fun w => q w = u).card : ℝ) := fun v hv => by rw [(mem_filter.1 hv).2]
  rw [sum_congr rfl this, sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (cp u).ne']

end SR04
