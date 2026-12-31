/- SR04CH: **scaling**: with a power function only the shares of the resources matter; so the open sets of the nonexistence theorems need no fixed total. -/
import SR04BR
import SR04BF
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
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Acyclic

open Real Finset

namespace SR04

open SR01 SR03 SR03.Mix
variable {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c c₀ : Config V} {i : V} {a : Attack V} {t γ : ℝ} {K : Config V → Finset V → Set (V → ℝ)}

/-- All resources times `t`. -/
def sc (t : ℝ) (c : Config V) : Config V := ⟨c.owner, fun j => t * c.res j⟩
def sa (t : ℝ) (a : Attack V) : Attack V := ⟨a.targets, fun j => t * a.stake j⟩

theorem sa_inv (ht : t ≠ 0) (a : Attack V) : sa t (sa t⁻¹ a) = a := by
  cases a; simp only [sa, mul_inv_cancel_left₀ ht]

theorem sc_inv' (ht : t ≠ 0) (c : Config V) : sc t⁻¹ (sc t c) = c := by
  cases c; simp only [sc, inv_mul_cancel_left₀ ht]

theorem win_sc (ht : 0 < t) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : win (tullock γ) (t * x) (t * y) = win (tullock γ) x y := by
  have := rpow_pos_of_pos ht γ
  simp only [win, tullock]
  rw [mul_rpow ht.le hx, mul_rpow ht.le hy, ← mul_add, mul_div_mul_left _ _ this.ne']

theorem valid_sc (ht : 0 < t) (hv : a.Valid M.G c i) : (sa t a).Valid M.G (sc t c) i :=
  ⟨hv.active, hv.nonempty, hv.nbr, fun j hj => mul_pos ht (hv.pos j hj), by
    show ∑ j ∈ a.targets, t * a.stake j = t * c.res i
    rw [← mul_sum, hv.total]⟩

theorem nn (hc : Good c) (j : V) : 0 ≤ c.res j := by
  by_cases h : j ∈ c.active
  · exact (hc.pos j h).le
  · exact (hc.zero j h).ge

theorem prob_sc (hf : M.f = tullock γ) (ht : 0 < t) (hc : Good c) (hv : a.Valid M.G c i) {W : Finset V} (hW : W ⊆ a.targets) :
    prob M (sc t c) (sa t a) W = prob M c a W := by
  have k : ∀ j ∈ a.targets, win M.f (t * a.stake j) (t * c.res j) = win M.f (a.stake j) (c.res j) := fun j hj => by
    rw [hf]; exact win_sc ht (hv.pos j hj).le (nn hc j)
  show (∏ j ∈ W, win M.f (t * a.stake j) (t * c.res j)) * ∏ j ∈ a.targets \ W, (1 - win M.f (t * a.stake j) (t * c.res j)) = _
  have e1 : ∏ j ∈ W, win M.f (t * a.stake j) (t * c.res j) = ∏ j ∈ W, win M.f (a.stake j) (c.res j) := prod_congr rfl fun j hj => k j (hW hj)
  have e2 : ∏ j ∈ a.targets \ W, (1 - win M.f (t * a.stake j) (t * c.res j)) = ∏ j ∈ a.targets \ W, (1 - win M.f (a.stake j) (c.res j)) :=
    prod_congr rfl fun j hj => by rw [k j (mem_sdiff.1 hj).1]
  rw [e1, e2]
  rfl

/-- The scaled family of payoff vectors. -/
def Ks (t : ℝ) (K : Config V → Finset V → Set (V → ℝ)) : Config V → Finset V → Set (V → ℝ) := fun c P => {v | (fun j => t * v j) ∈ K (sc t c) P}

theorem good_sc (ht : 0 < t) (h : Good (sc t c)) : Good c := by
  exact ⟨fun j hj => pos_of_mul_pos_right (h.pos j hj) ht.le, fun j hj => (mul_eq_zero.1 (h.zero j hj)).resolve_left ht.ne'⟩

end SR04
