/- SR01Claims: the Tullock contest function `x ^ γ`. -/
import SR01Line
import Mathlib.Tactic.NormNum
import SR01Tullock
import SR01Defs
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import SR01Exist
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.ContinuousOn
import Mathlib.Analysis.SpecificLimits.Basic
import SR01Cont
import SR01Rich
import SR01Three
import SR01Asym
import SR01Ties
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

open Finset

namespace SR01

/-- Contest function `x ^ γ`. -/
noncomputable def tullock (γ : ℝ) : ℝ → ℝ := fun x => x ^ γ

variable {n : ℕ} {G : SimpleGraph (Fin n)} {f : ℝ → ℝ}

end SR01
