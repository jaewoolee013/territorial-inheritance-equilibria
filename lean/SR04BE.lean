/- SR04BE: payoffs of a ruler with a small army who has three neighbours, or two neighbours one of whom has a further neighbour. -/
import SR04BD
import SR04AJ

open Finset

namespace SR04

open SR01 SR03

variable {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c : Config V} {i j k m t : V} {a : Attack V} {P : Finset V}
  {l : List (Attack V)} {K : Config V → Finset V → Set (V → ℝ)} {v w A D : V → ℝ} {J I Q S : ℝ}

/-- What the attacker can have after winning the front `t` alone: an equilibrium payoff, or, if `t` was his only target, the payoff of the
rest of his plan. -/
def After1 (M : Model V) (K : Config V → Finset V → Set (V → ℝ)) (c : Config V) (j : V) (a : Attack V) (l : List (Attack V)) (t : V) (w : ℝ) : Prop :=
  (a.targets ≠ {t} ∧ ∃ v ∈ K (after M c j a {t}) ∅, w = v j) ∨
  (a.targets = {t} ∧ ∃ v ∈ Phi M (fun c' => K c' ∅) j l (after M c j a {t}), w = v j)

theorem win_zero (hM : Nice M) (ht : t ∉ a.targets) {R : ℝ} : win M.f (stk a t) R = 0 := by
  rw [stk, ite_eq_right ht]; simp [win, hM.zero]

section
variable (H : Sys M K) (hM : Nice M) (hc : Good c) (hT : total c = 1)
include H hM hc hT

end

section
variable (H : Sys M K) (hM : Nice M) (hc : Good c) (hT : total c = 1)
include H hM hc hT

end

end SR04
