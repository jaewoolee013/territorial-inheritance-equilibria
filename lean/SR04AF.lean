/- SR04AF: payoffs of the ruler in the middle of four, as a function of the division of his army. -/
import SR04AE

open Finset

namespace SR04

open SR01 SR03

variable {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c : Config V} {i j k m : V} {P W S : Finset V} {a : Attack V}
  {l : List (Attack V)} {K : Config V → Finset V → Set (V → ℝ)} {v A : V → ℝ} {y e zi zk zm : ℝ}

theorem Row.cong {M : Model V} {c : Config V} {x y z : V} {X Y Z X' Y' Z' : ℝ} (h : Row M c x y z X Y Z) (h1 : X = X') (h2 : Y = Y') (h3 : Z = Z') :
    Row M c x y z X' Y' Z' := by subst h1; subst h2; subst h3; exact h

theorem Duo.cong {c : Config V} {x y : V} {X Y X' Y' : ℝ} (h : Duo c x y X Y) (h1 : X = X') (h2 : Y = Y') : Duo c x y X' Y' := by
  subst h1; subst h2; exact h

end SR04
