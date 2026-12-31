/- SR04BF: values of three-ruler states as functions of the shares of the two outer rulers; small numbers. -/
import SR04BE
import SR01Claims

open Real Finset

namespace SR04

open SR01 SR03

variable {γ : ℝ}

theorem tullock_app (x : ℝ) : tullock γ x = x ^ γ := rfl

end SR04
