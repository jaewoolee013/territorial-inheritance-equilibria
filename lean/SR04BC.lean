/- SR04BC: a tangent bound for powers. -/
import SR04BB

open Real Set Finset

namespace SR04

variable {ι : Type} [Fintype ι] {γ : ℝ} {A s t : ι → ℝ}

theorem pow_tan (h0 : 0 < γ) (h1 : γ < 1) {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hxy : y ≠ x) : y ^ γ < x ^ γ + γ * x ^ (γ - 1) * (y - x) := by
  have a : -1 ≤ y / x - 1 := by have := div_nonneg hy hx.le; linarith
  have b : y / x - 1 ≠ 0 := fun e => hxy (by have : y / x = 1 := by linarith
                                             rwa [div_eq_one_iff_eq hx.ne'] at this)
  have := rpow_one_add_lt_one_add_mul_self a b h0 h1
  rw [show 1 + (y / x - 1) = y / x by ring, div_rpow hy hx.le, div_lt_iff₀ (rpow_pos_of_pos hx _)] at this
  have e : x ^ (γ - 1) = x ^ γ / x := by rw [rpow_sub_one hx.ne']
  rw [e]
  calc y ^ γ < (1 + γ * (y / x - 1)) * x ^ γ := this
    _ = _ := by field_simp

section
variable {ρ R x y z τ : ℝ}

end

end SR04
