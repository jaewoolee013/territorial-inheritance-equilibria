/- SR04BD: the payoff of a very small attacker rises towards the best division of the leading term. -/
import SR04BC
import SR04AF

open Real Set Finset

namespace SR04

/-- Payoff from three independent fronts: `W` after exactly one victory, `D` after exactly two. -/
def G3 (p q r W1 W2 W3 D12 D13 D23 : ℝ) : ℝ := p * (1 - q) * (1 - r) * W1 + (1 - p) * q * (1 - r) * W2 + (1 - p) * (1 - q) * r * W3 +
  p * q * (1 - r) * D12 + p * (1 - q) * r * D13 + (1 - p) * q * r * D23 + p * q * r

section
variable {κ z : ℝ}

end

variable {ι : Type} [Fintype ι] {γ ρ : ℝ} {R W A s t : ι → ℝ}

end SR04
