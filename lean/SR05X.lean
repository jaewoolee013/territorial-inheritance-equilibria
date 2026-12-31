/- SR05X: an attack without a best size. Pure analysis: the payoff of the attack is highest just beyond a jump, and the highest value is not reached. -/
import SR05D

open Finset

set_option linter.unusedSectionVars false

namespace SR05

open Real SR03 SR04 Filter Topology
open SR01 hiding stk
open Set (Icc)

variable {γ : ℝ}

section
variable (h0 : 0 < γ) (h1 : γ < 1)
include h0 h1

/-- The tangent of a concave power. -/
theorem pow_tan {t m : ℝ} (ht : 0 ≤ t) (hm : 0 < m) : t ^ γ ≤ m ^ γ + γ * m ^ (γ - 1) * (t - m) := by
  have a := rpow_one_add_le_one_add_mul_self (s := (t - m) / m) (p := γ) (by rw [le_div_iff₀ hm]; linarith) h0.le h1.le
  have e : t ^ γ = m ^ γ * (1 + (t - m) / m) ^ γ := by
    rw [← mul_rpow hm.le (by have : 1 + (t - m) / m = t / m := by field_simp; ring
                             rw [this]; positivity)]
    congr 1; field_simp; ring
  have e2 : m ^ γ = m * m ^ (γ - 1) := by rw [← rpow_one_add' hm.le (by linarith)]; congr 1; ring
  have p := rpow_pos_of_pos hm (γ - 1)
  have := mul_le_mul_of_nonneg_left a (rpow_pos_of_pos hm γ).le
  rw [e]
  refine this.trans (le_of_eq ?_)
  rw [e2]; field_simp

/-- **The size of the attack.** A size beyond the best one at which the higher payoff still beats every size with the lower payoff. -/
theorem pick {P P0 Q R : ℝ} (hP0 : 0 ≤ P0) (hP : P0 < P) (hQ : 0 < Q) (hR : ∃ t ∈ Icc (0:ℝ) 1, R < P * t ^ γ + Q * (1 - t) ^ γ) :
    ∃ s, 0 < s ∧ s < 1 ∧ P * s ^ (γ - 1) < Q * (1 - s) ^ (γ - 1) ∧ R < P * s ^ γ + Q * (1 - s) ^ γ ∧
      ∃ μ > 0, ∀ t ∈ Icc (0:ℝ) 1, P0 * t ^ γ + Q * (1 - t) ^ γ + μ ≤ P * s ^ γ + Q * (1 - s) ^ γ := by
  have p0 : 0 < P := by linarith
  have g1 : 0 < 1 - γ := by linarith
  set e := 1 / (1 - γ) with he
  have eg : e * (γ - 1) = -1 := by rw [he]; field_simp; ring
  have eg' : e * (1 - γ) = 1 := by rw [he]; field_simp
  have a0 := rpow_pos_of_pos p0 e; have b0 := rpow_pos_of_pos hQ e
  set D := P ^ e + Q ^ e with hD
  have D0 : 0 < D := by positivity
  set m := P ^ e / D with hm
  have m0 : 0 < m := by positivity
  have m1 : 1 - m = Q ^ e / D := by rw [hm]; field_simp; rw [hD]; ring
  have m1' : 0 < 1 - m := by rw [m1]; positivity
  set N := D ^ (1 - γ) with hN
  have dn : D ^ (γ - 1) * N = 1 := by rw [hN, ← rpow_add D0]; simp
  have dp := rpow_pos_of_pos D0 (γ - 1)
  have st : ∀ {A : ℝ}, 0 < A → A * (A ^ e / D) ^ (γ - 1) = N := by
    intro A hA
    rw [div_rpow (rpow_nonneg hA.le _) D0.le, ← rpow_mul hA.le, eg, rpow_neg_one]
    field_simp; linarith
  have s1 : P * m ^ (γ - 1) = N := st p0
  have s2 : Q * (1 - m) ^ (γ - 1) = N := by rw [m1]; exact st hQ
  have top : ∀ t ∈ Icc (0:ℝ) 1, P * t ^ γ + Q * (1 - t) ^ γ ≤ P * m ^ γ + Q * (1 - m) ^ γ := by
    intro t ht
    have a := mul_le_mul_of_nonneg_left (pow_tan h0 h1 ht.1 m0) p0.le
    have b := mul_le_mul_of_nonneg_left (pow_tan h0 h1 (by linarith [ht.2] : 0 ≤ 1 - t) m1') hQ.le
    have c : P * (γ * m ^ (γ - 1) * (t - m)) = γ * N * (t - m) := by rw [← s1]; ring
    have d : Q * (γ * (1 - m) ^ (γ - 1) * (1 - t - (1 - m))) = -(γ * N * (t - m)) := by rw [← s2]; ring
    linarith
  have val : P * m ^ γ + Q * (1 - m) ^ γ = N := by
    have a : m ^ γ = m * m ^ (γ - 1) := by rw [← rpow_one_add' m0.le (by linarith)]; congr 1; ring
    have b : (1 - m) ^ γ = (1 - m) * (1 - m) ^ (γ - 1) := by rw [← rpow_one_add' m1'.le (by linarith)]; congr 1; ring
    rw [a, b, show P * (m * m ^ (γ - 1)) = m * (P * m ^ (γ - 1)) by ring, show Q * ((1 - m) * (1 - m) ^ (γ - 1)) = (1 - m) * (Q * (1 - m) ^ (γ - 1)) by ring, s1, s2]; ring
  have QN : Q < N := by
    have : Q = (Q ^ e) ^ (1 - γ) := by rw [← rpow_mul hQ.le, eg', rpow_one]
    rw [this, hN]; exact rpow_lt_rpow b0.le (by linarith) g1
  -- the best size with the lower payoff
  have cp : ∀ A : ℝ, Continuous fun t : ℝ => A * t ^ γ + Q * (1 - t) ^ γ := fun A => by
    have a : Continuous fun t : ℝ => t ^ γ := Real.continuous_rpow_const h0.le
    have b : Continuous fun t : ℝ => (1 - t) ^ γ := (Real.continuous_rpow_const h0.le).comp (by fun_prop)
    exact (continuous_const.mul a).add (continuous_const.mul b)
  obtain ⟨t0, ht0, hmax⟩ := isCompact_Icc.exists_isMaxOn (⟨0, by norm_num, by norm_num⟩ : (Icc (0:ℝ) 1).Nonempty) (cp P0).continuousOn
  have mx : P0 * t0 ^ γ + Q * (1 - t0) ^ γ < N := by
    rcases ht0.1.eq_or_lt with e0 | e0
    · rw [← e0]; simpa [zero_rpow h0.ne'] using QN
    · have := mul_lt_mul_of_pos_right hP (rpow_pos_of_pos e0 γ)
      have := top t0 ht0; linarith
  obtain ⟨tR, htR, hR⟩ := hR
  have RN : R < N := by have := top tR htR; linarith
  have cN : Tendsto (fun t : ℝ => P * t ^ γ + Q * (1 - t) ^ γ) (𝓝 m) (𝓝 N) := by have := (cp P).tendsto m; simp only [val] at this; exact this
  obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff.1 ((cN.eventually_const_lt mx).and (cN.eventually_const_lt RN))
  set s := m + min (r / 2) ((1 - m) / 2) with hs
  have q0 : 0 < min (r / 2) ((1 - m) / 2) := by positivity
  have q1 := min_le_left (r / 2) ((1 - m) / 2); have q2 := min_le_right (r / 2) ((1 - m) / 2)
  obtain ⟨H1, H2⟩ := H (y := s) (by rw [Real.dist_eq, hs, add_sub_cancel_left, abs_of_pos q0]; linarith)
  refine ⟨s, by linarith, by linarith, ?_, H2, P * s ^ γ + Q * (1 - s) ^ γ - (P0 * t0 ^ γ + Q * (1 - t0) ^ γ), by linarith, fun t ht => ?_⟩
  · have a : P * s ^ (γ - 1) < P * m ^ (γ - 1) := mul_lt_mul_of_pos_left (rpow_lt_rpow_of_neg m0 (by linarith) (by linarith)) p0
    have b : Q * (1 - m) ^ (γ - 1) < Q * (1 - s) ^ (γ - 1) := mul_lt_mul_of_pos_left (rpow_lt_rpow_of_neg (by linarith) (by linarith) (by linarith)) hQ
    linarith
  · have : P0 * t ^ γ + Q * (1 - t) ^ γ ≤ P0 * t0 ^ γ + Q * (1 - t0) ^ γ := hmax ht
    linarith

/-- The third condition of `pick` holds when the higher payoff is not too small. -/
theorem pick_ok : ∃ ρ > 0, ∀ P Q R : ℝ, 1 / 5 ≤ P → R ≤ 2 → 1 ≤ R → (1 - ρ) * R ≤ Q → 0 < Q ∧ ∃ t ∈ Icc (0:ℝ) 1, R < P * t ^ γ + Q * (1 - t) ^ γ := by
  have g1 : 0 < 1 - γ := by linarith
  set θ : ℝ := (1 / 20) ^ (1 / (1 - γ)) with hθ
  have θ0 : 0 < θ := by positivity
  have θ1 : θ < 1 := rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have e1 : θ ^ (1 - γ) = 1 / 20 := by rw [hθ, ← rpow_mul (by norm_num), one_div_mul_cancel g1.ne', rpow_one]
  have e2 : θ = θ ^ γ / 20 := by
    have : θ = θ ^ γ * θ ^ (1 - γ) := by rw [← rpow_add θ0]; simp
    rw [e1] at this; linarith
  have p := rpow_pos_of_pos θ0 γ
  have p1 : θ ^ γ ≤ 1 := rpow_le_one θ0.le θ1.le h0.le
  refine ⟨θ ^ γ / 40, by positivity, fun P Q R hP hR hR' hQ => ?_⟩
  have Q0 : 0 < Q := lt_of_lt_of_le (mul_pos (by linarith) (by linarith)) hQ
  refine ⟨Q0, θ, ⟨θ0.le, θ1.le⟩, ?_⟩
  have a : 1 - θ ≤ (1 - θ) ^ γ := by
    have := rpow_le_rpow_of_exponent_ge (by linarith : 0 < 1 - θ) (by linarith) h1.le; rwa [rpow_one] at this
  have b := mul_le_mul_of_nonneg_right hP p.le
  have c := mul_le_mul_of_nonneg_left a Q0.le
  have d := mul_le_mul_of_nonneg_right hQ (by linarith : 0 ≤ 1 - θ)
  have f : θ ^ γ / 40 * R ≤ θ ^ γ / 20 := by nlinarith
  have g : θ * R ≤ θ * 2 := mul_le_mul_of_nonneg_left hR θ0.le
  have h : 0 ≤ θ ^ γ / 40 * R * θ := by positivity
  nlinarith

end

/-- The payoff of an attack on two fronts. -/
noncomputable def vl (γ U S x y v1 v2 v3 : ℝ) : ℝ :=
  win (tullock γ) x U * (1 - win (tullock γ) y S) * v1 + (1 - win (tullock γ) x U) * win (tullock γ) y S * v2 + win (tullock γ) x U * win (tullock γ) y S * v3

end SR05
