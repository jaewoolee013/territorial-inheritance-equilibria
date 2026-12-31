/- SR06RA: the conditions of `Win` can be met by a small attacker. The jump may be in either of the two payoffs. -/
import SR06R

open Filter Topology

set_option linter.unusedSectionVars false

namespace SR06

open Real SR03 SR04 SR05
open SR01 hiding stk
open Set (Icc)

variable {γ : ℝ}

section
variable (h0 : 0 < γ) (h1 : γ < 1)
include h0 h1

/-- **The size of the attack**, when the second payoff jumps. -/
theorem pick2 {P Q0 Q R : ℝ} (hP : 0 < P) (hQ0 : Q0 < Q) (hQ : 0 < Q) (hR : ∃ t ∈ Icc (0:ℝ) 1, R < P * t ^ γ + Q * (1 - t) ^ γ) :
    ∃ s, 0 < s ∧ s < 1 ∧ P * s ^ (γ - 1) < Q * (1 - s) ^ (γ - 1) ∧ R < P * s ^ γ + Q * (1 - s) ^ γ ∧
      ∃ μ > 0, ∀ t ∈ Icc (0:ℝ) 1, P * t ^ γ + Q0 * (1 - t) ^ γ + μ ≤ P * s ^ γ + Q * (1 - s) ^ γ := by
  have p0 : 0 < P := hP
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
  have QN : P < N := by
    have : P = (P ^ e) ^ (1 - γ) := by rw [← rpow_mul p0.le, eg', rpow_one]
    rw [this, hN]; exact rpow_lt_rpow a0.le (by linarith) g1
  -- the best size with the lower payoff
  have cp : ∀ A : ℝ, Continuous fun t : ℝ => P * t ^ γ + A * (1 - t) ^ γ := fun A => by
    have a : Continuous fun t : ℝ => t ^ γ := Real.continuous_rpow_const h0.le
    have b : Continuous fun t : ℝ => (1 - t) ^ γ := (Real.continuous_rpow_const h0.le).comp (by fun_prop)
    exact (continuous_const.mul a).add (continuous_const.mul b)
  obtain ⟨t0, ht0, hmax⟩ := isCompact_Icc.exists_isMaxOn (⟨0, by norm_num, by norm_num⟩ : (Icc (0:ℝ) 1).Nonempty) (cp Q0).continuousOn
  have mx : P * t0 ^ γ + Q0 * (1 - t0) ^ γ < N := by
    rcases ht0.2.eq_or_lt with e0 | e0
    · rw [e0]; simpa [zero_rpow h0.ne'] using QN
    · have := mul_lt_mul_of_pos_right hQ0 (rpow_pos_of_pos (by linarith : 0 < 1 - t0) γ)
      have := top t0 ht0; linarith
  obtain ⟨tR, htR, hR⟩ := hR
  have RN : R < N := by have := top tR htR; linarith
  have cN : Tendsto (fun t : ℝ => P * t ^ γ + Q * (1 - t) ^ γ) (𝓝 m) (𝓝 N) := by have := (cp Q).tendsto m; simp only [val] at this; exact this
  obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff.1 ((cN.eventually_const_lt mx).and (cN.eventually_const_lt RN))
  set s := m + min (r / 2) ((1 - m) / 2) with hs
  have q0 : 0 < min (r / 2) ((1 - m) / 2) := by positivity
  have q1 := min_le_left (r / 2) ((1 - m) / 2); have q2 := min_le_right (r / 2) ((1 - m) / 2)
  obtain ⟨H1, H2⟩ := H (y := s) (by rw [Real.dist_eq, hs, add_sub_cancel_left, abs_of_pos q0]; linarith)
  refine ⟨s, by linarith, by linarith, ?_, H2, P * s ^ γ + Q * (1 - s) ^ γ - (P * t0 ^ γ + Q0 * (1 - t0) ^ γ), by linarith, fun t ht => ?_⟩
  · have a : P * s ^ (γ - 1) < P * m ^ (γ - 1) := mul_lt_mul_of_pos_left (rpow_lt_rpow_of_neg m0 (by linarith) (by linarith)) p0
    have b : Q * (1 - m) ^ (γ - 1) < Q * (1 - s) ^ (γ - 1) := mul_lt_mul_of_pos_left (rpow_lt_rpow_of_neg (by linarith) (by linarith) (by linarith)) hQ
    linarith
  · have : P * t ^ γ + Q0 * (1 - t) ^ γ ≤ P * t0 ^ γ + Q0 * (1 - t0) ^ γ := hmax ht
    linarith

set_option maxHeartbeats 1000000 in
/-- **A small attacker.** `A1`, `C0` are the payoffs beyond the jump, `A0`, `B0` those before it. -/
theorem Win.ex {w : Bool} {a b A0 B0 A1 C0 L V σ μ : ℝ} (ha : 0 < a) (hb : 0 < b) (hA0 : 0 ≤ A0) (hB0 : 0 ≤ B0) (A1p : 0 < A1) (hC : 0 < C0) (hL : 0 < L) (hV : 0 ≤ V) (hσ : 0 < σ) (hσ' : σ < 1)
    (hs : A1 / a ^ γ * σ ^ (γ - 1) < C0 / b ^ γ * (1 - σ) ^ (γ - 1)) (hR : 1 / (bif w then a else b) ^ γ < A1 / a ^ γ * σ ^ γ + C0 / b ^ γ * (1 - σ) ^ γ) (hμ : 0 < μ) :
    ∃ η > 0, ∀ δ1 > 0, ∃ δ, 0 < δ ∧ δ < δ1 ∧ σ * δ < a ∧ (1 - σ) * δ < b ∧
      Win γ w L (A0 / a ^ γ) (B0 / b ^ γ) (A1 / a ^ γ * σ ^ γ + C0 / b ^ γ * (1 - σ) ^ γ) μ δ (a - σ * δ) (b - (1 - σ) * δ) (σ * δ) A1 C0 (A0 + η) (B0 + η) V := by
  have a0 := rpow_pos_of_pos ha γ; have bb := rpow_pos_of_pos hb γ
  have ρ0 : 0 < 1 - σ := by linarith
  have σg := rpow_pos_of_pos hσ γ; have ρg := rpow_pos_of_pos ρ0 γ
  have σg1 : σ ^ γ ≤ 1 := rpow_le_one hσ.le hσ'.le h0.le
  have ρg1 : (1 - σ) ^ γ ≤ 1 := rpow_le_one ρ0.le (by linarith) h0.le
  have α0 := rpow_pos_of_pos hσ (γ - 1); have β0 := rpow_pos_of_pos ρ0 (γ - 1)
  have eα : σ ^ γ = σ * σ ^ (γ - 1) := by rw [← rpow_one_add' hσ.le (by linarith)]; congr 1; ring
  have eβ : (1 - σ) ^ γ = (1 - σ) * (1 - σ) ^ (γ - 1) := by rw [← rpow_one_add' ρ0.le (by linarith)]; congr 1; ring
  set α := σ ^ (γ - 1) with hα
  set β := (1 - σ) ^ (γ - 1) with hβ
  set F := A1 / a ^ γ * σ ^ γ + C0 / b ^ γ * (1 - σ) ^ γ with hFd
  set η := μ / (4 * (1 / a ^ γ + 1 / b ^ γ)) with hη
  have η0 : 0 < η := by positivity
  have ηe : η / a ^ γ + η / b ^ γ = μ / 4 := by rw [hη]; field_simp
  refine ⟨η, η0, fun δ1 hδ1 => ?_⟩
  -- the functions of `δ`
  let d : ℝ → ℝ := fun δ => δ ^ γ
  let u : ℝ → ℝ := fun δ => (a - σ * δ) ^ γ
  let s : ℝ → ℝ := fun δ => (b - (1 - σ) * δ) ^ γ
  have cd : ContinuousAt d 0 := Real.continuousAt_rpow_const _ _ (Or.inr h0.le)
  have cu : ContinuousAt u 0 := ContinuousAt.rpow_const (by fun_prop) (Or.inr h0.le)
  have cs : ContinuousAt s 0 := ContinuousAt.rpow_const (by fun_prop) (Or.inr h0.le)
  have d00 : d 0 = 0 := zero_rpow h0.ne'
  have u00 : u 0 = a ^ γ := by simp [u]
  have s00 : s 0 = b ^ γ := by simp [s]
  have uu : u 0 ≠ 0 := by rw [u00]; exact a0.ne'
  have ss : s 0 ≠ 0 := by rw [s00]; exact bb.ne'
  let pp : ℝ → ℝ := fun δ => σ ^ γ / (d δ * σ ^ γ + u δ)
  let qq : ℝ → ℝ := fun δ => (1 - σ) ^ γ / (d δ * (1 - σ) ^ γ + s δ)
  have cp : ContinuousAt pp 0 := continuousAt_const.div ((cd.mul continuousAt_const).add cu) (by change d 0 * σ ^ γ + u 0 ≠ 0; rw [d00, zero_mul, zero_add]; exact uu)
  have cq : ContinuousAt qq 0 := continuousAt_const.div ((cd.mul continuousAt_const).add cs) (by change d 0 * (1 - σ) ^ γ + s 0 ≠ 0; rw [d00, zero_mul, zero_add]; exact ss)
  let lam : ℝ → ℝ := fun δ => pp δ * (1 - d δ * qq δ) * A1 + (1 - d δ * pp δ) * qq δ * C0 + d δ * (pp δ * qq δ) * V
  have cl : ContinuousAt lam 0 := ((((cp.mul (continuousAt_const.sub (cd.mul cq))).mul continuousAt_const)).add
    (((continuousAt_const.sub (cd.mul cp)).mul cq).mul continuousAt_const)).add ((cd.mul (cp.mul cq)).mul continuousAt_const)
  have l00 : lam 0 = F := by
    simp only [lam, pp, qq, d00, u00, s00, zero_mul, zero_add, sub_zero, one_mul, mul_one, add_zero, hFd]; ring
  let Br : ℝ → ℝ := fun δ => L * δ * (1 / u δ + 1 / s δ) + (A1 * (γ * α) / u δ - C0 * (γ * β) * s δ / (d δ + s δ) ^ 2 + |V - A1 - C0| * d δ * ((α + β) / (u δ * s δ)))
  have cB : ContinuousAt Br 0 := by
    refine ((continuousAt_const.mul continuousAt_id).mul ((continuousAt_const.div cu uu).add (continuousAt_const.div cs ss))).add ?_
    refine ((continuousAt_const.div cu uu).sub ((continuousAt_const.mul cs).div ((cd.add cs).pow 2) ?_)).add ((continuousAt_const.mul cd).mul (continuousAt_const.div (cu.mul cs) (mul_ne_zero uu ss)))
    change (d 0 + s 0) ^ 2 ≠ 0; rw [d00, zero_add]; exact pow_ne_zero 2 ss
  have B00 : Br 0 < 0 := by
    simp only [Br, d00, u00, s00, zero_mul, zero_add, mul_zero, add_zero]
    have e1 : A1 * (γ * α) / a ^ γ = γ * (A1 / a ^ γ * α) := by ring
    have e2 : C0 * (γ * β) * b ^ γ / (b ^ γ) ^ 2 = γ * (C0 / b ^ γ * β) := by field_simp
    rw [e1, e2]
    have := mul_lt_mul_of_pos_left hs h0; linarith
  let Er : ℝ → ℝ := fun δ => |(A0 + η) / u δ - A0 / a ^ γ| + |(B0 + η) / s δ - B0 / b ^ γ| + V * d δ / (u δ * s δ)
  have cE : ContinuousAt Er 0 := by
    refine (ContinuousAt.add ?_ ?_).add ((continuousAt_const.mul cd).div (cu.mul cs) (mul_ne_zero uu ss))
    · exact ((continuousAt_const.div cu uu).sub continuousAt_const).abs
    · exact ((continuousAt_const.div cs ss).sub continuousAt_const).abs
  have E00 : Er 0 = μ / 4 := by
    simp only [Er, d00, u00, s00, mul_zero, zero_div, add_zero]
    rw [← sub_div, ← sub_div, add_sub_cancel_left, add_sub_cancel_left, abs_of_pos (by positivity), abs_of_pos (by positivity), ηe]
  let Cc : ℝ → ℝ := fun δ => 1 / u δ * ((a - σ * δ + δ) ^ γ / ((a - σ * δ + δ) ^ γ + s δ))
  have cw : ContinuousAt (fun δ : ℝ => (a - σ * δ + δ) ^ γ) 0 := ContinuousAt.rpow_const (by fun_prop) (Or.inr h0.le)
  have cC : ContinuousAt Cc 0 := (continuousAt_const.div cu uu).mul (cw.div (cw.add cs) (by simp only [mul_zero, sub_zero, add_zero, s00]; positivity))
  have hR' : 1 / (a ^ γ + b ^ γ) < F := by
    refine lt_of_le_of_lt ?_ hR
    cases w
    · change 1 / (a ^ γ + b ^ γ) ≤ 1 / b ^ γ; exact one_div_le_one_div_of_le bb (by linarith)
    · change 1 / (a ^ γ + b ^ γ) ≤ 1 / a ^ γ; exact one_div_le_one_div_of_le a0 (by linarith)
  have C00 : Cc 0 < F := by
    refine lt_of_le_of_lt (le_of_eq ?_) hR'
    simp only [Cc, u00, s00, mul_zero, sub_zero, add_zero]
    field_simp
  let Cd : ℝ → ℝ := fun δ => 1 / s δ * ((b - (1 - σ) * δ + δ) ^ γ / ((b - (1 - σ) * δ + δ) ^ γ + u δ))
  have cw' : ContinuousAt (fun δ : ℝ => (b - (1 - σ) * δ + δ) ^ γ) 0 := ContinuousAt.rpow_const (by fun_prop) (Or.inr h0.le)
  have cD : ContinuousAt Cd 0 := (continuousAt_const.div cs ss).mul (cw'.div (cw'.add cu) (by simp only [mul_zero, sub_zero, add_zero, u00]; positivity))
  have D00 : Cd 0 < F := by
    refine lt_of_le_of_lt (le_of_eq ?_) hR'
    simp only [Cd, u00, s00, mul_zero, sub_zero, add_zero]
    field_simp; ring
  let Sc : ℝ → ℝ := fun δ => 1 / (bif w then u δ else s δ)
  have cSc : ContinuousAt Sc 0 := by
    cases w
    · exact continuousAt_const.div cs ss
    · exact continuousAt_const.div cu uu
  have Sc0 : Sc 0 < F := by
    refine lt_of_le_of_lt (le_of_eq ?_) hR
    cases w <;> simp only [Sc, s00, u00, cond_true, cond_false]
  have cr : ContinuousAt (fun δ : ℝ => δ ^ (1 - γ)) 0 := Real.continuousAt_rpow_const _ _ (Or.inr (by linarith))
  have F0 : 0 < F := lt_trans (by positivity) hR'
  have r00 : (fun δ : ℝ => δ ^ (1 - γ)) 0 < F := by simp only [zero_rpow (by linarith : 1 - γ ≠ 0)]; exact F0
  have ev := ((cB.eventually_lt continuousAt_const B00).and ((ContinuousAt.eventually_lt (cE.add continuousAt_const) cl (g := lam) (by rw [l00, E00]; linarith : Er 0 + (F - μ) < lam 0)).and
    ((cC.eventually_lt cl (by rw [l00]; exact C00)).and ((cD.eventually_lt cl (by rw [l00]; exact D00)).and ((cSc.eventually_lt cl (by rw [l00]; exact Sc0)).and
      (cr.eventually_lt cl (by rw [l00]; exact r00)))))))
  obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff.1 ev
  set δ := min (r / 2) (min (δ1 / 2) (min (a / 2) (b / 2))) with hδ
  have δ0 : 0 < δ := by positivity
  have m1 := min_le_left (r / 2) (min (δ1 / 2) (min (a / 2) (b / 2)))
  have m2 := (min_le_right (r / 2) (min (δ1 / 2) (min (a / 2) (b / 2)))).trans (min_le_left _ _)
  have m3 := (min_le_right (r / 2) (min (δ1 / 2) (min (a / 2) (b / 2)))).trans ((min_le_right _ _).trans (min_le_left _ _))
  have m4 := (min_le_right (r / 2) (min (δ1 / 2) (min (a / 2) (b / 2)))).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨H1, H2, H3, H3', H4, H5⟩ := H (y := δ) (by rw [Real.dist_eq, sub_zero, abs_of_pos δ0]; linarith)
  clear_value δ
  have n1 : σ * δ < a := by nlinarith
  have n2 : (1 - σ) * δ < b := by nlinarith
  have dp : 0 < d δ := rpow_pos_of_pos δ0 γ
  have up : 0 < u δ := rpow_pos_of_pos (by linarith) γ
  have sp : 0 < s δ := rpow_pos_of_pos (by linarith) γ
  have z0 : (σ * δ) ^ γ = σ ^ γ * d δ := mul_rpow hσ.le δ0.le
  have w0 : (δ - σ * δ) ^ γ = (1 - σ) ^ γ * d δ := by rw [show δ - σ * δ = (1 - σ) * δ by ring]; exact mul_rpow ρ0.le δ0.le
  have eT : vl γ (a - σ * δ) (b - (1 - σ) * δ) (σ * δ) (δ - σ * δ) A1 C0 V = d δ * lam δ := by
    have q1 : win (tullock γ) (σ * δ) (a - σ * δ) = d δ * pp δ := by
      rw [twin, z0]; change σ ^ γ * d δ / (σ ^ γ * d δ + u δ) = d δ * (σ ^ γ / (d δ * σ ^ γ + u δ)); rw [mul_comm (σ ^ γ) (d δ)]; ring
    have q2 : win (tullock γ) (δ - σ * δ) (b - (1 - σ) * δ) = d δ * qq δ := by
      rw [twin, w0]; change (1 - σ) ^ γ * d δ / ((1 - σ) ^ γ * d δ + s δ) = d δ * ((1 - σ) ^ γ / (d δ * (1 - σ) ^ γ + s δ)); rw [mul_comm ((1 - σ) ^ γ) (d δ)]; ring
    unfold vl; rw [q1, q2]; simp only [lam]; ring
  have T0 : σ * δ / δ = σ := by field_simp
  have T1 : (δ - σ * δ) / δ = 1 - σ := by field_simp
  refine ⟨δ, δ0, by linarith, n1, n2, ⟨δ0, by linarith, by linarith, by positivity, by nlinarith, A1p, hC, by linarith, by linarith, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [T0, T1]; exact H1
  · rw [eT]; exact mul_lt_mul_of_pos_left H2 dp
  · rw [eT]
    have : δ = d δ * δ ^ (1 - γ) := by simp only [d]; rw [← rpow_add δ0]; simp
    calc δ = d δ * δ ^ (1 - γ) := this
      _ < d δ * lam δ := mul_lt_mul_of_pos_left H5 dp
  · rw [eT]
    have key : win (tullock γ) δ (bif w then a - σ * δ else b - (1 - σ) * δ) ≤ d δ * (1 / (bif w then u δ else s δ)) := by
      cases w
      · change win (tullock γ) δ (b - (1 - σ) * δ) ≤ d δ * (1 / s δ)
        rw [twin, mul_one_div]; exact div_le_div_of_nonneg_left dp.le sp (by change s δ ≤ d δ + s δ; linarith)
      · change win (tullock γ) δ (a - σ * δ) ≤ d δ * (1 / u δ)
        rw [twin, mul_one_div]; exact div_le_div_of_nonneg_left dp.le up (by change u δ ≤ d δ + u δ; linarith)
    exact key.trans_lt (mul_lt_mul_of_pos_left H4 dp)
  · rw [eT]
    cases w
    · change win (tullock γ) δ (a - σ * δ) * win (tullock γ) (a - σ * δ + δ) (b - (1 - σ) * δ) < _
      have : win (tullock γ) δ (a - σ * δ) ≤ d δ * (1 / u δ) := by
        rw [twin, mul_one_div]; exact div_le_div_of_nonneg_left dp.le up (by change u δ ≤ d δ + u δ; linarith)
      have w : 0 ≤ win (tullock γ) (a - σ * δ + δ) (b - (1 - σ) * δ) := win_nonneg (by linarith) (by linarith)
      refine (mul_le_mul_of_nonneg_right this w).trans_lt ?_
      rw [mul_assoc]; exact mul_lt_mul_of_pos_left H3 dp
    · change win (tullock γ) δ (b - (1 - σ) * δ) * win (tullock γ) (b - (1 - σ) * δ + δ) (a - σ * δ) < _
      have : win (tullock γ) δ (b - (1 - σ) * δ) ≤ d δ * (1 / s δ) := by
        rw [twin, mul_one_div]; exact div_le_div_of_nonneg_left dp.le sp (by change s δ ≤ d δ + s δ; linarith)
      have w : 0 ≤ win (tullock γ) (b - (1 - σ) * δ + δ) (a - σ * δ) := win_nonneg (by linarith) (by linarith)
      refine (mul_le_mul_of_nonneg_right this w).trans_lt ?_
      rw [mul_assoc]; exact mul_lt_mul_of_pos_left H3' dp

end

end SR06
