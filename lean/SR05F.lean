/- SR05F: the loss of the middle ruler, plan by plan, is nearly least only near two halves. -/
import SR05E
import SR05C

open Set Real

namespace SR05

variable {γ : ℝ}

/-- `Ph`, continuous everywhere. -/
noncomputable def Pc (γ y : ℝ) : ℝ := 1 / max (gg γ y) 1

theorem Pc_eq (h0 : 0 < γ) (h1 : γ < 1) {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) : Pc γ y = Ph γ y := by
  unfold Pc Ph; rw [max_eq_left (gg_ge h0 h1 hy)]

theorem Pc_cont (h0 : 0 < γ) : Continuous (Pc γ) :=
  continuous_const.div ((gg_cont h0).max continuous_const) fun _ => (lt_of_lt_of_le one_pos (le_max_right _ _)).ne'

/-- What the middle ruler loses with armies `B0, B1, B2` against him at the end, when `r0, r1, r2` of them were there before. -/
noncomputable def loss3 (γ q0 q1 q2 B0 B1 B2 u0 u1 u2 u3 u4 u5 : ℝ) : ℝ :=
  q0 * q1 * q2 * (B0 + B1 + B2) + ((1 - q0) * (1 - q1) * q2 * ph γ B2 + (1 - q0) * q1 * (1 - q2) * ph γ B1 + q0 * (1 - q1) * (1 - q2) * ph γ B0) +
    ((1 - q0) * q1 * q2 * (low γ B1 B2 u3 + low γ B2 B1 u5) + q0 * (1 - q1) * q2 * (low γ B0 B2 u1 + low γ B2 B0 u4) + q0 * q1 * (1 - q2) * (low γ B0 B1 u0 + low γ B1 B0 u2))

/-- One neighbour's share. -/
theorem share (h0 : 0 < γ) {r B e x : ℝ} (hr : 0 < r) (hB : 0 < B) (he : r ^ γ = x * e) (qj qk Bj Bk uj uk : ℝ) :
    ph γ (r / B) * ((1 - qj) * (1 - qk) * ph γ B + qj * (1 - qk) * low γ B Bj uj + qk * (1 - qj) * low γ B Bk uk + qj * qk * B) =
      e * (x * (Ph γ (r / B) * T qj qk (Ph γ B) (ph γ Bj) (ph γ Bk) (Ph γ uj * Ph γ (B / uj)) (Ph γ uk * Ph γ (B / uk)) (B ^ (1 - γ)))) := by
  have p := rpow_pos_of_pos hB γ
  have e1 : ph γ (r / B) * B ^ γ = x * e * Ph γ (r / B) := by
    unfold ph; rw [div_rpow hr.le hB.le, he]; field_simp
  have e2 : B = B ^ γ * B ^ (1 - γ) := by rw [← rpow_add hB]; simp
  have l : ∀ Z u, low γ B Z u = B ^ γ * ((1 - ph γ Z) / 2 * (Ph γ u * Ph γ (B / u) + Ph γ B)) := fun Z u => by unfold low ph; ring
  rw [l, l, show ph γ B = B ^ γ * Ph γ B from rfl]
  calc _ = ph γ (r / B) * B ^ γ * ((1 - qj) * (1 - qk) * Ph γ B + qj * (1 - qk) * ((1 - ph γ Bj) / 2 * (Ph γ uj * Ph γ (B / uj) + Ph γ B)) +
        qk * (1 - qj) * ((1 - ph γ Bk) / 2 * (Ph γ uk * Ph γ (B / uk) + Ph γ B))) + ph γ (r / B) * (qj * qk * B) := by ring
    _ = ph γ (r / B) * B ^ γ * ((1 - qj) * (1 - qk) * Ph γ B + qj * (1 - qk) * ((1 - ph γ Bj) / 2 * (Ph γ uj * Ph γ (B / uj) + Ph γ B)) +
        qk * (1 - qj) * ((1 - ph γ Bk) / 2 * (Ph γ uk * Ph γ (B / uk) + Ph γ B))) + ph γ (r / B) * (qj * qk * (B ^ γ * B ^ (1 - γ))) := by rw [← e2]
    _ = ph γ (r / B) * B ^ γ * T qj qk (Ph γ B) (ph γ Bj) (ph γ Bk) (Ph γ uj * Ph γ (B / uj)) (Ph γ uk * Ph γ (B / uk)) (B ^ (1 - γ)) := by unfold T; ring
    _ = _ := by rw [e1]; ring

theorem loss3_eq (h0 : 0 < γ) {ε J e B0 B1 B2 : ℝ} (hε : 0 < ε) (hJ : 0 < J) (he : e = ε ^ γ) (hB0 : 0 < B0) (hB1 : 0 < B1) (hB2 : 0 < B2) (u0 u1 u2 u3 u4 u5 : ℝ) :
    loss3 γ (ph γ (ε / B0)) (ph γ (ε / B1)) (ph γ (J / B2)) B0 B1 B2 u0 u1 u2 u3 u4 u5 =
      e * (Ph γ (ε / B0) * T (ph γ (ε / B1)) (ph γ (J / B2)) (Ph γ B0) (ph γ B1) (ph γ B2) (Ph γ u0 * Ph γ (B0 / u0)) (Ph γ u1 * Ph γ (B0 / u1)) (B0 ^ (1 - γ)) +
      Ph γ (ε / B1) * T (ph γ (ε / B0)) (ph γ (J / B2)) (Ph γ B1) (ph γ B0) (ph γ B2) (Ph γ u2 * Ph γ (B1 / u2)) (Ph γ u3 * Ph γ (B1 / u3)) (B1 ^ (1 - γ)) +
      J ^ γ / e * (Ph γ (J / B2) * T (ph γ (ε / B0)) (ph γ (ε / B1)) (Ph γ B2) (ph γ B0) (ph γ B1) (Ph γ u4 * Ph γ (B2 / u4)) (Ph γ u5 * Ph γ (B2 / u5)) (B2 ^ (1 - γ)))) := by
  have e0 : 0 < e := by rw [he]; exact rpow_pos_of_pos hε γ
  have s0 := share (x := 1) (e := e) h0 hε hB0 (by rw [he, one_mul]) (ph γ (ε / B1)) (ph γ (J / B2)) B1 B2 u0 u1
  have s1 := share (x := 1) (e := e) h0 hε hB1 (by rw [he, one_mul]) (ph γ (ε / B0)) (ph γ (J / B2)) B0 B2 u2 u3
  have s2 := share (x := J ^ γ / e) (e := e) h0 hJ hB2 (by field_simp) (ph γ (ε / B0)) (ph γ (ε / B1)) B0 B1 u4 u5
  unfold loss3
  linear_combination s0 + s1 + s2

/-- **Nearly best plans are near two halves.** -/
theorem near_base (h0 : 0 < γ) (h1 : γ < 1) {r : ℝ} (hr : 0 < r) : ∃ η > 0, ∀ ε J B0 B1 B2 u0 u1 u2 u3 u4 u5 : ℝ, 0 < ε → ε < η → 0 < J → J < η →
    |J ^ γ / ε ^ γ - b0 γ| < η → ε ≤ B0 → ε ≤ B1 → J ≤ B2 → B0 + B1 + B2 = 1 → u0 ∈ Icc B0 1 → u1 ∈ Icc B0 1 → u2 ∈ Icc B1 1 → u3 ∈ Icc B1 1 → u4 ∈ Icc B2 1 → u5 ∈ Icc B2 1 →
    loss3 γ (ph γ (ε / B0)) (ph γ (ε / B1)) (ph γ (J / B2)) B0 B1 B2 u0 u1 u2 u3 u4 u5 < (2 * kk γ + η) * ε ^ γ →
    |B0 - 1 / 2| < r ∧ |B1 - 1 / 2| < r ∧ |J / B2 - 1| < r := by
  have bp := b0_pos h0 h1
  have hP := Pc_cont h0
  have cp : Continuous fun t : ℝ => t ^ γ := continuous_rpow_const h0.le
  have cr : Continuous fun t : ℝ => t ^ (1 - γ) := continuous_rpow_const (by linarith)
  have hQ : Continuous fun t : ℝ => t ^ γ * Pc γ t := cp.mul hP
  have cont : Continuous fun p : Pt => LBf (Pc γ) (fun t => t ^ γ * Pc γ t) (fun t => t ^ (1 - γ)) p - 2 * kk γ := (LBf_cont hP hQ cr).sub continuous_const
  have cg : Continuous fun p : Pt => p.1 0 * p.2.1 0 + p.1 1 * p.2.1 1 + p.1 2 * p.2.1 2 + |p.2.2.2.2 - b0 γ| := by fun_prop
  have oU : IsOpen {p : Pt | |p.2.1 0 - 1 / 2| < r ∧ |p.2.1 1 - 1 / 2| < r ∧ |p.1 2 - 1| < r} := by
    refine IsOpen.and (isOpen_lt (by fun_prop) (by fun_prop)) (IsOpen.and (isOpen_lt (by fun_prop) (by fun_prop)) (isOpen_lt (by fun_prop) (by fun_prop)))
  obtain ⟨η, η0, hη⟩ := compact_sep Pts_compact oU cont.continuousOn cg.continuousOn (fun p hp => by
      obtain ⟨⟨lo, -⟩, -⟩ := hp
      have a := lo.1; have b := lo.2.1
      have := mul_nonneg (a 0) (b 0); have := mul_nonneg (a 1) (b 1); have := mul_nonneg (a 2) (b 2)
      simp only [Pi.zero_apply, Prod.fst_zero, Prod.snd_zero] at *
      positivity) (fun p hp hg hf => by
      obtain ⟨⟨lo, hi⟩, s, ⟨e0, e1⟩, ⟨e2, e3⟩, e4, e5⟩ := hp
      have my : ∀ i, p.1 i ∈ Icc (0:ℝ) 1 := fun i => ⟨lo.1 i, hi.1 i⟩
      have mB : ∀ i, p.2.1 i ∈ Icc (0:ℝ) 1 := fun i => ⟨lo.2.1 i, hi.2.1 i⟩
      have mu : ∀ i, p.2.2.1 i ∈ Icc (0:ℝ) 1 := fun i => ⟨lo.2.2.1 i, hi.2.2.1 i⟩
      have mv : ∀ i, p.2.2.2.1 i ∈ Icc (0:ℝ) 1 := fun i => ⟨lo.2.2.2.1 i, hi.2.2.2.1 i⟩
      have a0 := mul_nonneg (my 0).1 (mB 0).1; have a1 := mul_nonneg (my 1).1 (mB 1).1; have a2 := mul_nonneg (my 2).1 (mB 2).1
      have a3 := abs_nonneg (p.2.2.2.2 - b0 γ)
      have x0 : p.2.2.2.2 = b0 γ := by have : |p.2.2.2.2 - b0 γ| = 0 := by linarith
                                       linarith [abs_eq_zero.1 this]
      have key := lim_base h0 h1 (my 0) (my 1) (my 2) (mB 0) (mB 1) (mB 2) s (by linarith) (by linarith) (by linarith) (mu 0) (mv 0) e0 (mu 1) (mv 1) e1 (mu 2) (mv 2) e2
        (mu 3) (mv 3) e3 (mu 4) (mv 4) e4 (mu 5) (mv 5) e5 (by
          unfold LBf tmf at hf
          simp only [Pc_eq h0 h1 (my _), Pc_eq h0 h1 (mB _), Pc_eq h0 h1 (mu _), Pc_eq h0 h1 (mv _), x0] at hf
          unfold T ph
          linarith)
      obtain ⟨k1, k2, k3⟩ := key
      simp only [mem_ofPred_eq, k1, k2, k3, sub_self, abs_zero]
      exact ⟨hr, hr, hr⟩)
  refine ⟨min (η / 6) (1 / 6), by positivity, fun ε J B0 B1 B2 u0 u1 u2 u3 u4 u5 ε0 εη J0 Jη hx hB0 hB1 hB2 s hu0 hu1 hu2 hu3 hu4 hu5 hl => ?_⟩
  have m1 := min_le_left (η / 6) (1 / 6); have m2 := min_le_right (η / 6) (1 / 6)
  have B0p : 0 < B0 := by linarith
  have B1p : 0 < B1 := by linarith
  have B2p : 0 < B2 := by linarith
  have e0 : 0 < ε ^ γ := rpow_pos_of_pos ε0 γ
  have x0 : 0 ≤ J ^ γ / ε ^ γ := by positivity
  have x1 : J ^ γ / ε ^ γ ≤ 1 := by
    have : b0 γ ≤ 1 / 2 := by
      have q : kk γ ^ 2 ≤ Ph γ cc ^ 2 := pow_le_pow_left₀ kk_pos.le (Ph_ge h0 h1 cc_mem) 2
      unfold b0; nlinarith [sq_nonneg (kk γ - 1 / 2)]
    linarith [(abs_lt.1 hx).2]
  let p : Pt := (![ε / B0, ε / B1, J / B2], ![B0, B1, B2], ![u0, u1, u2, u3, u4, u5], ![B0 / u0, B0 / u1, B1 / u2, B1 / u3, B2 / u4, B2 / u5], J ^ γ / ε ^ γ)
  have d : ∀ {r B : ℝ}, 0 < r → r ≤ B → r / B ∈ Icc (0:ℝ) 1 := fun {r B} hr h => ⟨by have := hr.trans_le h; positivity, by rw [div_le_one (hr.trans_le h)]; exact h⟩
  have du : ∀ {B u : ℝ}, 0 < B → u ∈ Icc B 1 → B / u ∈ Icc (0:ℝ) 1 ∧ u ∈ Icc (0:ℝ) 1 ∧ u * (B / u) = B := fun {B u} hB h =>
    ⟨d hB h.1, ⟨hB.le.trans h.1, h.2⟩, by have : u ≠ 0 := (hB.trans_le h.1).ne'
                                          field_simp⟩
  have y0 := d ε0 hB0; have y1 := d ε0 hB1; have y2 := d J0 hB2
  have b0' : B0 ∈ Icc (0:ℝ) 1 := ⟨B0p.le, by linarith⟩
  have b1' : B1 ∈ Icc (0:ℝ) 1 := ⟨B1p.le, by linarith⟩
  have b2' : B2 ∈ Icc (0:ℝ) 1 := ⟨B2p.le, by linarith⟩
  obtain ⟨v0, w0, z0⟩ := du B0p hu0; obtain ⟨v1, w1, z1⟩ := du B0p hu1; obtain ⟨v2, w2, z2⟩ := du B1p hu2; obtain ⟨v3, w3, z3⟩ := du B1p hu3
  obtain ⟨v4, w4, z4⟩ := du B2p hu4; obtain ⟨v5, w5, z5⟩ := du B2p hu5
  have hp : p ∈ Pts := by
    refine ⟨⟨⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, x0⟩, ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, x1⟩⟩, s, ⟨z0, z1⟩, ⟨z2, z3⟩, z4, z5⟩ <;> fin_cases i
    exacts [y0.1, y1.1, y2.1, b0'.1, b1'.1, b2'.1, w0.1, w1.1, w2.1, w3.1, w4.1, w5.1, v0.1, v1.1, v2.1, v3.1, v4.1, v5.1,
      y0.2, y1.2, y2.2, b0'.2, b1'.2, b2'.2, w0.2, w1.2, w2.2, w3.2, w4.2, w5.2, v0.2, v1.2, v2.2, v3.2, v4.2, v5.2]
  have := hη p hp (by
    show ε / B0 * B0 + ε / B1 * B1 + J / B2 * B2 + |J ^ γ / ε ^ γ - b0 γ| < η
    rw [div_mul_cancel₀ _ B0p.ne', div_mul_cancel₀ _ B1p.ne', div_mul_cancel₀ _ B2p.ne']
    linarith) (by
    rw [loss3_eq h0 ε0 J0 rfl B0p B1p B2p, mul_comm] at hl
    have hl := lt_of_mul_lt_mul_right hl e0.le
    have : LBf (Pc γ) (fun t => t ^ γ * Pc γ t) (fun t => t ^ (1 - γ)) p = Ph γ (ε / B0) * T (ph γ (ε / B1)) (ph γ (J / B2)) (Ph γ B0) (ph γ B1) (ph γ B2) (Ph γ u0 * Ph γ (B0 / u0)) (Ph γ u1 * Ph γ (B0 / u1)) (B0 ^ (1 - γ)) +
      Ph γ (ε / B1) * T (ph γ (ε / B0)) (ph γ (J / B2)) (Ph γ B1) (ph γ B0) (ph γ B2) (Ph γ u2 * Ph γ (B1 / u2)) (Ph γ u3 * Ph γ (B1 / u3)) (B1 ^ (1 - γ)) +
      J ^ γ / ε ^ γ * (Ph γ (J / B2) * T (ph γ (ε / B0)) (ph γ (ε / B1)) (Ph γ B2) (ph γ B0) (ph γ B1) (Ph γ u4 * Ph γ (B2 / u4)) (Ph γ u5 * Ph γ (B2 / u5)) (B2 ^ (1 - γ))) := by
      show Pc γ (ε / B0) * tmf (Pc γ) (fun t => t ^ γ * Pc γ t) (fun t => t ^ (1 - γ)) (ε / B1) (J / B2) B0 B1 B2 (Pc γ u0 * Pc γ (B0 / u0)) (Pc γ u1 * Pc γ (B0 / u1)) +
        Pc γ (ε / B1) * tmf (Pc γ) (fun t => t ^ γ * Pc γ t) (fun t => t ^ (1 - γ)) (ε / B0) (J / B2) B1 B0 B2 (Pc γ u2 * Pc γ (B1 / u2)) (Pc γ u3 * Pc γ (B1 / u3)) +
        J ^ γ / ε ^ γ * (Pc γ (J / B2) * tmf (Pc γ) (fun t => t ^ γ * Pc γ t) (fun t => t ^ (1 - γ)) (ε / B0) (ε / B1) B2 B0 B1 (Pc γ u4 * Pc γ (B2 / u4)) (Pc γ u5 * Pc γ (B2 / u5))) = _
      unfold tmf T ph
      simp only [Pc_eq h0 h1 y0, Pc_eq h0 h1 y1, Pc_eq h0 h1 y2, Pc_eq h0 h1 b0', Pc_eq h0 h1 b1', Pc_eq h0 h1 b2', Pc_eq h0 h1 v0, Pc_eq h0 h1 v1, Pc_eq h0 h1 v2, Pc_eq h0 h1 v3,
        Pc_eq h0 h1 v4, Pc_eq h0 h1 v5, Pc_eq h0 h1 w0, Pc_eq h0 h1 w1, Pc_eq h0 h1 w2, Pc_eq h0 h1 w3, Pc_eq h0 h1 w4, Pc_eq h0 h1 w5]
    show LBf (Pc γ) (fun t => t ^ γ * Pc γ t) (fun t => t ^ (1 - γ)) p - 2 * kk γ < η
    rw [this]; linarith)
  exact this

end SR05
