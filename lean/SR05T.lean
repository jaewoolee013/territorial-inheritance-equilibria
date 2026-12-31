/- SR05T: Lipschitz bounds at one point, and the payoffs near the tie for a fixed small army `ε`. -/
import SR05S

open Finset

set_option linter.unusedSectionVars false

namespace SR05

open Real SR03 SR04 Filter Topology
open SR01 hiding stk
open Set (Icc)

variable {γ B C X Y Z ε J x : ℝ} {f g F : ℝ → ℝ}

/-- `f` grows at most linearly at the point `x`. -/
def Lp (f : ℝ → ℝ) (x : ℝ) : Prop := (fun y => f y - f x) =O[𝓝 x] fun y => y - x

theorem Lp.cont (h : Lp f x) : Tendsto f (𝓝 x) (𝓝 (f x)) := by
  have : Tendsto (fun y : ℝ => y - x) (𝓝 x) (𝓝 0) := by
    have c : Continuous fun y : ℝ => y - x := by fun_prop
    have := c.tendsto x
    rwa [sub_self] at this
  have := (h.trans_tendsto this).add_const (f x)
  simpa using this

theorem Lp.const (a : ℝ) : Lp (fun _ => a) x := by
  unfold Lp; simp only [sub_self]; exact Asymptotics.isBigO_zero _ _

theorem Lp.id : Lp (fun y => y) x := Asymptotics.isBigO_refl _ _

theorem Lp.add (hf : Lp f x) (hg : Lp g x) : Lp (fun y => f y + g y) x := by
  refine (Asymptotics.IsBigO.add hf hg).congr_left fun y => ?_; ring

theorem Lp.sub (hf : Lp f x) (hg : Lp g x) : Lp (fun y => f y - g y) x := by
  refine (Asymptotics.IsBigO.sub hf hg).congr_left fun y => ?_; ring

theorem Lp.mul (hf : Lp f x) (hg : Lp g x) : Lp (fun y => f y * g y) x := by
  have a : (fun y => (f y - f x) * g y) =O[𝓝 x] fun y => (y - x) * 1 := Asymptotics.IsBigO.mul hf (hg.cont.isBigO_one ℝ)
  have b : (fun y => f x * (g y - g x)) =O[𝓝 x] fun y => y - x := Asymptotics.IsBigO.const_mul_left hg _
  simp only [mul_one] at a
  refine (a.add b).congr_left fun y => ?_; ring

theorem Lp.comp (hF : DifferentiableAt ℝ F (f x)) (hf : Lp f x) : Lp (fun y => F (f y)) x := by
  have a := hF.isBigO_sub.comp_tendsto hf.cont
  exact a.trans hf

theorem Lp.rpow (hf : Lp f x) (h : 0 < f x) : Lp (fun y => f y ^ γ) x := Lp.comp (F := fun u => u ^ γ) (Real.differentiableAt_rpow_const_of_ne γ h.ne') hf

theorem Lp.div (hf : Lp f x) (hg : Lp g x) (h : 0 < g x) : Lp (fun y => f y / g y) x := by
  have := hf.mul (Lp.comp (F := fun u => u⁻¹) (differentiableAt_inv h.ne') hg)
  simpa only [div_eq_mul_inv] using this

theorem Lp.pow (hf : Lp f x) (n : ℕ) : Lp (fun y => f y ^ n) x := Lp.comp (F := fun u => u ^ n) (by fun_prop) hf

/-- The bound in numbers. -/
theorem Lp.num (h : Lp f x) : ∃ L > 0, ∃ r > 0, ∀ y, |y - x| < r → |f y - f x| ≤ L * |y - x| := by
  obtain ⟨L, hL, H⟩ := h.exists_pos
  obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff.1 H.bound
  exact ⟨L, hL, r, hr, fun y hy => by have := H (y := y) (by rwa [Real.dist_eq]); simpa [Real.norm_eq_abs] using this⟩

theorem Lp.of_num {L r : ℝ} (hr : 0 < r) (h : ∀ y, |y - x| < r → |f y - f x| ≤ L * |y - x|) : Lp f x := by
  refine Asymptotics.IsBigO.of_bound L (Metric.eventually_nhds_iff.2 ⟨r, hr, fun y hy => ?_⟩)
  rw [Real.dist_eq] at hy; simpa [Real.norm_eq_abs] using h y hy

section
variable (h0 : 0 < γ) (h1 : γ < 1)
include h0 h1

theorem Lp.Ph (hf : Lp f x) (a : 0 < f x) (b : f x < 1) : Lp (fun y => Ph γ (f y)) x := by
  unfold SR05.Ph gg
  exact (Lp.const 1).div ((hf.rpow a).add (((Lp.const 1).sub hf).rpow (by linarith))) (by
    have := rpow_pos_of_pos a γ; have := rpow_pos_of_pos (by linarith : 0 < 1 - f x) γ; positivity)

theorem Lp.ph (hf : Lp f x) (a : 0 < f x) (b : f x < 1) : Lp (fun y => ph γ (f y)) x := by
  unfold SR05.ph; exact (hf.rpow a).mul (Lp.Ph h0 h1 hf a b)

theorem Lp.lo (hf : Lp f x) (hg : Lp g x) (a : 0 < f x) (b : f x < g x) (c : g x < 1) : Lp (fun y => lo γ (f y) (g y)) x := by
  unfold SR05.lo
  exact (hf.rpow a).mul ((Lp.Ph h0 h1 (hf.div hg (a.trans b)) (div_pos a (a.trans b)) ((div_lt_one (a.trans b)).2 b)).mul (Lp.Ph h0 h1 hg (a.trans b) c))

/-- The best division between a half and dust. -/
theorem us_half_lp : ∃ r > 0, ∀ Cs : ℝ, 0 < Cs → Cs < r → Lp (fun C => us γ ((1 - C) / 2) C) Cs := by
  obtain ⟨L, hL, r, hr, H⟩ := half_lip h0 h1
  refine ⟨r / 2, by positivity, fun Cs hC hCr => ?_⟩
  have a1 : Lp (fun J => J ^ γ) Cs := Lp.id.rpow hC
  obtain ⟨L1, l1, r1, hr1, H1⟩ := a1.num
  refine Lp.of_num (L := L * (2 + L1)) (r := min r1 (min (r / 2) Cs)) (by positivity) fun C hCC => ?_
  have m1 := min_le_left r1 (min (r / 2) Cs); have m2 := (min_le_right r1 (min (r / 2) Cs)).trans (min_le_left _ _); have m3 := (min_le_right r1 (min (r / 2) Cs)).trans (min_le_right _ _)
  obtain ⟨b1, b2⟩ := abs_lt.1 hCC
  have k1 := H1 C (by linarith)
  have hd : ∀ C : ℝ, 0 < C → C < r → |(1 - C) / 2 - 1 / 2| < r := fun C h h' => by
    rw [show (1 - C) / 2 - 1 / 2 = -(C / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith
  have := H ((1 - Cs) / 2) Cs ((1 - C) / 2) C (hd _ hC (by linarith)) hC (by linarith) (hd _ (by linarith) (by linarith)) (by linarith) (by linarith)
  refine this.trans ?_
  rw [abs_sub_comm Cs C, abs_sub_comm (Cs ^ γ), show (1 - Cs) / 2 - (1 - C) / 2 = (C - Cs) / 2 by ring, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have := abs_nonneg (C - Cs)
  calc _ ≤ L * (|C - Cs| + |C - Cs| + L1 * |C - Cs|) := mul_le_mul_of_nonneg_left (by linarith) hL.le
    _ = _ := by ring

theorem vd_lp : ∃ r > 0, ∀ Cs : ℝ, 0 < Cs → Cs < r → Lp (vd γ) Cs ∧ 0 ≤ vd γ Cs ∧ vd γ Cs < ph γ Cs := by
  obtain ⟨r, hr, H⟩ := us_half_lp h0 h1
  refine ⟨min r (1 / 4), by positivity, fun Cs hC hCr => ?_⟩
  have m1 := min_le_left r (1 / 4); have m2 := min_le_right r (1 / 4)
  have u := H Cs hC (by linarith)
  obtain ⟨a1, a2⟩ := us_mem h0 h1 (B := (1 - Cs) / 2) (C := Cs) (by linarith) hC (by linarith)
  set u0 := us γ ((1 - Cs) / 2) Cs with hu0
  have u1 : 0 < u0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold vd
    exact ((Lp.lo h0 h1 Lp.id ((Lp.const 1).sub u) hC (by linarith) (by linarith)).add (Lp.ph h0 h1 Lp.id hC (by linarith))).div (Lp.const 2) (by norm_num)
  · have p := (ph_mem h0 h1 (y := Cs) ⟨hC.le, by linarith⟩).1
    have : 0 ≤ lo γ Cs (1 - u0) := by
      unfold lo
      have a := rpow_nonneg hC.le γ
      have b := Ph_pos h0 h1 (u := Cs / (1 - u0)) ⟨by have : 0 < 1 - u0 := by linarith
                                                      positivity, (div_le_one (by linarith)).2 (by linarith)⟩
      have c := Ph_pos h0 h1 (u := 1 - u0) ⟨by linarith, by linarith⟩
      positivity
    unfold vd; rw [← hu0]; linarith
  · have : lo γ Cs (1 - u0) < ph γ Cs := by
      have s := (tullock_tri h0 h1).step Cs u0 (1 - u0 - Cs) hC u1 (by linarith)
      have q : 0 < 1 - u0 := by linarith
      have e1 : win (tullock γ) Cs (1 - u0 - Cs) = (Cs / (1 - u0)) ^ γ * Ph γ (Cs / (1 - u0)) := by
        have a := rpow_pos_of_pos hC γ; have b := rpow_pos_of_pos (by linarith : 0 < 1 - u0 - Cs) γ; have d := rpow_pos_of_pos q γ
        unfold win Ph gg; simp only [tullock_app]
        rw [show 1 - Cs / (1 - u0) = (1 - u0 - Cs) / (1 - u0) by field_simp, div_rpow hC.le q.le, div_rpow (by linarith) q.le]
        field_simp
      have e2 : win (tullock γ) (Cs + (1 - u0 - Cs)) u0 = (1 - u0) ^ γ * Ph γ (1 - u0) := by
        rw [show Cs + (1 - u0 - Cs) = 1 - u0 by ring]; have := win_ph (γ := γ) q.le; rwa [sub_sub_cancel] at this
      have e3 : win (tullock γ) Cs (u0 + (1 - u0 - Cs)) = ph γ Cs := by rw [show u0 + (1 - u0 - Cs) = 1 - Cs by ring, win_ph hC.le]; rfl
      rw [e1, e2, e3, div_rpow hC.le q.le] at s
      have d := rpow_pos_of_pos q γ
      have : Cs ^ γ / (1 - u0) ^ γ * Ph γ (Cs / (1 - u0)) * ((1 - u0) ^ γ * Ph γ (1 - u0)) = lo γ Cs (1 - u0) := by unfold lo; field_simp
      rwa [this] at s
    unfold vd; rw [← hu0]; linarith

theorem qq_lp {ε Cs : ℝ} (hε : 0 < ε) (hC : 0 < Cs) (h : ε + ε + Cs < 1) : Lp (qq γ ε) Cs ∧ 0 < qq γ ε Cs ∧ qq γ ε Cs < 1 := by
  have e0 := rpow_pos_of_pos hε γ
  have b : 0 < (1 - Cs) / 2 - ε := by linarith
  have b0 := rpow_pos_of_pos b γ
  have a1 : Lp (fun C => ((1 - C) / 2 - ε) ^ γ) Cs := ((((Lp.const 1).sub Lp.id).div (Lp.const 2) (by norm_num)).sub (Lp.const ε)).rpow b
  refine ⟨?_, ?_, ?_⟩
  · unfold qq pr
    exact (Lp.const _).mul ((Lp.const 1).div ((Lp.const _).add a1) (by positivity))
  · unfold qq pr; positivity
  · unfold qq pr; rw [mul_one_div, div_lt_one (by positivity)]; linarith

theorem psi_lp : ∃ r > 0, ∀ ε Cs : ℝ, 0 < ε → ε < r → 0 < Cs → Cs < r → Lp (psi0 γ ε) Cs ∧ Lp (psi1 γ ε) Cs ∧ psi0 γ ε Cs < psi1 γ ε Cs ∧ 0 < psi1 γ ε Cs ∧
    psi0 γ ε Cs ≤ Cs ^ γ ∧ psi1 γ ε Cs ≤ Cs ^ γ := by
  obtain ⟨r, hr, H⟩ := vd_lp h0 h1
  refine ⟨min r (1 / 4), by positivity, fun ε Cs hε hεr hC hCr => ?_⟩
  have m1 := min_le_left r (1 / 4); have m2 := min_le_right r (1 / 4)
  obtain ⟨v1, v2, v3⟩ := H Cs hC (by linarith)
  obtain ⟨q1, q2, q3⟩ := qq_lp h0 h1 hε hC (by linarith)
  have p1 : Lp (ph γ) Cs := Lp.ph h0 h1 Lp.id hC (by linarith)
  have p0 : 0 < ph γ Cs := v2.trans_lt v3
  have pu : ph γ Cs ≤ Cs ^ γ := by
    unfold ph; exact mul_le_of_le_one_right (rpow_nonneg hC.le γ) (Ph_le h0 h1 ⟨hC.le, by linarith⟩)
  have w0 : 0 < 1 - qq γ ε Cs := by linarith
  have ub : psi1 γ ε Cs ≤ ph γ Cs := by
    unfold psi1
    have := mul_le_mul_of_nonneg_left v3.le (by positivity : 0 ≤ 2 * qq γ ε Cs * (1 - qq γ ε Cs))
    nlinarith
  have lt : psi0 γ ε Cs < psi1 γ ε Cs := by
    unfold psi0 psi1
    have := mul_lt_mul_of_pos_left v3 (by positivity : 0 < qq γ ε Cs ^ 2)
    nlinarith
  refine ⟨?_, ?_, lt, ?_, by linarith, by linarith⟩
  · unfold psi0
    exact ((((Lp.const 1).sub q1).pow 2).mul p1).add (((((Lp.const 2).mul q1).mul ((Lp.const 1).sub q1)).add (q1.pow 2)).mul v1)
  · unfold psi1
    exact ((((((Lp.const 1).sub q1).pow 2).mul p1)).add ((((Lp.const 2).mul q1).mul ((Lp.const 1).sub q1)).mul v1)).add ((q1.pow 2).mul p1)
  · unfold psi1
    have a1 := mul_pos (pow_pos w0 2) p0
    have a2 : 0 ≤ 2 * qq γ ε Cs * (1 - qq γ ε Cs) * vd γ Cs := by positivity
    have a3 : 0 ≤ qq γ ε Cs ^ 2 * ph γ Cs := by positivity
    linarith

end

end SR05
