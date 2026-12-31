/- SR05H: near two halves, the plan with equal halves is best. -/
import SR05G
import SR05D

open Set Real Filter Topology

namespace SR05

variable {γ : ℝ}

/-- Chance to lose a front against `ε` when the army there is `B` at the end, divided by `e`. -/
noncomputable def pr (γ B ε e : ℝ) : ℝ := 1 / (e + (B - ε) ^ γ)

/-- What a duel leaves to the army `C`, with `τ = C^γ`. -/
noncomputable def fC (γ C τ : ℝ) : ℝ := τ / (τ + (1 - C) ^ γ)

/-- What the attacked middle ruler leaves to `B` and `C` for the division `u`. -/
noncomputable def cutl (γ B u C τ : ℝ) : ℝ := B ^ γ * u ^ γ / (B ^ γ + (u - B) ^ γ) * Ph γ u + τ * ((1 - u) ^ γ / (τ + (1 - u - C) ^ γ) * Ph γ u)

/-- The loss with three rulers `1-B-C; C, B` when the middle one divides at `u`. -/
noncomputable def aa (γ B u C τ : ℝ) : ℝ := (cutl γ B u C τ + 1 - (1 - B - C) ^ γ / ((1 - B - C) ^ γ + B ^ γ) * ((1 - C) ^ γ / (τ + (1 - C) ^ γ))) / 2

/-- The loss without an attack on the third neighbour, apart from the duel at the end, divided by `e`. -/
noncomputable def S0 (γ Ba ua Bb ub ε e C τ : ℝ) : ℝ :=
  pr γ Ba ε e * aa γ Ba ua C τ + pr γ Bb ε e * aa γ Bb ub C τ - fC γ C τ * (pr γ Ba ε e + pr γ Bb ε e) + e * (1 + fC γ C τ) * (pr γ Ba ε e * pr γ Bb ε e) -
    e * (pr γ Ba ε e * pr γ Bb ε e) * (aa γ Ba ua C τ + aa γ Bb ub C τ)

/-- The loss when the third neighbour is beaten, divided by `e`. -/
noncomputable def S1 (γ Ba Bb ε e C τ : ℝ) : ℝ :=
  pr γ Ba ε e * fC γ Ba (Ba ^ γ) + pr γ Bb ε e * fC γ Bb (Bb ^ γ) - e * (pr γ Ba ε e * pr γ Bb ε e) * (fC γ Ba (Ba ^ γ) + fC γ Bb (Bb ^ γ)) +
    e * (pr γ Ba ε e * pr γ Bb ε e) * (1 - fC γ C τ)

theorem S0_symm (Ba ua Bb ub ε e C τ : ℝ) : S0 γ Ba ua Bb ub ε e C τ = S0 γ Bb ub Ba ua ε e C τ := by unfold S0; ring
theorem S1_symm (Ba Bb ε e C τ : ℝ) : S1 γ Ba Bb ε e C τ = S1 γ Bb Ba ε e C τ := by unfold S1; ring

/-! ### Smoothness -/

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g h k f1 f2 : E → ℝ} {a : E}

theorem pw_cd (hf : ContDiffAt ℝ 2 f a) (h : 0 < f a) (γ : ℝ) : ContDiffAt ℝ 2 (fun x => f x ^ γ) a := hf.rpow_const_of_ne h.ne'

theorem dv_cd (hf : ContDiffAt ℝ 2 f a) (hg : ContDiffAt ℝ 2 g a) (h : 0 < g a) : ContDiffAt ℝ 2 (fun x => f x / g x) a := hf.div hg h.ne'

theorem Ph_cd (hf : ContDiffAt ℝ 2 f a) (h : 0 < f a) (h' : f a < 1) : ContDiffAt ℝ 2 (fun x => Ph γ (f x)) a := by
  unfold Ph gg
  have p := rpow_pos_of_pos h γ; have q := rpow_pos_of_pos (by linarith : 0 < 1 - f a) γ
  exact dv_cd contDiffAt_const ((pw_cd hf h γ).add (pw_cd (contDiffAt_const.sub hf) (by linarith) γ)) (by positivity)

theorem pr_cd (hB : ContDiffAt ℝ 2 f a) (hε : ContDiffAt ℝ 2 g a) (he : ContDiffAt ℝ 2 h a) (p : g a < f a) (q : 0 ≤ h a) :
    ContDiffAt ℝ 2 (fun x => pr γ (f x) (g x) (h x)) a := by
  unfold pr
  have := rpow_pos_of_pos (sub_pos.2 p) γ
  exact dv_cd contDiffAt_const (he.add (pw_cd (hB.sub hε) (by linarith) γ)) (by linarith)

theorem fC_cd (hC : ContDiffAt ℝ 2 f a) (hτ : ContDiffAt ℝ 2 g a) (p : f a < 1) (q : 0 ≤ g a) : ContDiffAt ℝ 2 (fun x => fC γ (f x) (g x)) a := by
  unfold fC
  have := rpow_pos_of_pos (sub_pos.2 p) γ
  exact dv_cd hτ (hτ.add (pw_cd (contDiffAt_const.sub hC) (by linarith) γ)) (by linarith)

theorem cutl_cd (hB : ContDiffAt ℝ 2 f a) (hu : ContDiffAt ℝ 2 g a) (hC : ContDiffAt ℝ 2 h a) (hτ : ContDiffAt ℝ 2 k a) (b0 : 0 < f a) (bu : f a < g a)
    (uC : g a < 1 - h a) (c0 : 0 ≤ h a) (t0 : 0 ≤ k a) : ContDiffAt ℝ 2 (fun x => cutl γ (f x) (g x) (h x) (k x)) a := by
  unfold cutl
  have p1 := rpow_pos_of_pos b0 γ; have p2 := rpow_pos_of_pos (sub_pos.2 bu) γ
  have p3 := rpow_pos_of_pos (by linarith : 0 < 1 - g a - h a) γ
  have Pu := Ph_cd (γ := γ) hu (b0.trans bu) (by linarith)
  have hu' := contDiffAt_const (c := (1:ℝ)) |>.sub hu
  exact ((dv_cd ((pw_cd hB b0 γ).mul (pw_cd hu (b0.trans bu) γ)) ((pw_cd hB b0 γ).add (pw_cd (hu.sub hB) (by linarith) γ)) (by linarith)).mul Pu).add
    (hτ.mul ((dv_cd (pw_cd hu' (by linarith) γ) (hτ.add (pw_cd (hu'.sub hC) (by linarith) γ)) (by linarith)).mul Pu))

theorem aa_cd (hB : ContDiffAt ℝ 2 f a) (hu : ContDiffAt ℝ 2 g a) (hC : ContDiffAt ℝ 2 h a) (hτ : ContDiffAt ℝ 2 k a) (b0 : 0 < f a) (bu : f a < g a)
    (uC : g a < 1 - h a) (c0 : 0 ≤ h a) (t0 : 0 ≤ k a) : ContDiffAt ℝ 2 (fun x => aa γ (f x) (g x) (h x) (k x)) a := by
  unfold aa
  have p1 := rpow_pos_of_pos b0 γ
  have p3 := rpow_pos_of_pos (by linarith : 0 < 1 - f a - h a) γ
  have p4 := rpow_pos_of_pos (by linarith : 0 < 1 - h a) γ
  have hB' := (contDiffAt_const (c := (1:ℝ)) |>.sub hB).sub hC
  have hC' := contDiffAt_const (c := (1:ℝ)) |>.sub hC
  have q := dv_cd (pw_cd hB' (by linarith) γ) ((pw_cd hB' (by linarith) γ).add (pw_cd hB b0 γ)) (by linarith)
  have r := dv_cd (pw_cd hC' (by linarith) γ) (hτ.add (pw_cd hC' (by linarith) γ)) (by linarith)
  exact (((cutl_cd hB hu hC hτ b0 bu uC c0 t0).add contDiffAt_const).sub (q.mul r)).div_const 2

end

abbrev E7 := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ
abbrev E5 := ℝ × ℝ × ℝ × ℝ × ℝ

/-- `S0` in the coordinates `y, ua, ub, ε, e, C, τ`. -/
noncomputable def F0 (γ : ℝ) (p : E7) : ℝ :=
  S0 γ (1 / 2 - p.2.2.2.2.2.1 / 2 + p.1) p.2.1 (1 / 2 - p.2.2.2.2.2.1 / 2 - p.1) p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2

noncomputable def F1 (γ : ℝ) (p : E5) : ℝ := S1 γ (1 / 2 - p.2.2.2.1 / 2 + p.1) (1 / 2 - p.2.2.2.1 / 2 - p.1) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2

noncomputable def a7 : E7 := (0, cc, cc, 0, 0, 0, 0)

theorem F0_cd : ContDiffAt ℝ 2 (F0 γ) a7 := by
  have h1 := cc_half; have h2 := cc_lt
  have c1 : ContDiffAt ℝ 2 (fun p : E7 => 1 / 2 - p.2.2.2.2.2.1 / 2 + p.1) a7 := by fun_prop
  have c2 : ContDiffAt ℝ 2 (fun p : E7 => 1 / 2 - p.2.2.2.2.2.1 / 2 - p.1) a7 := by fun_prop
  have c3 : ContDiffAt ℝ 2 (fun p : E7 => p.2.1) a7 := by fun_prop
  have c4 : ContDiffAt ℝ 2 (fun p : E7 => p.2.2.1) a7 := by fun_prop
  have c5 : ContDiffAt ℝ 2 (fun p : E7 => p.2.2.2.1) a7 := by fun_prop
  have c6 : ContDiffAt ℝ 2 (fun p : E7 => p.2.2.2.2.1) a7 := by fun_prop
  have c7 : ContDiffAt ℝ 2 (fun p : E7 => p.2.2.2.2.2.1) a7 := by fun_prop
  have c8 : ContDiffAt ℝ 2 (fun p : E7 => p.2.2.2.2.2.2) a7 := by fun_prop
  have pa := pr_cd (γ := γ) c1 c5 c6 (by simp [a7]) (by simp [a7])
  have pb := pr_cd (γ := γ) c2 c5 c6 (by simp [a7]) (by simp [a7])
  have aa1 := aa_cd (γ := γ) c1 c3 c7 c8 (by simp [a7]) (by simp only [a7]; norm_num; linarith) (by simp only [a7]; norm_num; linarith) (by simp [a7]) (by simp [a7])
  have ab := aa_cd (γ := γ) c2 c4 c7 c8 (by simp [a7]) (by simp only [a7]; norm_num; linarith) (by simp only [a7]; norm_num; linarith) (by simp [a7]) (by simp [a7])
  have f := fC_cd (γ := γ) c7 c8 (by simp [a7]) (by simp [a7])
  unfold F0 S0
  exact ((((pa.mul aa1).add (pb.mul ab)).sub (f.mul (pa.add pb))).add ((c6.mul (contDiffAt_const.add f)).mul (pa.mul pb))).sub ((c6.mul (pa.mul pb)).mul (aa1.add ab))

theorem F1_cd : ContDiffAt ℝ 2 (F1 γ) (0 : E5) := by
  have c1 : ContDiffAt ℝ 2 (fun p : E5 => 1 / 2 - p.2.2.2.1 / 2 + p.1) 0 := by fun_prop
  have c2 : ContDiffAt ℝ 2 (fun p : E5 => 1 / 2 - p.2.2.2.1 / 2 - p.1) 0 := by fun_prop
  have c5 : ContDiffAt ℝ 2 (fun p : E5 => p.2.1) 0 := by fun_prop
  have c6 : ContDiffAt ℝ 2 (fun p : E5 => p.2.2.1) 0 := by fun_prop
  have c7 : ContDiffAt ℝ 2 (fun p : E5 => p.2.2.2.1) 0 := by fun_prop
  have c8 : ContDiffAt ℝ 2 (fun p : E5 => p.2.2.2.2) 0 := by fun_prop
  have pa := pr_cd (γ := γ) c1 c5 c6 (by simp) (by simp)
  have pb := pr_cd (γ := γ) c2 c5 c6 (by simp) (by simp)
  have f := fC_cd (γ := γ) c7 c8 (by simp) (by simp)
  have q1 := pw_cd c1 (by simp) γ; have q2 := pw_cd c2 (by simp) γ
  have fa := fC_cd (γ := γ) c1 q1 (by norm_num) (rpow_nonneg (by simp) _)
  have fb := fC_cd (γ := γ) c2 q2 (by norm_num) (rpow_nonneg (by simp) _)
  unfold F1 S1
  exact (((pa.mul fa).add (pb.mul fb)).sub ((c6.mul (pa.mul pb)).mul (fa.add fb))).add ((c6.mul (pa.mul pb)).mul (contDiffAt_const.sub f))

/-! ### At the limit -/

section
variable (h0 : 0 < γ) (h1 : γ < 1)

theorem fC_self {B : ℝ} : fC γ B (B ^ γ) = ph γ B := by unfold fC ph Ph gg; ring

theorem front_ph {B u : ℝ} (hB : 0 < B) (hu : B < u) : B ^ γ * u ^ γ / (B ^ γ + (u - B) ^ γ) = B ^ γ * Ph γ (B / u) := by
  have u0 := hB.trans hu
  have p1 := rpow_pos_of_pos hB γ; have p2 := rpow_pos_of_pos (sub_pos.2 hu) γ; have p3 := rpow_pos_of_pos u0 γ
  unfold Ph gg
  rw [show 1 - B / u = (u - B) / u by field_simp, div_rpow hB.le u0.le, div_rpow (by linarith) u0.le]
  field_simp

theorem base_val {B u : ℝ} (hB : 0 < B) (hu : B < u) (hu1 : u < 1) : pr γ B 0 0 * aa γ B u 0 0 = (Ph γ (B / u) * Ph γ u + Ph γ B) / 2 := by
  have p1 := rpow_pos_of_pos hB γ
  have p2 := rpow_pos_of_pos (by linarith : 0 < 1 - B) γ
  unfold pr aa cutl
  rw [front_ph hB hu]
  simp only [sub_zero, zero_add, zero_mul, add_zero, one_rpow, div_one, mul_one]
  have : 1 - (1 - B) ^ γ / ((1 - B) ^ γ + B ^ γ) = B ^ γ * Ph γ B := by unfold Ph gg; field_simp; ring
  rw [show B ^ γ * Ph γ (B / u) * Ph γ u + 1 - (1 - B) ^ γ / ((1 - B) ^ γ + B ^ γ) = B ^ γ * Ph γ (B / u) * Ph γ u + (1 - (1 - B) ^ γ / ((1 - B) ^ γ + B ^ γ)) by ring, this]
  field_simp

include h0 h1 in
theorem limit_growth {y δ : ℝ} (hy : |y| < 1 / 20) (hδ : |δ| < 1 / 20) :
    Ph γ cc ^ 2 + kk γ + min (Ph γ cc ^ 2 * tt γ / 2) (γ * (1 - γ) / 8) / 2 * (δ ^ 2 + y ^ 2) ≤
      (Ph γ ((1 / 2 + y) / (cc + δ)) * Ph γ (cc + δ) + Ph γ (1 / 2 + y)) / 2 + (Ph γ ((1 / 2 - y) / (cc - δ)) * Ph γ (cc - δ) + Ph γ (1 / 2 - y)) / 2 := by
  have c1 : (7:ℝ) / 10 < cc := by nlinarith [cc_sq, cc_pos]
  have c2 := cc_lt; have c3 := cc_sq
  obtain ⟨y1, y2⟩ := abs_lt.1 hy; obtain ⟨d1, d2⟩ := abs_lt.1 hδ
  have u0 : 0 < cc + δ := by linarith
  have v0 : 0 < cc - δ := by linarith
  have m : ∀ {B u : ℝ}, 0 < B → B < u → B / u ∈ Icc (0:ℝ) 1 := fun {B u} h h' => ⟨by have := h.trans h'; positivity, by rw [div_le_one (h.trans h')]; exact h'.le⟩
  have T := two_fronts h0 h1 (m (by linarith : 0 < 1 / 2 + y) (by linarith : 1 / 2 + y < cc + δ)) ⟨u0.le, by linarith⟩ (m (by linarith : 0 < 1 / 2 - y) (by linarith : 1 / 2 - y < cc - δ)) ⟨v0.le, by linarith⟩
    (by field_simp; ring)
  have g1 := Ph_growth h0 h1 (y := y) (by linarith)
  have g2 := Ph_growth h0 h1 (y := -y) (by rw [abs_neg]; linarith)
  rw [← sub_eq_add_neg, neg_sq] at g2
  set A := ((1 / 2 + y) / (cc + δ) - (cc + δ)) ^ 2 with hA
  have A' : δ ^ 2 ≤ 2 * A + 2 * y ^ 2 := by
    have e : (cc + δ) * ((1 / 2 + y) / (cc + δ) - (cc + δ)) = y - 2 * cc * δ - δ ^ 2 := by field_simp; linear_combination (-2) * c3
    set z := (1 / 2 + y) / (cc + δ) - (cc + δ) with hz
    have e2 : (y - 2 * cc * δ - δ ^ 2) ^ 2 ≤ z ^ 2 := by
      rw [← e, mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
    have e3 : δ ^ 2 ≤ (δ * (2 * cc + δ)) ^ 2 := by
      rw [mul_pow]; exact le_mul_of_one_le_right (sq_nonneg _) (by nlinarith)
    rw [hA]
    nlinarith [sq_nonneg (z + (y - 2 * cc * δ - δ ^ 2) + 2 * y), sq_nonneg (y - 2 * cc * δ - δ ^ 2 + y), sq_nonneg (δ * (2 * cc + δ) - 2 * y)]
  set F := Ph γ cc ^ 2 * tt γ with hF
  have F0 : 0 ≤ F := mul_nonneg (sq_nonneg _) (tt_pos h0 h1).le
  have k : 0 ≤ γ * (1 - γ) := mul_nonneg h0.le (by linarith)
  set μ := min (F / 2) (γ * (1 - γ) / 8) with hμ
  have m1 : μ ≤ F / 2 := min_le_left _ _
  have m2 : μ ≤ γ * (1 - γ) / 8 := min_le_right _ _
  have m0 : 0 ≤ μ := le_min (by positivity) (by positivity)
  have A0 : 0 ≤ A := sq_nonneg _
  have B0 : 0 ≤ ((1 / 2 - y) / (cc - δ) - (cc - δ)) ^ 2 := sq_nonneg _
  have t1 : μ * A ≤ F / 2 * A := mul_le_mul_of_nonneg_right m1 A0
  have t2 : μ * y ^ 2 ≤ γ * (1 - γ) / 8 * y ^ 2 := mul_le_mul_of_nonneg_right m2 (sq_nonneg _)
  have t3 := mul_le_mul_of_nonneg_left A' m0
  have t4 := mul_nonneg F0 B0
  have t5 := mul_nonneg m0 (sq_nonneg y)
  nlinarith

/-- The directions used for `F0`: one half grows, the other shrinks, and so do the divisions. -/
def D7 : Set E7 := {h | ∃ y δ : ℝ, h = (y, δ, -δ, 0, 0, 0, 0)}
def D5 : Set E5 := {h | ∃ y : ℝ, h = (y, 0, 0, 0, 0)}

include h0 h1 in
/-- **Equal halves are best** as long as the third neighbour is not beaten. -/
theorem halves0 : ∃ m > 0, ∃ r > 0, ∀ y ua ub ε e C τ : ℝ, |y| < r → |ua - cc| < r → |ub - cc| < r → |ε| < r → |e| < r → |C| < r → |τ| < r →
    S0 γ (1 / 2 - C / 2) ((ua + ub) / 2) (1 / 2 - C / 2) ((ua + ub) / 2) ε e C τ + m * y ^ 2 ≤ S0 γ (1 / 2 - C / 2 + y) ua (1 / 2 - C / 2 - y) ub ε e C τ := by
  set μ := min (Ph γ cc ^ 2 * tt γ / 2) (γ * (1 - γ) / 8) with hμ
  have F0' : 0 < Ph γ cc ^ 2 * tt γ := mul_pos (pow_pos (Ph_pos h0 h1 cc_mem) 2) (tt_pos h0 h1)
  have k : 0 < γ * (1 - γ) := mul_pos h0 (by linarith)
  have m0 : 0 < μ := lt_min (by positivity) (by positivity)
  have c1 : (7:ℝ) / 10 < cc := by nlinarith [cc_sq, cc_pos]
  have c2 := cc_lt
  have at0 : ∀ y δ : ℝ, |y| < 1 / 20 → |δ| < 1 / 20 → F0 γ (y, cc + δ, cc - δ, 0, 0, 0, 0) =
      (Ph γ ((1 / 2 + y) / (cc + δ)) * Ph γ (cc + δ) + Ph γ (1 / 2 + y)) / 2 + (Ph γ ((1 / 2 - y) / (cc - δ)) * Ph γ (cc - δ) + Ph γ (1 / 2 - y)) / 2 := by
    intro y δ hy hδ
    obtain ⟨y1, y2⟩ := abs_lt.1 hy; obtain ⟨d1, d2⟩ := abs_lt.1 hδ
    rw [← base_val (by linarith) (by linarith) (by linarith), ← base_val (by linarith) (by linarith) (by linarith)]
    unfold F0 S0 fC
    simp only [zero_div, sub_zero, zero_mul]; ring
  obtain ⟨r, hr, H⟩ := convex_near (D := D7) (c := μ) (r0 := 1 / 20) (F0_cd (γ := γ)) (by
      rintro h ⟨y, δ, rfl⟩ s
      exact ⟨s * y, s * δ, by simp⟩) m0 (by norm_num) (by
      rintro h ⟨y, δ, rfl⟩ hh
      have ny : |y| < 1 / 20 := lt_of_le_of_lt (norm_fst_le ((y, δ, -δ, 0, 0, 0, 0) : E7)) hh
      have nδ : |δ| < 1 / 20 := lt_of_le_of_lt ((norm_fst_le ((δ, -δ, 0, 0, 0, 0) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ)).trans (norm_snd_le ((y, δ, -δ, 0, 0, 0, 0) : E7))) hh
      have n : ‖((y, δ, -δ, 0, 0, 0, 0) : E7)‖ ^ 2 ≤ δ ^ 2 + y ^ 2 := by
        have : ‖((y, δ, -δ, 0, 0, 0, 0) : E7)‖ ≤ max |y| |δ| := by
          simp only [Prod.norm_def, Real.norm_eq_abs, abs_neg, abs_zero]
          have a1 := le_max_left |y| |δ|; have a2 := le_max_right |y| |δ|
          have a3 : 0 ≤ max |y| |δ| := (abs_nonneg y).trans a1
          simp only [max_le_iff]; exact ⟨a1, a2, a2, a3, a3, a3, a3⟩
        calc _ ≤ (max |y| |δ|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
          _ ≤ _ := by
            rcases max_choice |y| |δ| with e | e <;> rw [e, sq_abs] <;> nlinarith [sq_nonneg y, sq_nonneg δ]
      have g := limit_growth h0 h1 ny nδ
      have e1 : a7 + ((y, δ, -δ, 0, 0, 0, 0) : E7) = (y, cc + δ, cc - δ, 0, 0, 0, 0) := by simp [a7, sub_eq_add_neg]
      have e2 : a7 - ((y, δ, -δ, 0, 0, 0, 0) : E7) = (-y, cc + -δ, cc - -δ, 0, 0, 0, 0) := by simp [a7, sub_eq_add_neg]
      have e3 : a7 = ((0:ℝ), cc + 0, cc - 0, (0:ℝ), (0:ℝ), (0:ℝ), (0:ℝ)) := by simp [a7]
      have z : (1:ℝ) / 2 / cc = cc := by have := cc_sq; have := cc_pos; field_simp; linarith
      rw [e1, e2, e3, at0 y δ ny nδ, at0 (-y) (-δ) (by rwa [abs_neg]) (by rwa [abs_neg]), at0 0 0 (by norm_num) (by norm_num)]
      simp only [sub_neg_eq_add, ← sub_eq_add_neg, add_zero, sub_zero, z, Ph_half]
      have := mul_le_mul_of_nonneg_left n m0.le
      nlinarith)
  refine ⟨μ / 4, by positivity, r / 2, by positivity, fun y ua ub ε e C τ hy ha hb hε he hC hτ => ?_⟩
  have key := H ((0, (ua + ub) / 2, (ua + ub) / 2, ε, e, C, τ) : E7) (by
      have : ((0, (ua + ub) / 2, (ua + ub) / 2, ε, e, C, τ) : E7) - a7 = (0, (ua + ub) / 2 - cc, (ua + ub) / 2 - cc, ε, e, C, τ) := by simp [a7]
      rw [this]
      have t : |(ua + ub) / 2 - cc| < r := by
        obtain ⟨a1, a2⟩ := abs_lt.1 ha; obtain ⟨b1, b2⟩ := abs_lt.1 hb
        rw [abs_lt]; constructor <;> linarith
      simp only [Prod.norm_def, Real.norm_eq_abs, max_lt_iff, abs_zero]
      exact ⟨hr, t, t, by linarith, by linarith, by linarith, by linarith⟩) ((y, (ua - ub) / 2, -((ua - ub) / 2), 0, 0, 0, 0) : E7) ⟨y, (ua - ub) / 2, rfl⟩ (by
      have t : |(ua - ub) / 2| < r := by
        obtain ⟨a1, a2⟩ := abs_lt.1 ha; obtain ⟨b1, b2⟩ := abs_lt.1 hb
        rw [abs_lt]; constructor <;> linarith
      simp only [Prod.norm_def, Real.norm_eq_abs, max_lt_iff, abs_zero, abs_neg]
      exact ⟨by linarith, t, t, hr, hr, hr, hr⟩)
  have e1 : ((0, (ua + ub) / 2, (ua + ub) / 2, ε, e, C, τ) : E7) + (y, (ua - ub) / 2, -((ua - ub) / 2), 0, 0, 0, 0) = (y, ua, ub, ε, e, C, τ) := by
    ext <;> simp <;> ring
  have e2 : ((0, (ua + ub) / 2, (ua + ub) / 2, ε, e, C, τ) : E7) - (y, (ua - ub) / 2, -((ua - ub) / 2), 0, 0, 0, 0) = (-y, ub, ua, ε, e, C, τ) := by
    ext <;> simp <;> ring
  rw [e1, e2] at key
  have n : y ^ 2 ≤ ‖((y, (ua - ub) / 2, -((ua - ub) / 2), 0, 0, 0, 0) : E7)‖ ^ 2 := by
    rw [← sq_abs y]
    exact pow_le_pow_left₀ (abs_nonneg _) (norm_fst_le ((y, (ua - ub) / 2, -((ua - ub) / 2), 0, 0, 0, 0) : E7)) 2
  have s : F0 γ (-y, ub, ua, ε, e, C, τ) = F0 γ (y, ua, ub, ε, e, C, τ) := by
    show S0 γ (1 / 2 - C / 2 + -y) ub (1 / 2 - C / 2 - -y) ua ε e C τ = S0 γ (1 / 2 - C / 2 + y) ua (1 / 2 - C / 2 - y) ub ε e C τ
    rw [S0_symm, sub_neg_eq_add, ← sub_eq_add_neg]
  have z : F0 γ (0, (ua + ub) / 2, (ua + ub) / 2, ε, e, C, τ) = S0 γ (1 / 2 - C / 2) ((ua + ub) / 2) (1 / 2 - C / 2) ((ua + ub) / 2) ε e C τ := by
    show S0 γ (1 / 2 - C / 2 + 0) ((ua + ub) / 2) (1 / 2 - C / 2 - 0) ((ua + ub) / 2) ε e C τ = _
    rw [add_zero, sub_zero]
  rw [s, z] at key
  have w : F0 γ (y, ua, ub, ε, e, C, τ) = S0 γ (1 / 2 - C / 2 + y) ua (1 / 2 - C / 2 - y) ub ε e C τ := rfl
  rw [w] at key
  have := mul_le_mul_of_nonneg_left n (by positivity : 0 ≤ μ / 2)
  linarith

include h0 h1 in
/-- **Equal halves are best** when the third neighbour is beaten, too. -/
theorem halves1 : ∃ m > 0, ∃ r > 0, ∀ y ε e C τ : ℝ, |y| < r → |ε| < r → |e| < r → |C| < r → |τ| < r →
    S1 γ (1 / 2 - C / 2) (1 / 2 - C / 2) ε e C τ + m * y ^ 2 ≤ S1 γ (1 / 2 - C / 2 + y) (1 / 2 - C / 2 - y) ε e C τ := by
  have k : 0 < γ * (1 - γ) := mul_pos h0 (by linarith)
  have at0 : ∀ y : ℝ, |y| < 1 / 20 → F1 γ (y, 0, 0, 0, 0) = Ph γ (1 / 2 + y) + Ph γ (1 / 2 - y) := by
    intro y hy
    obtain ⟨y1, y2⟩ := abs_lt.1 hy
    have p1 := rpow_pos_of_pos (by linarith : 0 < 1 / 2 + y) γ; have p2 := rpow_pos_of_pos (by linarith : 0 < 1 / 2 - y) γ
    unfold F1 S1
    simp only [zero_div, sub_zero, zero_mul, add_zero, fC_self]
    unfold pr ph
    simp only [sub_zero, zero_add]
    have q : ∀ A X : ℝ, 0 < A → 1 / A * (A * X) = X := fun A X h => by field_simp
    rw [q _ _ p1, q _ _ p2]
  obtain ⟨r, hr, H⟩ := convex_near (D := D5) (c := γ * (1 - γ)) (r0 := 1 / 20) (F1_cd (γ := γ)) (by
      rintro h ⟨y, rfl⟩ s
      exact ⟨s * y, by simp⟩) k (by norm_num) (by
      rintro h ⟨y, rfl⟩ hh
      have ny : |y| < 1 / 20 := lt_of_le_of_lt (norm_fst_le ((y, 0, 0, 0, 0) : E5)) hh
      have n : ‖((y, 0, 0, 0, 0) : E5)‖ = |y| := by simp [Prod.norm_def]
      have g1 := Ph_growth h0 h1 (y := y) (by linarith)
      have g2 := Ph_growth h0 h1 (y := -y) (by rw [abs_neg]; linarith)
      rw [← sub_eq_add_neg, neg_sq] at g2
      have e2 : (0:E5) - ((y, 0, 0, 0, 0) : E5) = (-y, 0, 0, 0, 0) := by simp
      have e3 : (0:E5) = ((0:ℝ), (0:ℝ), (0:ℝ), (0:ℝ), (0:ℝ)) := rfl
      rw [e2, zero_add, at0 y ny, at0 (-y) (by rwa [abs_neg]), n, sq_abs, e3, at0 0 (by norm_num)]
      simp only [sub_neg_eq_add, ← sub_eq_add_neg, add_zero, sub_zero, Ph_half]
      nlinarith)
  refine ⟨γ * (1 - γ) / 4, by positivity, r, hr, fun y ε e C τ hy hε he hC hτ => ?_⟩
  have key := H ((0, ε, e, C, τ) : E5) (by
      rw [sub_zero]
      simp only [Prod.norm_def, Real.norm_eq_abs, max_lt_iff, abs_zero]
      exact ⟨hr, hε, he, hC, hτ⟩) ((y, 0, 0, 0, 0) : E5) ⟨y, rfl⟩ (by simpa [Prod.norm_def] using hy)
  have n : ‖((y, 0, 0, 0, 0) : E5)‖ = |y| := by simp [Prod.norm_def]
  have e1 : ((0, ε, e, C, τ) : E5) + (y, 0, 0, 0, 0) = (y, ε, e, C, τ) := by simp
  have e2 : ((0, ε, e, C, τ) : E5) - (y, 0, 0, 0, 0) = (-y, ε, e, C, τ) := by simp
  rw [e1, e2, n, sq_abs] at key
  have s : F1 γ (-y, ε, e, C, τ) = F1 γ (y, ε, e, C, τ) := by
    show S1 γ (1 / 2 - C / 2 + -y) (1 / 2 - C / 2 - -y) ε e C τ = S1 γ (1 / 2 - C / 2 + y) (1 / 2 - C / 2 - y) ε e C τ
    rw [S1_symm, sub_neg_eq_add, ← sub_eq_add_neg]
  have z : F1 γ (0, ε, e, C, τ) = S1 γ (1 / 2 - C / 2) (1 / 2 - C / 2) ε e C τ := by
    show S1 γ (1 / 2 - C / 2 + 0) (1 / 2 - C / 2 - 0) ε e C τ = _
    rw [add_zero, sub_zero]
  rw [s, z] at key
  have w : F1 γ (y, ε, e, C, τ) = S1 γ (1 / 2 - C / 2 + y) (1 / 2 - C / 2 - y) ε e C τ := rfl
  rw [w] at key
  linarith

end

end SR05
