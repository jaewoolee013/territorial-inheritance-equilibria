/- SR06YA: **strong convexity**: the loss of the middle ruler without an attack on the third neighbour as a function of the difference of the two halves, for any two small leaves. -/
import SR06K

open Set Real Filter Topology

set_option linter.unusedSectionVars false

namespace SR06

open SR05

variable {γ : ℝ}

abbrev E3 := ℝ × ℝ × ℝ
abbrev E6 := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ

/-- The loss divided by the power `e` of the second leaf, in the coordinates `(y, ua, ub), (C, τ, ε1, ε2, e, ρ)`; the first leaf has the power `ρ e`. -/
noncomputable def FQ (γ : ℝ) (p : E3 × E6) : ℝ :=
  p.2.2.2.2.2.2 * (pr γ (1 / 2 - p.2.1 / 2 + p.1.1) p.2.2.2.1 (p.2.2.2.2.2.2 * p.2.2.2.2.2.1) * aa γ (1 / 2 - p.2.1 / 2 + p.1.1) p.1.2.1 p.2.1 p.2.2.1) +
    pr γ (1 / 2 - p.2.1 / 2 - p.1.1) p.2.2.2.2.1 p.2.2.2.2.2.1 * aa γ (1 / 2 - p.2.1 / 2 - p.1.1) p.1.2.2 p.2.1 p.2.2.1 -
    fC γ p.2.1 p.2.2.1 * (p.2.2.2.2.2.2 * pr γ (1 / 2 - p.2.1 / 2 + p.1.1) p.2.2.2.1 (p.2.2.2.2.2.2 * p.2.2.2.2.2.1) + pr γ (1 / 2 - p.2.1 / 2 - p.1.1) p.2.2.2.2.1 p.2.2.2.2.2.1) +
    (1 + fC γ p.2.1 p.2.2.1) * (p.2.2.2.2.2.2 * p.2.2.2.2.2.1 * (pr γ (1 / 2 - p.2.1 / 2 + p.1.1) p.2.2.2.1 (p.2.2.2.2.2.2 * p.2.2.2.2.2.1) * pr γ (1 / 2 - p.2.1 / 2 - p.1.1) p.2.2.2.2.1 p.2.2.2.2.2.1)) -
    p.2.2.2.2.2.2 * p.2.2.2.2.2.1 * (pr γ (1 / 2 - p.2.1 / 2 + p.1.1) p.2.2.2.1 (p.2.2.2.2.2.2 * p.2.2.2.2.2.1) * pr γ (1 / 2 - p.2.1 / 2 - p.1.1) p.2.2.2.2.1 p.2.2.2.2.2.1) *
      (aa γ (1 / 2 - p.2.1 / 2 + p.1.1) p.1.2.1 p.2.1 p.2.2.1 + aa γ (1 / 2 - p.2.1 / 2 - p.1.1) p.1.2.2 p.2.1 p.2.2.1)

theorem FQ_FF (y ua ub C τ ε1 ε2 e ρ : ℝ) :
    e * FQ γ ((y, ua, ub), (C, τ, ε1, ε2, e, ρ)) = FF γ (1 / 2 - C / 2 + y) ua (1 / 2 - C / 2 - y) ub ε1 (ρ * e) ε2 e C τ := by
  unfold FQ FF xq; ring

noncomputable def a9 : E3 × E6 := ((0, cc, cc), (0, 0, 0, 0, 0, 1))

theorem FQ_cd : ContDiffAt ℝ 2 (FQ γ) a9 := by
  have h1 := cc_half; have h2 := cc_lt
  have c1 : ContDiffAt ℝ 2 (fun p : E3 × E6 => 1 / 2 - p.2.1 / 2 + p.1.1) a9 := by fun_prop
  have c2 : ContDiffAt ℝ 2 (fun p : E3 × E6 => 1 / 2 - p.2.1 / 2 - p.1.1) a9 := by fun_prop
  have c3 : ContDiffAt ℝ 2 (fun p : E3 × E6 => p.1.2.1) a9 := by fun_prop
  have c4 : ContDiffAt ℝ 2 (fun p : E3 × E6 => p.1.2.2) a9 := by fun_prop
  have c5 : ContDiffAt ℝ 2 (fun p : E3 × E6 => p.2.2.2.1) a9 := by fun_prop
  have c6 : ContDiffAt ℝ 2 (fun p : E3 × E6 => p.2.2.2.2.1) a9 := by fun_prop
  have c7 : ContDiffAt ℝ 2 (fun p : E3 × E6 => p.2.1) a9 := by fun_prop
  have c8 : ContDiffAt ℝ 2 (fun p : E3 × E6 => p.2.2.1) a9 := by fun_prop
  have c9 : ContDiffAt ℝ 2 (fun p : E3 × E6 => p.2.2.2.2.2.1) a9 := by fun_prop
  have c0 : ContDiffAt ℝ 2 (fun p : E3 × E6 => p.2.2.2.2.2.2) a9 := by fun_prop
  have ce := c0.mul c9
  have pa := pr_cd (γ := γ) c1 c5 ce (by simp [a9]) (by simp [a9])
  have pb := pr_cd (γ := γ) c2 c6 c9 (by simp [a9]) (by simp [a9])
  have aa1 := aa_cd (γ := γ) c1 c3 c7 c8 (by simp [a9]) (by simp only [a9]; norm_num; linarith) (by simp only [a9]; norm_num; linarith) (by simp [a9]) (by simp [a9])
  have ab := aa_cd (γ := γ) c2 c4 c7 c8 (by simp [a9]) (by simp only [a9]; norm_num; linarith) (by simp only [a9]; norm_num; linarith) (by simp [a9]) (by simp [a9])
  have f := fC_cd (γ := γ) c7 c8 (by simp [a9]) (by simp [a9])
  unfold FQ
  exact ((((c0.mul (pa.mul aa1)).add (pb.mul ab)).sub (f.mul ((c0.mul pa).add pb))).add ((contDiffAt_const.add f).mul (ce.mul (pa.mul pb)))).sub ((ce.mul (pa.mul pb)).mul (aa1.add ab))

section
variable (h0 : 0 < γ) (h1 : γ < 1)
include h0 h1

theorem limit_growth3 {y δ δ' : ℝ} (hy : |y| < 1 / 20) (hδ : |δ| < 1 / 20) (hδ' : |δ'| < 1 / 20) :
    Ph γ cc ^ 2 + kk γ + min (Ph γ cc ^ 2 * tt γ / 2) (γ * (1 - γ) / 16) / 2 * (y ^ 2 + δ ^ 2 + δ' ^ 2) ≤
      (Ph γ ((1 / 2 + y) / (cc + δ)) * Ph γ (cc + δ) + Ph γ (1 / 2 + y)) / 2 + (Ph γ ((1 / 2 - y) / (cc + δ')) * Ph γ (cc + δ') + Ph γ (1 / 2 - y)) / 2 := by
  have c1 : (7:ℝ) / 10 < cc := by nlinarith [cc_sq, cc_pos]
  have c2 := cc_lt; have c3 := cc_sq
  obtain ⟨y1, y2⟩ := abs_lt.1 hy; obtain ⟨d1, d2⟩ := abs_lt.1 hδ; obtain ⟨d3, d4⟩ := abs_lt.1 hδ'
  have u0 : 0 < cc + δ := by linarith
  have v0 : 0 < cc + δ' := by linarith
  have m : ∀ {B u : ℝ}, 0 < B → B < u → B / u ∈ Icc (0:ℝ) 1 := fun {B u} h h' => ⟨by have := h.trans h'; positivity, by rw [div_le_one (h.trans h')]; exact h'.le⟩
  have T := two_fronts h0 h1 (m (by linarith : 0 < 1 / 2 + y) (by linarith : 1 / 2 + y < cc + δ)) ⟨u0.le, by linarith⟩ (m (by linarith : 0 < 1 / 2 - y) (by linarith : 1 / 2 - y < cc + δ')) ⟨v0.le, by linarith⟩
    (by field_simp; ring)
  have g1 := Ph_growth h0 h1 (y := y) (by linarith)
  have g2 := Ph_growth h0 h1 (y := -y) (by rw [abs_neg]; linarith)
  rw [← sub_eq_add_neg, neg_sq] at g2
  have key : ∀ {s d : ℝ}, -(1 / 20) < s → s < 1 / 20 → -(1 / 20) < d → d < 1 / 20 → d ^ 2 ≤ 2 * ((1 / 2 + s) / (cc + d) - (cc + d)) ^ 2 + 2 * s ^ 2 := by
    intro s d s1 s2 d1 d2
    have u0 : 0 < cc + d := by linarith
    have e : (cc + d) * ((1 / 2 + s) / (cc + d) - (cc + d)) = s - 2 * cc * d - d ^ 2 := by field_simp; linear_combination (-2) * c3
    set z := (1 / 2 + s) / (cc + d) - (cc + d) with hz
    have e2 : (s - 2 * cc * d - d ^ 2) ^ 2 ≤ z ^ 2 := by
      rw [← e, mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
    have e3 : d ^ 2 ≤ (d * (2 * cc + d)) ^ 2 := by
      rw [mul_pow]; exact le_mul_of_one_le_right (sq_nonneg _) (by nlinarith)
    nlinarith [sq_nonneg (s - 2 * cc * d - d ^ 2 + s)]
  have k1 := key y1 y2 d1 d2
  have k2 := key (s := -y) (by linarith) (by linarith) d3 d4
  rw [← sub_eq_add_neg, neg_sq] at k2
  set A := ((1 / 2 + y) / (cc + δ) - (cc + δ)) ^ 2 with hA
  set A' := ((1 / 2 - y) / (cc + δ') - (cc + δ')) ^ 2 with hA'
  set F := Ph γ cc ^ 2 * tt γ with hF
  have F0 : 0 ≤ F := mul_nonneg (sq_nonneg _) (tt_pos h0 h1).le
  have k : 0 ≤ γ * (1 - γ) := mul_nonneg h0.le (by linarith)
  set μ := min (F / 2) (γ * (1 - γ) / 16) with hμ
  have m1 : μ ≤ F / 2 := min_le_left _ _
  have m2 : μ ≤ γ * (1 - γ) / 16 := min_le_right _ _
  have m0 : 0 ≤ μ := le_min (by positivity) (by positivity)
  have t1 : μ * (A + A') ≤ F / 2 * (A + A') := mul_le_mul_of_nonneg_right m1 (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have t2 : μ * y ^ 2 ≤ γ * (1 - γ) / 16 * y ^ 2 := mul_le_mul_of_nonneg_right m2 (sq_nonneg _)
  have t3 := mul_le_mul_of_nonneg_left (add_le_add k1 k2) m0
  have t5 := mul_nonneg m0 (sq_nonneg y)
  linarith

/-- Second differences of the scaled loss in all three directions. -/
theorem FQ_conv : ∃ c > 0, ∃ r > 0, ∀ p : E3 × E6, ‖p - a9‖ < r → ∀ v : E3, ‖v‖ < r → c * ‖v‖ ^ 2 ≤ FQ γ (p + (v, 0)) + FQ γ (p - (v, 0)) - 2 * FQ γ p := by
  set μ := min (Ph γ cc ^ 2 * tt γ / 2) (γ * (1 - γ) / 16) with hμ
  have F0' : 0 < Ph γ cc ^ 2 * tt γ := mul_pos (pow_pos (Ph_pos h0 h1 cc_mem) 2) (tt_pos h0 h1)
  have k : 0 < γ * (1 - γ) := mul_pos h0 (by linarith)
  have m0 : 0 < μ := lt_min (by positivity) (by positivity)
  have c1 : (7:ℝ) / 10 < cc := by nlinarith [cc_sq, cc_pos]
  have c2 := cc_lt
  have at0 : ∀ y δ δ' : ℝ, |y| < 1 / 20 → |δ| < 1 / 20 → |δ'| < 1 / 20 → FQ γ ((y, cc + δ, cc + δ'), (0, 0, 0, 0, 0, 1)) =
      (Ph γ ((1 / 2 + y) / (cc + δ)) * Ph γ (cc + δ) + Ph γ (1 / 2 + y)) / 2 + (Ph γ ((1 / 2 - y) / (cc + δ')) * Ph γ (cc + δ') + Ph γ (1 / 2 - y)) / 2 := by
    intro y δ δ' hy hδ hδ'
    obtain ⟨y1, y2⟩ := abs_lt.1 hy; obtain ⟨d1, d2⟩ := abs_lt.1 hδ; obtain ⟨d3, d4⟩ := abs_lt.1 hδ'
    rw [← base_val (by linarith) (by linarith) (by linarith), ← base_val (by linarith) (by linarith) (by linarith)]
    unfold FQ fC
    simp only [zero_div, sub_zero, zero_mul, mul_zero, one_mul, add_zero]
  obtain ⟨r, hr, H⟩ := convex_near (D := {h : E3 × E6 | ∃ v : E3, h = (v, 0)}) (c := μ) (r0 := 1 / 20) (FQ_cd (γ := γ)) (by
      rintro h ⟨v, rfl⟩ s
      exact ⟨s • v, by simp⟩) m0 (by norm_num) (by
      rintro h ⟨⟨y, δ, δ'⟩, rfl⟩ hh
      have nv : ‖(((y, δ, δ'), 0) : E3 × E6)‖ = max |y| (max |δ| |δ'|) := by simp [Prod.norm_def]
      rw [nv] at hh ⊢
      obtain ⟨ny, h2⟩ := max_lt_iff.1 hh; obtain ⟨nδ, nδ'⟩ := max_lt_iff.1 h2
      have n : max |y| (max |δ| |δ'|) ^ 2 ≤ y ^ 2 + δ ^ 2 + δ' ^ 2 := by
        have a1 := sq_nonneg y; have a2 := sq_nonneg δ; have a3 := sq_nonneg δ'
        rcases max_choice |y| (max |δ| |δ'|) with e | e
        · rw [e, sq_abs]; linarith
        · rw [e]; rcases max_choice |δ| |δ'| with e | e <;> rw [e, sq_abs] <;> linarith
      have g := limit_growth3 h0 h1 ny nδ nδ'
      have g' := limit_growth3 h0 h1 (y := -y) (δ := -δ) (δ' := -δ') (by rwa [abs_neg]) (by rwa [abs_neg]) (by rwa [abs_neg])
      have e1 : a9 + (((y, δ, δ'), 0) : E3 × E6) = ((y, cc + δ, cc + δ'), (0, 0, 0, 0, 0, 1)) := by simp [a9]
      have e2 : a9 - (((y, δ, δ'), 0) : E3 × E6) = ((-y, cc + -δ, cc + -δ'), (0, 0, 0, 0, 0, 1)) := by simp [a9, sub_eq_add_neg]
      have e3 : a9 = (((0:ℝ), cc + 0, cc + 0), ((0:ℝ), (0:ℝ), (0:ℝ), (0:ℝ), (0:ℝ), (1:ℝ))) := by simp [a9]
      have z : (1:ℝ) / 2 / cc = cc := by have := cc_sq; have := cc_pos; field_simp; linarith
      rw [e1, e2, e3, at0 y δ δ' ny nδ nδ', at0 (-y) (-δ) (-δ') (by rwa [abs_neg]) (by rwa [abs_neg]) (by rwa [abs_neg]), at0 0 0 0 (by norm_num) (by norm_num) (by norm_num)]
      simp only [add_zero, sub_zero, z, Ph_half]
      simp only [neg_sq] at g'
      have := mul_le_mul_of_nonneg_left n m0.le
      linarith)
  refine ⟨μ / 2, by positivity, r, hr, fun p hp v hv => ?_⟩
  have nv : ‖((v, 0) : E3 × E6)‖ = ‖v‖ := by simp [Prod.norm_def]
  have := H p hp (v, 0) ⟨v, rfl⟩ (by rw [nv]; exact hv)
  rwa [nv] at this

/-- The point of the parameter space that belongs to a state. -/
noncomputable def pt (γ ε1 ε2 C : ℝ) : E6 := (C, C ^ γ, ε1, ε2, ε2 ^ γ, ε1 ^ γ / ε2 ^ γ)
noncomputable def uv (γ C y : ℝ) : E3 := (y, us γ (1 / 2 - C / 2 + y) C, us γ (1 / 2 - C / 2 - y) C)

omit h0 h1 in
theorem Nt_FQ {ε1 ε2 : ℝ} (h2 : 0 < ε2) (C y : ℝ) : ε2 ^ γ * FQ γ (uv γ C y, pt γ ε1 ε2 C) = Nt γ ε1 ε2 C y := by
  have := (rpow_pos_of_pos h2 γ).ne'
  unfold uv pt; rw [FQ_FF, div_mul_cancel₀ _ this]; rfl

set_option maxHeartbeats 1000000 in
/-- **Strong convexity of the loss, and the place of the minimum.** -/
theorem Nt_conv : ∃ c > 0, ∃ L > 0, ∃ r > 0, ∀ ε1 ε2 : ℝ, 0 < ε1 → ε1 < r → 0 < ε2 → ε2 < r → |ε1 ^ γ / ε2 ^ γ - 1| < r →
    (∀ C y y' : ℝ, 0 < C → C < r → |y| < r → |y'| < r → c * ε2 ^ γ * (y - y') ^ 2 ≤ Nt γ ε1 ε2 C y + Nt γ ε1 ε2 C y' - 2 * Nt γ ε1 ε2 C ((y + y') / 2)) ∧
    ∀ C C' y y' : ℝ, 0 < C → C < r → 0 < C' → C' < r → |y| < r → |y'| < r → Nt γ ε1 ε2 C y ≤ Nt γ ε1 ε2 C ((y + y') / 2) → Nt γ ε1 ε2 C' y' ≤ Nt γ ε1 ε2 C' ((y + y') / 2) →
      |y - y'| ≤ L * (|C - C'| + |C ^ γ - C' ^ γ|) := by
  obtain ⟨c, hc, r1, hr1, H1⟩ := FQ_conv h0 h1
  obtain ⟨S, hS, r2, hr2, H2⟩ := sd_bound (FQ_cd (γ := γ))
  set R := min (min r1 r2) (1 / 20) / 2 with hR
  have R0 : 0 < R := by positivity
  have R1 : 2 * R ≤ r1 := by have := (min_le_left (min r1 r2) (1 / 20)).trans (min_le_left _ _); linarith
  have R2 : 2 * R ≤ r2 := by have := (min_le_left (min r1 r2) (1 / 20)).trans (min_le_right _ _); linarith
  have R3 : 2 * R ≤ 1 / 20 := by have := min_le_right (min r1 r2) (1 / 20); linarith
  obtain ⟨r3, hr3, H3⟩ := half_near h0 h1 R0
  obtain ⟨r4, hr4, H4⟩ := dust_small h0 h1 (d := min R (1 / 8)) (by positivity)
  set r := min (min R r3) (min r4 (1 / 8)) / 2 with hr
  have r0 : 0 < r := by positivity
  have q1 : 2 * r ≤ R := by have := (min_le_left (min R r3) (min r4 (1 / 8))).trans (min_le_left _ _); linarith
  have q2 : 2 * r ≤ r3 := by have := (min_le_left (min R r3) (min r4 (1 / 8))).trans (min_le_right _ _); linarith
  have q3 : 2 * r ≤ r4 := by have := (min_le_right (min R r3) (min r4 (1 / 8))).trans (min_le_left _ _); linarith
  have q4 : 2 * r ≤ 1 / 8 := by have := (min_le_right (min R r3) (min r4 (1 / 8))).trans (min_le_right _ _); linarith
  have cp := cc_half; have cl := cc_lt
  have c7 : (7:ℝ) / 10 < cc := by nlinarith [cc_sq, cc_pos]
  -- positions
  have B1 : ∀ C y : ℝ, 0 < C → C < r → |y| < r → |us γ (1 / 2 - C / 2 + y) C - cc| < R ∧ |us γ (1 / 2 - C / 2 - y) C - cc| < R := fun C y a b c => by
    obtain ⟨y1, y2⟩ := abs_lt.1 c
    exact ⟨H3 _ C (by rw [abs_lt]; constructor <;> linarith) a (by linarith), H3 _ C (by rw [abs_lt]; constructor <;> linarith) a (by linarith)⟩
  have n3 : ∀ a b c : ℝ, ‖((a, b, c) : E3)‖ = max |a| (max |b| |c|) := fun a b c => by simp [Prod.norm_def]
  have n6 : ∀ a b c d e f : ℝ, ‖((a, b, c, d, e, f) : E6)‖ = max |a| (max |b| (max |c| (max |d| (max |e| |f|)))) := fun a b c d e f => by simp [Prod.norm_def]
  have uvn : ∀ C y : ℝ, 0 < C → C < r → |y| < r → ‖uv γ C y - (0, cc, cc)‖ < R := fun C y a b c => by
    obtain ⟨b1, b2⟩ := B1 C y a b c
    unfold uv; rw [Prod.mk_sub_mk, Prod.mk_sub_mk, sub_zero, n3]; exact max_lt (by linarith) (max_lt b1 b2)
  refine ⟨c / 4, by positivity, 8 * S / c, by positivity, r, r0, fun ε1 ε2 a1 a2 a3 a4 a5 => ?_⟩
  have e1 := rpow_pos_of_pos a1 γ; have e2 := rpow_pos_of_pos a3 γ
  have s1 := (H4 ε1 a1 (by linarith)).1; have s2 := (H4 ε2 a3 (by linarith)).1
  have ptn : ∀ C : ℝ, 0 < C → C < r → ‖pt γ ε1 ε2 C - (0, 0, 0, 0, 0, 1)‖ < R := fun C a b => by
    have s3 := (H4 C a (by linarith)).1
    have m := min_le_left R (1 / 8)
    unfold pt
    simp only [Prod.mk_sub_mk, sub_zero, n6]
    rw [abs_of_pos a, abs_of_pos (rpow_pos_of_pos a γ), abs_of_pos a1, abs_of_pos a3, abs_of_pos e2]
    exact max_lt (by linarith) (max_lt (by linarith) (max_lt (by linarith) (max_lt (by linarith) (max_lt (by linarith) (by linarith)))))
  have near : ∀ (h : E3) (p : E6), ‖h - (0, cc, cc)‖ < R → ‖p - (0, 0, 0, 0, 0, 1)‖ < R → ‖((h, p) : E3 × E6) - a9‖ < R := fun h p a b => by
    unfold a9; rw [Prod.mk_sub_mk, Prod.norm_def]; exact max_lt a b
  -- the loss with any continuations near the best ones
  have low : ∀ C y ua ub : ℝ, 0 < C → C < r → |y| < r → |ua - cc| < R → |ub - cc| < R → Nt γ ε1 ε2 C y ≤ ε2 ^ γ * FQ γ ((y, ua, ub), pt γ ε1 ε2 C) := by
    intro C y ua ub hC hCr hy hua hub
    obtain ⟨y1, y2⟩ := abs_lt.1 hy; obtain ⟨u1, u2⟩ := abs_lt.1 hua; obtain ⟨u3, u4⟩ := abs_lt.1 hub
    unfold pt; rw [FQ_FF, div_mul_cancel₀ _ e2.ne']; unfold Nt
    have x1 := xq_mem h0 h1 (B := 1 / 2 - C / 2 + y) (r := 1) a1 (by linarith) (by linarith)
    have x2 := xq_mem h0 h1 (B := 1 / 2 - C / 2 - y) (r := 1) a3 (by linarith) (by linarith)
    exact FF_mono x1.1.le x1.2.le x2.1.le x2.2.le (aa_min h0 h1 (by linarith) hC (by linarith) (by linarith) (by linarith))
      (aa_min h0 h1 (by linarith) hC (by linarith) (by linarith) (by linarith))
  -- the growth between two places
  have grow : ∀ C : ℝ, 0 < C → C < r → ∀ y y' ua ub ua' ub' : ℝ, |y| < r → |y'| < r → |ua - cc| < R → |ub - cc| < R → |ua' - cc| < R → |ub' - cc| < R →
      c * ε2 ^ γ * (‖((y', ua', ub') : E3) - (y, ua, ub)‖ / 2) ^ 2 + 2 * Nt γ ε1 ε2 C ((y + y') / 2) ≤
        ε2 ^ γ * FQ γ ((y, ua, ub), pt γ ε1 ε2 C) + ε2 ^ γ * FQ γ ((y', ua', ub'), pt γ ε1 ε2 C) := by
    intro C hC hCr y y' ua ub ua' ub' hy hy' h3 h4 h5 h6
    obtain ⟨y1, y2⟩ := abs_lt.1 hy; obtain ⟨y3, y4⟩ := abs_lt.1 hy'
    obtain ⟨u1, u2⟩ := abs_lt.1 h3; obtain ⟨u3, u4⟩ := abs_lt.1 h4; obtain ⟨u5, u6⟩ := abs_lt.1 h5; obtain ⟨u7, u8⟩ := abs_lt.1 h6
    have mid := low C ((y + y') / 2) ((ua + ua') / 2) ((ub + ub') / 2) hC hCr (by rw [abs_lt]; constructor <;> linarith) (by rw [abs_lt]; constructor <;> linarith) (by rw [abs_lt]; constructor <;> linarith)
    have nm : ‖(((y + y') / 2, (ua + ua') / 2, (ub + ub') / 2) : E3) - (0, cc, cc)‖ < R := by
      rw [Prod.mk_sub_mk, Prod.mk_sub_mk, sub_zero, n3]
      exact max_lt (by rw [abs_lt]; constructor <;> linarith) (max_lt (by rw [abs_lt]; constructor <;> linarith) (by rw [abs_lt]; constructor <;> linarith))
    have nd : ‖(((y' - y) / 2, (ua' - ua) / 2, (ub' - ub) / 2) : E3)‖ = ‖((y', ua', ub') : E3) - (y, ua, ub)‖ / 2 := by
      have : (((y' - y) / 2, (ua' - ua) / 2, (ub' - ub) / 2) : E3) = (1 / 2 : ℝ) • (((y', ua', ub') : E3) - (y, ua, ub)) := by ext <;> simp <;> ring
      rw [this, norm_smul]; norm_num; ring
    have h := H1 (((y + y') / 2, (ua + ua') / 2, (ub + ub') / 2), pt γ ε1 ε2 C) ((near _ _ nm (ptn C hC hCr)).trans_le (by linarith)) ((y' - y) / 2, (ua' - ua) / 2, (ub' - ub) / 2) (by
      rw [n3]; exact max_lt (by rw [abs_lt]; constructor <;> linarith) (max_lt (by rw [abs_lt]; constructor <;> linarith) (by rw [abs_lt]; constructor <;> linarith)))
    have g1 : (((y + y') / 2, (ua + ua') / 2, (ub + ub') / 2), pt γ ε1 ε2 C) + ((((y' - y) / 2, (ua' - ua) / 2, (ub' - ub) / 2) : E3), (0 : E6)) = ((y', ua', ub'), pt γ ε1 ε2 C) := by
      ext <;> simp <;> ring
    have g2 : (((y + y') / 2, (ua + ua') / 2, (ub + ub') / 2), pt γ ε1 ε2 C) - ((((y' - y) / 2, (ua' - ua) / 2, (ub' - ub) / 2) : E3), (0 : E6)) = ((y, ua, ub), pt γ ε1 ε2 C) := by
      ext <;> simp <;> ring
    rw [g1, g2, nd] at h
    have := mul_le_mul_of_nonneg_left h e2.le
    linarith
  have at' : ∀ C y : ℝ, ε2 ^ γ * FQ γ ((y, us γ (1 / 2 - C / 2 + y) C, us γ (1 / 2 - C / 2 - y) C), pt γ ε1 ε2 C) = Nt γ ε1 ε2 C y := fun C y => Nt_FQ a3 C y
  constructor
  · intro C y y' hC hCr hy hy'
    obtain ⟨b1, b2⟩ := B1 C y hC hCr hy; obtain ⟨b3, b4⟩ := B1 C y' hC hCr hy'
    have g := grow C hC hCr y y' _ _ _ _ hy hy' b1 b2 b3 b4
    rw [at', at'] at g
    set N := ‖((y', us γ (1 / 2 - C / 2 + y') C, us γ (1 / 2 - C / 2 - y') C) : E3) - (y, us γ (1 / 2 - C / 2 + y) C, us γ (1 / 2 - C / 2 - y) C)‖ with hN
    have n : |y - y'| ≤ N := by rw [abs_sub_comm]; exact norm_fst_le (((y', us γ (1 / 2 - C / 2 + y') C, us γ (1 / 2 - C / 2 - y') C) : E3) - (y, us γ (1 / 2 - C / 2 + y) C, us γ (1 / 2 - C / 2 - y) C))
    have n2 : (y - y') ^ 2 ≤ N ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) n 2
    have := mul_le_mul_of_nonneg_left n2 (by positivity : 0 ≤ c / 4 * ε2 ^ γ)
    linarith
  · intro C C' y y' hC hCr hC' hCr' hy hy' m1 m2
    obtain ⟨y1, y2⟩ := abs_lt.1 hy; obtain ⟨y3, y4⟩ := abs_lt.1 hy'
    have hm : |(y + y') / 2| < r := by rw [abs_lt]; constructor <;> linarith
    obtain ⟨b1, b2⟩ := B1 C y hC hCr hy; obtain ⟨b3, b4⟩ := B1 C' y' hC' hCr' hy'
    have g1 := grow C hC hCr y y' _ _ _ _ hy hy' b1 b2 b3 b4
    have g2 := grow C' hC' hCr' y y' _ _ _ _ hy hy' b1 b2 b3 b4
    set h : E3 := (y, us γ (1 / 2 - C / 2 + y) C, us γ (1 / 2 - C / 2 - y) C) with hh
    set h' : E3 := (y', us γ (1 / 2 - C' / 2 + y') C', us γ (1 / 2 - C' / 2 - y') C') with hh'
    have t1 : ε2 ^ γ * FQ γ (h, pt γ ε1 ε2 C) = Nt γ ε1 ε2 C y := at' C y
    have t2 : ε2 ^ γ * FQ γ (h', pt γ ε1 ε2 C') = Nt γ ε1 ε2 C' y' := at' C' y'
    set N := ‖h' - h‖ with hN
    have n : |y - y'| ≤ N := by rw [abs_sub_comm]; exact norm_fst_le (h' - h)
    have nh := uvn C y hC hCr hy; have nh' := uvn C' y' hC' hCr' hy'
    have dN : N < 2 * R := by
      have : h' - h = (h' - (0, cc, cc)) - (h - (0, cc, cc)) := by abel
      rw [hN, this]; exact (norm_sub_le _ _).trans_lt (by have : ‖h - (0, cc, cc)‖ < R := nh; have : ‖h' - (0, cc, cc)‖ < R := nh'; linarith)
    have np := ptn C hC hCr; have np' := ptn C' hC' hCr'
    set P := ‖pt γ ε1 ε2 C' - pt γ ε1 ε2 C‖ with hP
    have dP : P < 2 * R := by
      have : pt γ ε1 ε2 C' - pt γ ε1 ε2 C = (pt γ ε1 ε2 C' - (0, 0, 0, 0, 0, 1)) - (pt γ ε1 ε2 C - (0, 0, 0, 0, 0, 1)) := by abel
      rw [hP, this]; exact (norm_sub_le _ _).trans_lt (by linarith)
    have PP : P ≤ |C - C'| + |C ^ γ - C' ^ γ| := by
      have a := abs_nonneg (C - C'); have b := abs_nonneg (C ^ γ - C' ^ γ)
      have e : pt γ ε1 ε2 C' - pt γ ε1 ε2 C = ((C' - C, C' ^ γ - C ^ γ, 0, 0, 0, 0) : E6) := by unfold pt; simp only [Prod.mk_sub_mk, sub_self]; rfl
      rw [hP, e, n6, abs_zero, abs_sub_comm C', abs_sub_comm (C' ^ γ)]
      exact max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (by linarith)))))
    have x := H2 (h, pt γ ε1 ε2 C) (h' - h, 0) (0, pt γ ε1 ε2 C' - pt γ ε1 ε2 C) ((near _ _ nh np).trans_le (by linarith)) (by
      rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]; linarith) (by rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]; linarith)
    have w1 : (h, pt γ ε1 ε2 C) + ((h' - h, 0) : E3 × E6) + (0, pt γ ε1 ε2 C' - pt γ ε1 ε2 C) = (h', pt γ ε1 ε2 C') := by simp
    have w2 : (h, pt γ ε1 ε2 C) + ((h' - h, 0) : E3 × E6) = (h', pt γ ε1 ε2 C) := by simp
    have w3 : (h, pt γ ε1 ε2 C) + ((0, pt γ ε1 ε2 C' - pt γ ε1 ε2 C) : E3 × E6) = (h, pt γ ε1 ε2 C') := by simp
    rw [w1, w2, w3] at x
    have v1 : ‖((h' - h, 0) : E3 × E6)‖ = N := by rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    have v2 : ‖((0, pt γ ε1 ε2 C' - pt γ ε1 ε2 C) : E3 × E6)‖ = P := by rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    rw [v1, v2] at x
    have x1 := mul_le_mul_of_nonneg_left (abs_le.1 x).1 e2.le
    have N0 : 0 ≤ N := norm_nonneg _
    -- `c N²/2 ≤ S N P`
    have fin : ε2 ^ γ * (c / 2 * N ^ 2) ≤ ε2 ^ γ * (S * N * P) := by linarith
    have fin := le_of_mul_le_mul_left fin e2
    rcases N0.eq_or_lt with e | e
    · have : |y - y'| ≤ 0 := by rw [e]; exact n
      exact this.trans (by positivity)
    · have : c / 2 * N ≤ S * P := by
        by_contra hn; push Not at hn
        have := mul_lt_mul_of_pos_right hn e
        nlinarith
      have h3 : N ≤ 8 * S / c * P := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc]
        have : 0 ≤ S * P := mul_nonneg hS.le (norm_nonneg _)
        linarith
      exact n.trans (h3.trans (mul_le_mul_of_nonneg_left PP (by positivity)))

end

end SR06
