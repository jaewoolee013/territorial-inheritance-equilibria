/- SR04C: three neighbouring rulers, the best division of the army is unique. -/
import SR04B

open Real Set

namespace SR04

variable {γ b c x y : ℝ}

/-- What the defender `b` keeps when his territory after a successful defence is `x` (all resources are one). -/
noncomputable def pd (γ b x : ℝ) : ℝ := wn γ (b / (x - b)) * wn γ (x / (1 - x))

noncomputable def pd1 (γ b x : ℝ) : ℝ := γ * pd γ b x * ((S γ (x / (1 - x)) - S γ (b / (x - b))) / x)

noncomputable def pd2 (γ b x : ℝ) : ℝ :=
  γ * pd γ b x * (FF γ (S γ (x / (1 - x))) (S γ (b / (x - b))) (x / (1 - x)) (b / (x - b)) / x ^ 2)

theorem wn_deriv {g : ℝ → ℝ} {g' : ℝ} (hg : HasDerivAt g g' x) (h : 0 < g x) :
    HasDerivAt (fun x => wn γ (g x)) (γ * wn γ (g x) * (1 - wn γ (g x)) * (g' / g x)) x := by
  have p := hg.rpow_const (p := γ) (Or.inl h.ne')
  have q := one_add_pow_pos (γ := γ) h
  have := p.div (p.const_add 1) q.ne'
  refine this.congr_deriv ?_
  have e : g x ^ (γ - 1) = g x ^ γ / g x := rpow_sub_one h.ne' _
  rw [e]
  unfold wn
  have : g x ≠ 0 := h.ne'
  field_simp

theorem S_eq_wn {v : ℝ} (hv : 0 < v) : S γ v = (1 - wn γ v) * (1 + v) := by
  have := one_add_pow_pos (γ := γ) hv
  rw [S, wn]; field_simp; ring

theorem pd1_eq (hb : 0 < b) (h : b < x) (h1 : x < 1) : pd1 γ b x = γ * pd γ b x *
    ((1 - wn γ (x / (1 - x))) / (x * (1 - x)) - (1 - wn γ (b / (x - b))) / (x - b)) := by
  have a1 : 0 < x - b := by linarith
  have a2 : 0 < 1 - x := by linarith
  have a3 : 0 < x := by linarith
  rw [pd1, S_eq_wn (div_pos a3 a2), S_eq_wn (div_pos hb a1)]
  congr 1
  field_simp
  ring

theorem pd_deriv (hb : 0 < b) (h : b < x) (h1 : x < 1) : HasDerivAt (pd γ b) (pd1 γ b x) x := by
  have a1 : 0 < x - b := by linarith
  have a2 : 0 < 1 - x := by linarith
  have a3 : 0 < x := by linarith
  have g1 : HasDerivAt (fun x => b / (x - b)) (- b / (x - b) ^ 2) x := by
    have := ((hasDerivAt_id x).sub_const b).fun_inv a1.ne'
    simp only [id] at this
    refine (this.const_mul b).congr_deriv ?_; ring
  have g2 : HasDerivAt (fun x => x / (1 - x)) (1 / (1 - x) ^ 2) x := by
    refine ((hasDerivAt_id x).div ((hasDerivAt_id x).const_sub 1) a2.ne').congr_deriv ?_
    simp only [id]; field_simp; ring
  have := (wn_deriv (γ := γ) g1 (div_pos hb a1)).mul (wn_deriv (γ := γ) g2 (div_pos a3 a2))
  refine this.congr_deriv ?_
  rw [pd1_eq hb h h1, pd]
  field_simp
  ring

theorem pd1_deriv (hb : 0 < b) (h : b < x) (h1 : x < 1) : HasDerivAt (pd1 γ b) (pd2 γ b x) x := by
  have a1 : 0 < x - b := by linarith
  have a2 : 0 < 1 - x := by linarith
  have a3 : 0 < x := by linarith
  have g1 : HasDerivAt (fun x => b / (x - b)) (- b / (x - b) ^ 2) x := by
    have := ((hasDerivAt_id x).sub_const b).fun_inv a1.ne'
    simp only [id] at this
    refine (this.const_mul b).congr_deriv ?_; ring
  have g2 : HasDerivAt (fun x => x / (1 - x)) (1 / (1 - x) ^ 2) x := by
    refine ((hasDerivAt_id x).div ((hasDerivAt_id x).const_sub 1) a2.ne').congr_deriv ?_
    simp only [id]; field_simp; ring
  have w1 := wn_deriv (γ := γ) g1 (div_pos hb a1)
  have w2 := wn_deriv (γ := γ) g2 (div_pos a3 a2)
  have d1 := (w2.const_sub 1).div ((hasDerivAt_id x).mul ((hasDerivAt_id x).const_sub 1)) (by simp only [Pi.mul_apply, id]; positivity)
  have d2 := (w1.const_sub 1).div ((hasDerivAt_id x).sub_const b) (by simp only [id]; exact a1.ne')
  have dd := ((pd_deriv (γ := γ) hb h h1).const_mul γ).mul (d1.sub d2)
  have ev : pd1 γ b =ᶠ[nhds x] (fun y => γ * pd γ b y) * ((fun x => 1 - wn γ (x / (1 - x))) / (id * fun x => 1 - id x) -
      (fun x => 1 - wn γ (b / (x - b))) / fun x => id x - b) := by
    filter_upwards [Ioo_mem_nhds h h1] with y hy
    rw [pd1_eq hb hy.1 hy.2]; rfl
  refine (dd.congr_of_eventuallyEq ev).congr_deriv ?_
  rw [pd1_eq hb h h1, pd2, S_eq_wn (div_pos a3 a2), S_eq_wn (div_pos hb a1)]
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.div_apply, id]
  unfold FF
  generalize wn γ (x / (1 - x)) = B
  generalize wn γ (b / (x - b)) = A
  generalize pd γ b x = P
  field_simp
  ring

/-- What the attacker loses to the two defenders. -/
noncomputable def lf (γ b c x : ℝ) : ℝ := pd γ b x + pd γ c (1 - x)

theorem lf_deriv (hb : 0 < b) (hc : 0 < c) (h : b < x) (h1 : x < 1 - c) :
    HasDerivAt (lf γ b c) (pd1 γ b x - pd1 γ c (1 - x)) x := by
  have a := pd_deriv (γ := γ) hb h (by linarith)
  have b' := (pd_deriv (γ := γ) (b := c) (x := 1 - x) hc (by linarith) (by linarith)).comp x ((hasDerivAt_id x).const_sub 1)
  refine (a.add b').congr_deriv ?_
  ring

theorem lf1_deriv (hb : 0 < b) (hc : 0 < c) (h : b < x) (h1 : x < 1 - c) :
    HasDerivAt (fun x => pd1 γ b x - pd1 γ c (1 - x)) (pd2 γ b x + pd2 γ c (1 - x)) x := by
  have a := pd1_deriv (γ := γ) hb h (by linarith)
  have b' := (pd1_deriv (γ := γ) (b := c) (x := 1 - x) hc (by linarith) (by linarith)).comp x ((hasDerivAt_id x).const_sub 1)
  refine (a.sub b').congr_deriv ?_
  ring

/-- A function whose derivative is positive at each of its zeros has at most one zero. -/
theorem zero_unique {f f' : ℝ → ℝ} {p q x₁ x₂ : ℝ} (hd : ∀ x ∈ Ioo p q, HasDerivAt f (f' x) x)
    (hz : ∀ x ∈ Ioo p q, f x = 0 → 0 < f' x) (h1 : x₁ ∈ Ioo p q) (h2 : x₂ ∈ Ioo p q) (e1 : f x₁ = 0) (e2 : f x₂ = 0) :
    x₁ = x₂ := by
  have key : ∀ x₁ ∈ Ioo p q, ∀ x₂ ∈ Ioo p q, f x₁ = 0 → f x₂ = 0 → ¬ x₁ < x₂ := by
    intro x₁ h1 x₂ h2 e1 e2 hlt
    have sub : ∀ x ∈ Icc x₁ x₂, x ∈ Ioo p q := fun x hx => ⟨h1.1.trans_le hx.1, hx.2.trans_lt h2.2⟩
    have nn : ∀ x ∈ Icc x₁ x₂, -f x ≤ 0 := fun x hx =>
      image_le_of_deriv_right_lt_deriv_boundary' (f := fun x => - f x) (f' := fun x => - f' x) (B := fun _ => 0) (B' := fun _ => 0)
        (fun x hx => (hd x (sub x hx)).neg.continuousAt.continuousWithinAt)
        (fun x hx => (hd x (sub x (Ico_subset_Icc_self hx))).neg.hasDerivWithinAt)
        (by simp [e1]) continuousOn_const (fun x _ => hasDerivWithinAt_const _ _ _)
        (fun x hx e => by have := hz x (sub x (Ico_subset_Icc_self hx)) (by simpa using e); simpa using this) hx
    have t := (hasDerivAt_iff_tendsto_slope.1 (hd x₂ h2)).mono_left (nhdsWithin_mono x₂ (show Iio x₂ ⊆ {x₂}ᶜ from fun x hx => ne_of_lt hx))
    have : f' x₂ ≤ 0 := by
      refine le_of_tendsto t ?_
      filter_upwards [Ioo_mem_nhdsLT hlt] with x hx
      have := nn x ⟨hx.1.le, hx.2.le⟩
      rw [slope_def_field, e2]
      exact div_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [hx.2])
    linarith [hz x₂ h2 e2]
  rcases lt_trichotomy x₁ x₂ with h | h | h
  · exact absurd h (key x₁ h1 x₂ h2 e1 e2)
  · exact h
  · exact absurd h (key x₂ h2 x₁ h1 e2 e1)

end SR04
