/- SR06YB: functions with a strict derivative at a point; the losses and the payoff of the third neighbour near a star with two equal leaves, and their symmetry. -/
import SR06YA
import SR06U

open Filter Topology

set_option linter.unusedSectionVars false

namespace SR06

open Real SR03 SR04 SR05
open SR01 hiding stk

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ} {p : E} {γ : ℝ}

/-- `f` has a strict derivative at `p`. -/
def SD (f : E → ℝ) (p : E) : Prop := ∃ m : E →L[ℝ] ℝ, HasStrictFDerivAt f m p

theorem SD.cont (h : SD f p) : ContinuousAt f p := by obtain ⟨m, h⟩ := h; exact h.continuousAt
theorem SD.of_cd (h : ContDiffAt ℝ 1 f p) : SD f p := ⟨_, h.hasStrictFDerivAt_fderiv one_ne_zero⟩
theorem SD.congr (hf : SD f p) (h : ∀ᶠ x in 𝓝 p, f x = g x) : SD g p := by obtain ⟨m, hf⟩ := hf; exact ⟨m, hf.congr_of_eventuallyEq h⟩
theorem SD.const (a : ℝ) : SD (fun _ : E => a) p := ⟨_, hasStrictFDerivAt_const _ _⟩
theorem SD.two {h : ℝ × ℝ → ℝ} (hh : SD h (f p, g p)) (hf : SD f p) (hg : SD g p) : SD (fun x => h (f x, g x)) p := by
  obtain ⟨m, hh⟩ := hh; obtain ⟨m1, hf⟩ := hf; obtain ⟨m2, hg⟩ := hg
  exact ⟨_, hh.comp p (hf.prodMk hg)⟩
theorem SD.add (hf : SD f p) (hg : SD g p) : SD (fun x => f x + g x) p := SD.two (h := fun q => q.1 + q.2) (.of_cd (by fun_prop)) hf hg
theorem SD.sub (hf : SD f p) (hg : SD g p) : SD (fun x => f x - g x) p := SD.two (h := fun q => q.1 - q.2) (.of_cd (by fun_prop)) hf hg
theorem SD.mul (hf : SD f p) (hg : SD g p) : SD (fun x => f x * g x) p := SD.two (h := fun q => q.1 * q.2) (.of_cd (by fun_prop)) hf hg
theorem SD.div (hf : SD f p) (hg : SD g p) (h : 0 < g p) : SD (fun x => f x / g x) p :=
  SD.two (h := fun q => q.1 / q.2) (.of_cd (contDiffAt_fst.div contDiffAt_snd h.ne')) hf hg
theorem SD.rpow (hf : SD f p) (h : 0 < f p) : SD (fun x => f x ^ γ) p :=
  SD.two (h := fun q => q.1 ^ γ) (.of_cd (contDiffAt_fst.rpow_const_of_ne h.ne')) hf hf

section
variable (h0 : 0 < γ) (h1 : γ < 1)
include h0 h1

theorem SD.Ph (hf : SD f p) (a : 0 < f p) (b : f p < 1) : SD (fun y => Ph γ (f y)) p := by
  unfold SR05.Ph gg
  exact (SD.const 1).div ((hf.rpow a).add (((SD.const 1).sub hf).rpow (by linarith))) (by
    have := rpow_pos_of_pos a γ; have := rpow_pos_of_pos (by linarith : 0 < 1 - f p) γ; positivity)

theorem SD.ph (hf : SD f p) (a : 0 < f p) (b : f p < 1) : SD (fun y => ph γ (f y)) p := by
  unfold SR05.ph; exact (hf.rpow a).mul (SD.Ph h0 h1 hf a b)

theorem SD.lo (hf : SD f p) (hg : SD g p) (a : 0 < f p) (b : f p < g p) (c : g p < 1) : SD (fun y => lo γ (f y) (g y)) p := by
  unfold SR05.lo
  exact (hf.rpow a).mul ((SD.Ph h0 h1 (hf.div hg (a.trans b)) (div_pos a (a.trans b)) ((div_lt_one (a.trans b)).2 b)).mul (SD.Ph h0 h1 hg (a.trans b) c))

theorem SD.win (hf : SD f p) (hg : SD g p) (a : 0 < f p) (b : 0 < g p) : SD (fun y => win (tullock γ) (f y) (g y)) p := by
  unfold SR01.win; simp only [tullock_app]
  exact (hf.rpow a).div ((hf.rpow a).add (hg.rpow b)) (by have := rpow_pos_of_pos a γ; have := rpow_pos_of_pos b γ; positivity)

theorem SD.us (hf : SD f p) (hg : SD g p) (a : 1 / 4 < f p) (b : 0 < g p) (s : f p + g p < 1) : SD (fun x => SR05.us γ (f x) (g x)) p := by
  unfold SR05.us
  exact (SD.const 1).sub (SD.two (h := fun q => xs γ q.1 q.2) (xs_sm h0 h1 ⟨b, by linarith, by linarith, Or.inr a⟩) hg hf)

theorem SD.xq (hf : SD f p) (hg : SD g p) (a : 0 < g p) (b : g p < f p) : SD (fun x => xq γ (f x) (g x) (g x ^ γ)) p := by
  have e := hg.rpow (γ := γ) a
  unfold SR06.xq pr
  exact e.mul ((SD.const 1).div (e.add ((hf.sub hg).rpow (by linarith))) (by
    have := rpow_pos_of_pos a γ; have := rpow_pos_of_pos (by linarith : 0 < f p - g p) γ; positivity))

theorem SD.fC (hg : SD g p) (a : 0 < g p) (b : g p < 1) : SD (fun x => fC γ (g x) (g x ^ γ)) p := by
  simp only [fC_self]; exact SD.ph h0 h1 hg a b

theorem SD.aa (hf : SD f p) (hg : SD g p) (a : 1 / 4 < f p) (b : 0 < g p) (s : f p + g p < 1) :
    SD (fun x => SR05.aa γ (f x) (SR05.us γ (f x) (g x)) (g x) (g x ^ γ)) p := by
  have u := SD.us h0 h1 hf hg a b s
  obtain ⟨u1, u2⟩ := us_mem h0 h1 (by linarith) b s
  have l1 : SD (fun x => SR05.lo γ (f x) (SR05.us γ (f x) (g x))) p := SD.lo h0 h1 hf u (by linarith) u1 (by linarith)
  have l2 : SD (fun x => SR05.lo γ (g x) (1 - SR05.us γ (f x) (g x))) p := SD.lo h0 h1 hg ((SD.const 1).sub u) b (by linarith) (by linarith)
  have X := ((SD.const (p := p) (1:ℝ)).sub hf).sub hg
  have w1 := SD.win h0 h1 X hf (by linarith) (by linarith)
  have w2 := SD.win h0 h1 ((SD.const (p := p) (1:ℝ)).sub hg) hg (by linarith) b
  refine SD.congr (f := fun x => (SR05.lo γ (f x) (SR05.us γ (f x) (g x)) + SR05.lo γ (g x) (1 - SR05.us γ (f x) (g x)) + 1 - SR01.win (tullock γ) (1 - f x - g x) (f x) * SR01.win (tullock γ) (1 - g x) (g x)) / 2)
    ((((l1.add l2).add (SD.const 1)).sub (w1.mul w2)).div (SD.const 2) (by norm_num)) ?_
  have ev : ∀ᶠ x in 𝓝 p, 0 < f x ∧ 0 < g x ∧ f x + g x < 1 :=
    (continuousAt_const.eventually_lt hf.cont (by linarith)).and ((continuousAt_const.eventually_lt hg.cont b).and ((hf.cont.add hg.cont).eventually_lt continuousAt_const s))
  filter_upwards [ev] with x hx
  obtain ⟨x1, x2, x3⟩ := hx
  obtain ⟨u3, u4⟩ := us_mem h0 h1 x1 x2 x3
  unfold SR05.aa; rw [cutl_eq h0 x1 x2 u3.le u4.le]; unfold cut SR01.win; simp only [tullock_app]
  rw [add_comm ((1 - g x) ^ γ)]

theorem SD.iv (hf : SD f p) (hg : SD g p) (a : 1 / 4 < f p) (b : 0 < g p) (s : f p + g p < 1) : SD (fun x => SR06.iv γ (f x) (g x)) p := by
  have u := SD.us h0 h1 hf hg a b s
  obtain ⟨u1, u2⟩ := us_mem h0 h1 (by linarith) b s
  have l2 : SD (fun x => SR05.lo γ (g x) (1 - SR05.us γ (f x) (g x))) p := SD.lo h0 h1 hg ((SD.const 1).sub u) b (by linarith) (by linarith)
  exact (l2.add (SD.ph h0 h1 hg b (by linarith))).div (SD.const 2) (by norm_num)

theorem SD.EmV (hf : SD f p) (hg : SD g p) (a : 1 / 4 < f p) (b : 0 < g p) (s : f p + g p < 1) : SD (fun x => SR06.EmV γ (f x) (g x)) p := by
  have u := SD.us h0 h1 hf hg a b s
  obtain ⟨u1, u2⟩ := us_mem h0 h1 (by linarith) b s
  have l1 : SD (fun x => SR05.lo γ (f x) (SR05.us γ (f x) (g x))) p := SD.lo h0 h1 hf u (by linarith) u1 (by linarith)
  have l2 : SD (fun x => SR05.lo γ (g x) (1 - SR05.us γ (f x) (g x))) p := SD.lo h0 h1 hg ((SD.const 1).sub u) b (by linarith) (by linarith)
  exact (SD.const 1).sub (l1.add l2)

end

/-! ### The three functions of `(ε1, ε2, C, y)` -/

/-- The loss when the third neighbour is not beaten, when he is beaten; the payoff of the third neighbour when he is not beaten and inherits. -/
noncomputable def Af (γ ε1 ε2 C y : ℝ) : ℝ := fC γ C (C ^ γ) + Nt γ ε1 ε2 C y
noncomputable def Bf (γ ε1 ε2 C y : ℝ) : ℝ :=
  N1 γ (1 / 2 - C / 2 + y) (1 / 2 - C / 2 - y) (xq γ (1 / 2 - C / 2 + y) ε1 (ε1 ^ γ)) (xq γ (1 / 2 - C / 2 - y) ε2 (ε2 ^ γ)) (EmV γ (1 / 2 - C / 2 + y) (1 / 2 - C / 2 - y))
noncomputable def Gf (γ ε1 ε2 C y : ℝ) : ℝ :=
  xq γ (1 / 2 - C / 2 + y) ε1 (ε1 ^ γ) * xq γ (1 / 2 - C / 2 - y) ε2 (ε2 ^ γ) * EmV γ (1 / 2 - C / 2 + y) (1 / 2 - C / 2 - y) +
    (1 - xq γ (1 / 2 - C / 2 + y) ε1 (ε1 ^ γ)) * xq γ (1 / 2 - C / 2 - y) ε2 (ε2 ^ γ) * iv γ (1 / 2 - C / 2 - y) C +
    xq γ (1 / 2 - C / 2 + y) ε1 (ε1 ^ γ) * (1 - xq γ (1 / 2 - C / 2 - y) ε2 (ε2 ^ γ)) * iv γ (1 / 2 - C / 2 + y) C +
    (1 - xq γ (1 / 2 - C / 2 + y) ε1 (ε1 ^ γ)) * (1 - xq γ (1 / 2 - C / 2 - y) ε2 (ε2 ^ γ)) * ph γ C

section
variable (h0 : 0 < γ) (h1 : γ < 1)
include h0 h1

theorem EmV_symm {Q R : ℝ} (hQ : 0 < Q) (hR : 0 < R) (s : Q + R < 1) : EmV γ Q R = EmV γ R Q := by
  unfold EmV; rw [us_symm h0 h1 hR hQ (by linarith), ← cut_symm, sub_sub_cancel]

theorem ABG_symm {ε1 ε2 C y : ℝ} (hC : 0 < C) (hC' : C < 1 / 4) (hy : |y| < 1 / 4) : Af γ ε1 ε2 C y = Af γ ε2 ε1 C (-y) ∧ Bf γ ε1 ε2 C y = Bf γ ε2 ε1 C (-y) ∧ Gf γ ε1 ε2 C y = Gf γ ε2 ε1 C (-y) := by
  obtain ⟨y1, y2⟩ := abs_lt.1 hy
  have e := EmV_symm h0 h1 (Q := 1 / 2 - C / 2 + y) (R := 1 / 2 - C / 2 - y) (by linarith) (by linarith) (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · unfold Af; rw [Nt_symm]
  · unfold Bf; rw [e, sub_neg_eq_add, ← sub_eq_add_neg]; unfold N1; ring
  · unfold Gf; rw [e, sub_neg_eq_add, ← sub_eq_add_neg]; ring

theorem SD.Af {e1 e2 C A B : E → ℝ} (h1' : SD e1 p) (h2 : SD e2 p) (hC : SD C p) (hA : SD A p) (hB : SD B p) (p1 : 0 < e1 p) (p1' : e1 p < A p) (p2 : 0 < e2 p) (p2' : e2 p < B p)
    (pC : 0 < C p) (pA : 1 / 4 < A p) (pB : 1 / 4 < B p) (s1 : A p + C p < 1) (s2 : B p + C p < 1) :
    SD (fun x => SR05.fC γ (C x) (C x ^ γ) + FF γ (A x) (SR05.us γ (A x) (C x)) (B x) (SR05.us γ (B x) (C x)) (e1 x) (e1 x ^ γ) (e2 x) (e2 x ^ γ) (C x) (C x ^ γ)) p := by
  have xa := SD.xq h0 h1 hA h1' p1 p1'
  have xb := SD.xq h0 h1 hB h2 p2 p2'
  have a1 := SD.aa h0 h1 hA hC pA pC s1
  have a2 := SD.aa h0 h1 hB hC pB pC s2
  have fJ := SD.fC h0 h1 hC pC (by linarith)
  have one := SD.const (p := p) (1:ℝ)
  unfold FF
  exact fJ.add ((((((xa.mul a1).add (xb.mul a2)).sub (fJ.mul (xa.add xb))).add ((one.add fJ).mul (xa.mul xb))).sub ((xa.mul xb).mul (a1.add a2))))

theorem SD.Bf {e1 e2 A B : E → ℝ} (h1' : SD e1 p) (h2 : SD e2 p) (hA : SD A p) (hB : SD B p) (p1 : 0 < e1 p) (p1' : e1 p < A p) (p2 : 0 < e2 p) (p2' : e2 p < B p)
    (pA : 1 / 4 < A p) (pB : 1 / 4 < B p) (s : A p + B p < 1) :
    SD (fun x => N1 γ (A x) (B x) (SR06.xq γ (A x) (e1 x) (e1 x ^ γ)) (SR06.xq γ (B x) (e2 x) (e2 x ^ γ)) (SR06.EmV γ (A x) (B x))) p := by
  have xa := SD.xq h0 h1 hA h1' p1 p1'
  have xb := SD.xq h0 h1 hB h2 p2 p2'
  have qA := SD.ph h0 h1 hA (by linarith) (by linarith)
  have qB := SD.ph h0 h1 hB (by linarith) (by linarith)
  have em := SD.EmV h0 h1 hA hB pA (by linarith) s
  have one := SD.const (p := p) (1:ℝ)
  unfold N1
  exact (((xa.mul qA).add (xb.mul qB)).sub ((xa.mul xb).mul (qA.add qB))).add ((xa.mul xb).mul (one.sub em))

theorem SD.Gf {e1 e2 C A B : E → ℝ} (h1' : SD e1 p) (h2 : SD e2 p) (hC : SD C p) (hA : SD A p) (hB : SD B p) (p1 : 0 < e1 p) (p1' : e1 p < A p) (p2 : 0 < e2 p) (p2' : e2 p < B p)
    (pC : 0 < C p) (pA : 1 / 4 < A p) (pB : 1 / 4 < B p) (s1 : A p + C p < 1) (s2 : B p + C p < 1) (s : A p + B p < 1) :
    SD (fun x => SR06.xq γ (A x) (e1 x) (e1 x ^ γ) * SR06.xq γ (B x) (e2 x) (e2 x ^ γ) * SR06.EmV γ (A x) (B x) +
      (1 - SR06.xq γ (A x) (e1 x) (e1 x ^ γ)) * SR06.xq γ (B x) (e2 x) (e2 x ^ γ) * SR06.iv γ (B x) (C x) +
      SR06.xq γ (A x) (e1 x) (e1 x ^ γ) * (1 - SR06.xq γ (B x) (e2 x) (e2 x ^ γ)) * SR06.iv γ (A x) (C x) +
      (1 - SR06.xq γ (A x) (e1 x) (e1 x ^ γ)) * (1 - SR06.xq γ (B x) (e2 x) (e2 x ^ γ)) * SR05.ph γ (C x)) p := by
  have xa := SD.xq h0 h1 hA h1' p1 p1'
  have xb := SD.xq h0 h1 hB h2 p2 p2'
  have i1 := SD.iv h0 h1 hA hC pA pC s1
  have i2 := SD.iv h0 h1 hB hC pB pC s2
  have qC := SD.ph h0 h1 hC pC (by linarith)
  have em := SD.EmV h0 h1 hA hB pA (by linarith) s
  have one := SD.const (p := p) (1:ℝ)
  exact ((((xa.mul xb).mul em).add (((one.sub xa).mul xb).mul i2)).add ((xa.mul (one.sub xb)).mul i1)).add (((one.sub xa).mul (one.sub xb)).mul qC)

theorem ABG_sd {ε C : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4) (hC : 0 < C) (hC' : C < 1 / 4) : SD (fun p : P4 => Af γ p.1 p.2.1 p.2.2.1 p.2.2.2) (ε, ε, C, 0) ∧
    SD (fun p : P4 => Bf γ p.1 p.2.1 p.2.2.1 p.2.2.2) (ε, ε, C, 0) ∧ SD (fun p : P4 => Gf γ p.1 p.2.1 p.2.2.1 p.2.2.2) (ε, ε, C, 0) := by
  have c1 : SD (fun p : P4 => p.1) (ε, ε, C, 0) := .of_cd (by fun_prop)
  have c2 : SD (fun p : P4 => p.2.1) (ε, ε, C, 0) := .of_cd (by fun_prop)
  have cC : SD (fun p : P4 => p.2.2.1) (ε, ε, C, 0) := .of_cd (by fun_prop)
  have cA : SD (fun p : P4 => 1 / 2 - p.2.2.1 / 2 + p.2.2.2) (ε, ε, C, 0) := .of_cd (by fun_prop)
  have cB : SD (fun p : P4 => 1 / 2 - p.2.2.1 / 2 - p.2.2.2) (ε, ε, C, 0) := .of_cd (by fun_prop)
  exact ⟨SD.Af h0 h1 c1 c2 cC cA cB hε (by simp only; linarith) hε (by simp only; linarith) hC (by simp only; linarith) (by simp only; linarith) (by simp only; linarith) (by simp only; linarith),
    SD.Bf h0 h1 c1 c2 cA cB hε (by simp only; linarith) hε (by simp only; linarith) (by simp only; linarith) (by simp only; linarith) (by simp only; linarith),
    SD.Gf h0 h1 c1 c2 cC cA cB hε (by simp only; linarith) hε (by simp only; linarith) hC (by simp only; linarith) (by simp only; linarith) (by simp only; linarith) (by simp only; linarith)
      (by simp only; linarith)⟩

omit h0 h1 in
/-- **A symmetric function with a strict derivative** is flat in the direction of `y`. -/
theorem flat {F : P4 → ℝ} {ε C : ℝ} (hF : SD F (ε, ε, C, 0)) (hs : ∀ᶠ y : ℝ in 𝓝 0, F (ε, ε, C, y) = F (ε, ε, C, -y)) {ω : ℝ} (hω : 0 < ω) :
    ∃ ζ > 0, ∀ ε1 ε2 C1 C2 y y' : ℝ, |ε1 - ε| < ζ → |ε2 - ε| < ζ → |C1 - C| < ζ → |C2 - C| < ζ → |y| < ζ → |y'| < ζ →
      |F (ε1, ε2, C1, y) - F (ε1, ε2, C1, y')| ≤ ω * |y - y'| ∧ |(F (ε1, ε2, C2, y) - F (ε1, ε2, C1, y)) - (F (ε, ε, C2, 0) - F (ε, ε, C1, 0))| ≤ ω * |C2 - C1| := by
  obtain ⟨m, hm⟩ := hF
  have m0 : m (0, 0, 0, 1) = 0 := by
    have l : HasDerivAt (fun s : ℝ => ((ε, ε, C, s) : P4)) (0, 0, 0, 1) 0 :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _)))
    have d1 : HasDerivAt (fun s : ℝ => F (ε, ε, C, s)) (m (0, 0, 0, 1)) 0 := hm.hasFDerivAt.comp_hasDerivAt (0:ℝ) l
    have d1' : HasDerivAt (fun s : ℝ => F (ε, ε, C, s)) (m (0, 0, 0, 1)) (-(0:ℝ)) := by rw [neg_zero]; exact d1
    have d2 : HasDerivAt (fun s : ℝ => F (ε, ε, C, -s)) (m (0, 0, 0, 1) * -1) 0 := d1'.comp (0:ℝ) (hasDerivAt_neg (0:ℝ))
    have := (d2.congr_of_eventuallyEq hs).unique d1
    linarith
  have ev := (Asymptotics.isLittleO_iff.1 hm.isLittleO) (half_pos hω)
  obtain ⟨ζ, hζ, H⟩ := Metric.eventually_nhds_iff.1 ev
  have nn : ∀ a b x y a' b' x' y' : ℝ, ‖((a, b, x, y) : P4) - (a', b', x', y')‖ = max |a - a'| (max |b - b'| (max |x - x'| |y - y'|)) := fun a b x y a' b' x' y' => by
    rw [Prod.mk_sub_mk, Prod.mk_sub_mk, Prod.mk_sub_mk, nE4]
  have key : ∀ a b x y a' b' x' y' : ℝ, |a - ε| < ζ → |b - ε| < ζ → |x - C| < ζ → |y| < ζ → |a' - ε| < ζ → |b' - ε| < ζ → |x' - C| < ζ → |y'| < ζ →
      |F (a, b, x, y) - F (a', b', x', y') - m (a - a', b - b', x - x', y - y')| ≤ ω / 2 * max |a - a'| (max |b - b'| (max |x - x'| |y - y'|)) := by
    intro a b x y a' b' x' y' h1 h2 h3 h4 h5 h6 h7 h8
    have := H (y := ((a, b, x, y), (a', b', x', y'))) (by
      rw [dist_eq_norm, Prod.mk_sub_mk, Prod.norm_def, nn, nn, sub_zero, sub_zero]
      exact max_lt (max_lt h1 (max_lt h2 (max_lt h3 h4))) (max_lt h5 (max_lt h6 (max_lt h7 h8))))
    simp only [Real.norm_eq_abs, nn] at this
    rwa [Prod.mk_sub_mk, Prod.mk_sub_mk, Prod.mk_sub_mk] at this
  refine ⟨ζ, hζ, fun ε1 ε2 C1 C2 y y' e1 e2 c1 c2 hy hy' => ⟨?_, ?_⟩⟩
  · have := key ε1 ε2 C1 y ε1 ε2 C1 y' e1 e2 c1 hy e1 e2 c1 hy'
    have e : ((ε1 - ε1, ε2 - ε2, C1 - C1, y - y') : P4) = (y - y') • ((0, 0, 0, 1) : P4) := by simp
    rw [e, map_smul, m0, smul_zero, sub_zero, sub_self, sub_self, sub_self, abs_zero] at this
    have a := abs_nonneg (y - y')
    rw [max_eq_right a, max_eq_right a, max_eq_right a] at this
    have := mul_nonneg hω.le a; linarith
  · have o : |ε - ε| < ζ := by rw [sub_self, abs_zero]; exact hζ
    have o' : |(0:ℝ)| < ζ := by rw [abs_zero]; exact hζ
    have k1 := key ε1 ε2 C2 y ε1 ε2 C1 y e1 e2 c2 hy e1 e2 c1 hy
    have k2 := key ε ε C2 0 ε ε C1 0 o o c2 o' o o c1 o'
    have e : ∀ a b y : ℝ, ((a - a, b - b, C2 - C1, y - y) : P4) = (0, 0, C2 - C1, 0) := fun a b y => by simp
    have a := abs_nonneg (C2 - C1)
    simp only [e, sub_self, abs_zero, max_eq_left a, max_eq_right a] at k1 k2
    obtain ⟨p1, p2⟩ := abs_le.1 k1; obtain ⟨p3, p4⟩ := abs_le.1 k2
    rw [abs_le]; constructor <;> linarith

/-- At equal halves the losses are those of the star with equal leaves. -/
theorem ABf_L {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C) (hC' : C < 1 / 4) : Af γ ε ε C 0 = L0 γ ε C ∧ Bf γ ε ε C 0 = L1 γ ε C := by
  have e : (1 - C) / 2 = 1 / 2 - C / 2 := by ring
  constructor
  · unfold Af; rw [← Nt_L0]
  · have B0 : 0 < 1 / 2 - C / 2 := by linarith
    have em : EmV γ (1 / 2 - C / 2) (1 / 2 - C / 2) = ph γ C := by
      unfold EmV; rw [← e, us_half h0 h1 (by linarith) (by linarith), (cut_half h0 h1 hC (by linarith)).1, sub_sub_cancel]
    unfold Bf L1 S1; rw [add_zero, sub_zero, em, e, fC_self, fC_self]; unfold N1 xq; ring

end

end SR06
