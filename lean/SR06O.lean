/- SR06O: functions of several variables that are Lipschitz near a point. -/
import SR06N
import SR05T

open Filter Topology

namespace SR06

open Real SR03 SR04 SR05
open SR01 hiding stk

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- `f` is Lipschitz in a neighbourhood of `p`. -/
def LL (f : E → F) (p : E) : Prop := ∃ L : NNReal, ∃ s ∈ 𝓝 p, LipschitzOnWith L f s

variable {f g : E → ℝ} {p : E} {γ : ℝ}

theorem LL.cont {f : E → F} (h : LL f p) : ContinuousAt f p := by
  obtain ⟨L, s, hs, H⟩ := h
  exact H.continuousOn.continuousAt hs

theorem LL.of_cd {f : E → F} (h : ContDiffAt ℝ 1 f p) : LL f p := h.exists_lipschitzOnWith

theorem LL.comp {f : E → F} {g : F → G} (hg : LL g (f p)) (hf : LL f p) : LL (fun x => g (f x)) p := by
  have c := hf.cont
  obtain ⟨L, s, hs, H⟩ := hf
  obtain ⟨L', s', hs', H'⟩ := hg
  refine ⟨L' * L, s ∩ f ⁻¹' s', inter_mem hs (c hs'), ?_⟩
  exact H'.comp (H.mono Set.inter_subset_left) fun x hx => hx.2

theorem LL.pair {f : E → F} {g : E → G} (hf : LL f p) (hg : LL g p) : LL (fun x => (f x, g x)) p := by
  obtain ⟨L, s, hs, H⟩ := hf
  obtain ⟨L', s', hs', H'⟩ := hg
  exact ⟨max L L', s ∩ s', inter_mem hs hs', (H.mono Set.inter_subset_left).prodMk (H'.mono Set.inter_subset_right)⟩

theorem LL.congr {f g : E → F} (hf : LL f p) (h : ∀ᶠ x in 𝓝 p, g x = f x) : LL g p := by
  obtain ⟨L, s, hs, H⟩ := hf
  exact ⟨L, s ∩ {x | g x = f x}, inter_mem hs h, fun x hx y hy => by rw [hx.2, hy.2]; exact H hx.1 hy.1⟩

theorem LL.const (a : F) : LL (fun _ : E => a) p := LL.of_cd contDiffAt_const

theorem LL.two {h : ℝ × ℝ → ℝ} (hh : ContDiffAt ℝ 1 h (f p, g p)) (hf : LL f p) (hg : LL g p) : LL (fun x => h (f x, g x)) p :=
  LL.comp (f := fun x => (f x, g x)) (g := h) (LL.of_cd hh) (hf.pair hg)

theorem LL.add (hf : LL f p) (hg : LL g p) : LL (fun x => f x + g x) p := LL.two (h := fun q => q.1 + q.2) (by fun_prop) hf hg
theorem LL.sub (hf : LL f p) (hg : LL g p) : LL (fun x => f x - g x) p := LL.two (h := fun q => q.1 - q.2) (by fun_prop) hf hg
theorem LL.mul (hf : LL f p) (hg : LL g p) : LL (fun x => f x * g x) p := LL.two (h := fun q => q.1 * q.2) (by fun_prop) hf hg
theorem LL.div (hf : LL f p) (hg : LL g p) (h : 0 < g p) : LL (fun x => f x / g x) p :=
  LL.two (h := fun q => q.1 / q.2) (contDiffAt_fst.div contDiffAt_snd h.ne') hf hg
theorem LL.rpow (hf : LL f p) (h : 0 < f p) : LL (fun x => f x ^ γ) p :=
  LL.comp (g := fun u : ℝ => u ^ γ) (LL.of_cd (Real.contDiffAt_rpow_const_of_ne h.ne')) hf

/-- The bound in numbers. -/
theorem LL.num (hf : LL f p) : ∃ L > 0, ∃ r > 0, ∀ x y, ‖x - p‖ < r → ‖y - p‖ < r → |f x - f y| ≤ L * ‖x - y‖ := by
  obtain ⟨L, s, hs, H⟩ := hf
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.1 hs
  refine ⟨L + 1, by positivity, r, hr, fun x y hx hy => ?_⟩
  have := H.dist_le_mul x (hs (by rwa [Metric.mem_ball, dist_eq_norm])) y (hs (by rwa [Metric.mem_ball, dist_eq_norm]))
  rw [Real.dist_eq, dist_eq_norm] at this
  have := norm_nonneg (x - y)
  linarith

theorem LL.of_num {L r : ℝ} (hL : 0 ≤ L) (hr : 0 < r) (h : ∀ x y, ‖x - p‖ < r → ‖y - p‖ < r → |f x - f y| ≤ L * ‖x - y‖) : LL f p := by
  refine ⟨⟨L, hL⟩, Metric.ball p r, Metric.ball_mem_nhds _ hr, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hx hy
  rw [Real.dist_eq, dist_eq_norm]; exact h x y hx hy

section
variable (h0 : 0 < γ) (h1 : γ < 1)
include h0 h1

theorem LL.Ph (hf : LL f p) (a : 0 < f p) (b : f p < 1) : LL (fun y => Ph γ (f y)) p := by
  unfold SR05.Ph gg
  exact (LL.const 1).div ((hf.rpow a).add (((LL.const 1).sub hf).rpow (by linarith))) (by
    have := rpow_pos_of_pos a γ; have := rpow_pos_of_pos (by linarith : 0 < 1 - f p) γ; positivity)

theorem LL.ph (hf : LL f p) (a : 0 < f p) (b : f p < 1) : LL (fun y => ph γ (f y)) p := by
  unfold SR05.ph; exact (hf.rpow a).mul (LL.Ph h0 h1 hf a b)

theorem LL.lo (hf : LL f p) (hg : LL g p) (a : 0 < f p) (b : f p < g p) (c : g p < 1) : LL (fun y => lo γ (f y) (g y)) p := by
  unfold SR05.lo
  exact (hf.rpow a).mul ((LL.Ph h0 h1 (hf.div hg (a.trans b)) (div_pos a (a.trans b)) ((div_lt_one (a.trans b)).2 b)).mul (LL.Ph h0 h1 hg (a.trans b) c))

theorem LL.win (hf : LL f p) (hg : LL g p) (a : 0 < f p) (b : 0 < g p) : LL (fun y => win (tullock γ) (f y) (g y)) p := by
  unfold SR01.win; simp only [tullock_app]
  exact (hf.rpow a).div ((hf.rpow a).add (hg.rpow b)) (by have := rpow_pos_of_pos a γ; have := rpow_pos_of_pos b γ; positivity)

theorem LL.ae {h : E → ℝ} (hf : LL f p) (hg : LL g p) (hh : LL h p) (a : 0 < f p) (b : 0 < g p) (c : 0 < h p) :
    LL (fun y => ae (tullock γ) (f y) (g y) (h y)) p := by
  unfold SR04.ae; exact (LL.win h0 h1 hg hf b a).mul (LL.win h0 h1 (hg.add hf) hh (by linarith) c)

theorem LL.am {h : E → ℝ} (hf : LL f p) (hg : LL g p) (hh : LL h p) (a : 0 < f p) (b : 0 < g p) (c : 0 < h p) :
    LL (fun y => am (tullock γ) (f y) (g y) (h y)) p := by
  unfold SR04.am; exact ((LL.const 1).sub (LL.win h0 h1 hg hf b a)).mul (LL.win h0 h1 (hf.add hg) hh (by linarith) c)

theorem LL.ah {h : E → ℝ} (hf : LL f p) (hg : LL g p) (hh : LL h p) (a : 0 < f p) (b : 0 < g p) (c : 0 < h p) :
    LL (fun y => ah (tullock γ) (f y) (g y) (h y)) p := by
  unfold SR04.ah; exact LL.win h0 h1 hh (hf.add hg) c (by linarith)

/-- The best division between two dust armies. -/
theorem LL.us_dust {b : ℝ} (hb : 0 < b) : ∃ r > 0, ∀ {f g : E → ℝ} {p : E}, LL f p → LL g p → 0 < f p → f p < r → 0 < g p → g p < r → |f p ^ γ / g p ^ γ - b| < r → LL (fun x => us γ (f x) (g x)) p := by
  obtain ⟨L, hL, r, hr, H⟩ := dust_lip h0 h1 (θ0 := b / (b + 1)) (by positivity) (by rw [div_lt_one (by positivity)]; linarith)
  obtain ⟨L', hL', r', hr', H'⟩ := dust_lip h0 h1 (θ0 := 1 / (b + 1)) (by positivity) (by rw [div_lt_one (by positivity)]; linarith)
  refine ⟨min (min r r') (1 / 4), by positivity, fun {f g p} hf hg a a' c c' d => ?_⟩
  have q1 := (min_le_left (min r r') (1 / 4)).trans (min_le_left _ _); have q2 := (min_le_left (min r r') (1 / 4)).trans (min_le_right _ _); have q3 := min_le_right (min r r') (1 / 4)
  have hu := hf.rpow (γ := γ) a; have hv := hg.rpow (γ := γ) c
  have u0 := rpow_pos_of_pos a γ; have v0 := rpow_pos_of_pos c γ
  obtain ⟨L1, l1, r1, hr1, H1⟩ := hf.num; obtain ⟨L2, l2, r2, hr2, H2⟩ := hg.num
  obtain ⟨L3, l3, r3, hr3, H3⟩ := hu.num; obtain ⟨L4, l4, r4, hr4, H4⟩ := hv.num
  have hR : LL (fun q : ℝ × ℝ => q.1 / (q.1 + q.2)) (f p ^ γ, g p ^ γ) := LL.of_cd (contDiffAt_fst.div (contDiffAt_fst.add contDiffAt_snd) (by simp only; positivity))
  have hR' : LL (fun q : ℝ × ℝ => q.1 / (q.1 + q.2)) (g p ^ γ, f p ^ γ) := LL.of_cd (contDiffAt_fst.div (contDiffAt_fst.add contDiffAt_snd) (by simp only; positivity))
  obtain ⟨L5, l5, r5, hr5, H5⟩ := hR.num; obtain ⟨L6, l6, r6, hr6, H6⟩ := hR'.num
  have rat : |f p ^ γ / (f p ^ γ + g p ^ γ) - b / (b + 1)| < min r r' ∧ |g p ^ γ / (g p ^ γ + f p ^ γ) - 1 / (b + 1)| < min r r' := by
    have q0 : 0 < f p ^ γ / g p ^ γ := by positivity
    have e1 : f p ^ γ / (f p ^ γ + g p ^ γ) = f p ^ γ / g p ^ γ / (f p ^ γ / g p ^ γ + 1) := by field_simp
    have e1' : g p ^ γ / (g p ^ γ + f p ^ γ) = 1 / (f p ^ γ / g p ^ γ + 1) := by field_simp; ring
    set q := f p ^ γ / g p ^ γ
    have e2 : q / (q + 1) - b / (b + 1) = (q - b) / ((q + 1) * (b + 1)) := by field_simp; ring
    have e2' : 1 / (q + 1) - 1 / (b + 1) = -((q - b) / ((q + 1) * (b + 1))) := by field_simp; ring
    have k : |(q - b) / ((q + 1) * (b + 1))| < min r r' := by
      rw [abs_div, abs_of_pos (by positivity : 0 < (q + 1) * (b + 1))]
      exact (div_le_self (abs_nonneg _) (by nlinarith)).trans_lt (d.trans_le (min_le_left _ _))
    rw [e1, e1', e2, e2', abs_neg]; exact ⟨k, k⟩
  have cf := hf.cont; have cg := hg.cont; have cu : ContinuousAt (fun x => f x ^ γ) p := hu.cont; have cv : ContinuousAt (fun x => g x ^ γ) p := hv.cont
  -- all pairs of points near `p`
  have ev1 : ∀ᶠ x in 𝓝 p, 0 < f x ∧ f x < min (min r r') (1 / 4) ∧ 0 < g x ∧ g x < min (min r r') (1 / 4) :=
    (continuousAt_const.eventually_lt cf a).and ((cf.eventually_lt continuousAt_const a').and ((continuousAt_const.eventually_lt cg c).and (cg.eventually_lt continuousAt_const c')))
  have ev2 : ∀ᶠ x in 𝓝 p, |f x ^ γ - f p ^ γ| < min r5 r6 ∧ |g x ^ γ - g p ^ γ| < min r5 r6 :=
    ((cu.sub continuousAt_const).abs.eventually_lt continuousAt_const (by simp only [Pi.sub_apply, sub_self, abs_zero]; positivity)).and
      ((cv.sub continuousAt_const).abs.eventually_lt continuousAt_const (by simp only [Pi.sub_apply, sub_self, abs_zero]; positivity))
  have c1 : ContinuousAt (fun z : E × E => f z.1 ^ γ / (f z.1 ^ γ + g z.2 ^ γ)) (p, p) := by
    have a1 : ContinuousAt (fun z : E × E => f z.1 ^ γ) (p, p) := ContinuousAt.comp (g := fun x => f x ^ γ) (f := Prod.fst) cu continuousAt_fst
    have a2 : ContinuousAt (fun z : E × E => g z.2 ^ γ) (p, p) := ContinuousAt.comp (g := fun x => g x ^ γ) (f := Prod.snd) cv continuousAt_snd
    exact a1.div (a1.add a2) (by positivity)
  have c2 : ContinuousAt (fun z : E × E => g z.1 ^ γ / (g z.1 ^ γ + f z.2 ^ γ)) (p, p) := by
    have a1 : ContinuousAt (fun z : E × E => g z.1 ^ γ) (p, p) := ContinuousAt.comp (g := fun x => g x ^ γ) (f := Prod.fst) cv continuousAt_fst
    have a2 : ContinuousAt (fun z : E × E => f z.2 ^ γ) (p, p) := ContinuousAt.comp (g := fun x => f x ^ γ) (f := Prod.snd) cu continuousAt_snd
    exact a1.div (a1.add a2) (by positivity)
  have ev3 : ∀ᶠ z in 𝓝 (p, p), |f z.1 ^ γ / (f z.1 ^ γ + g z.2 ^ γ) - b / (b + 1)| < min r r' ∧ |g z.1 ^ γ / (g z.1 ^ γ + f z.2 ^ γ) - 1 / (b + 1)| < min r r' :=
    ((c1.sub continuousAt_const).abs.eventually_lt continuousAt_const rat.1).and ((c2.sub continuousAt_const).abs.eventually_lt continuousAt_const rat.2)
  obtain ⟨r7, hr7, H7⟩ := Metric.eventually_nhds_iff.1 (ev1.and ev2)
  obtain ⟨r8, hr8, H8⟩ := Metric.eventually_nhds_iff.1 ev3
  refine LL.of_num (L := L * (L1 + L3 + L5 * L3) + L' * (L2 + L4 + L6 * L4)) (r := min (min (min r1 r2) (min r3 r4)) (min r7 r8)) (by positivity) (by positivity) fun x y hx hy => ?_
  have m1 := (min_le_left (min (min r1 r2) (min r3 r4)) (min r7 r8)).trans ((min_le_left _ _).trans (min_le_left _ _))
  have m2 := (min_le_left (min (min r1 r2) (min r3 r4)) (min r7 r8)).trans ((min_le_left _ _).trans (min_le_right _ _))
  have m3 := (min_le_left (min (min r1 r2) (min r3 r4)) (min r7 r8)).trans ((min_le_right _ _).trans (min_le_left _ _))
  have m4 := (min_le_left (min (min r1 r2) (min r3 r4)) (min r7 r8)).trans ((min_le_right _ _).trans (min_le_right _ _))
  have m7 := (min_le_right (min (min r1 r2) (min r3 r4)) (min r7 r8)).trans (min_le_left _ _); have m8 := (min_le_right (min (min r1 r2) (min r3 r4)) (min r7 r8)).trans (min_le_right _ _)
  have nx : dist x p < min r7 r8 := by rw [dist_eq_norm]; exact hx.trans_le (min_le_right _ _)
  have ny : dist y p < min r7 r8 := by rw [dist_eq_norm]; exact hy.trans_le (min_le_right _ _)
  obtain ⟨⟨x1, x2, x3, x4⟩, x5, x6⟩ := H7 (nx.trans_le (min_le_left _ _)); obtain ⟨⟨y1, y2, y3, y4⟩, y5, y6⟩ := H7 (ny.trans_le (min_le_left _ _))
  have pr : ∀ {s t : E}, dist s p < min r7 r8 → dist t p < min r7 r8 → dist (s, t) (p, p) < r8 := fun hs ht => by
    rw [Prod.dist_eq]; exact max_lt (hs.trans_le (min_le_right _ _)) (ht.trans_le (min_le_right _ _))
  have g1 := (H8 (pr nx nx)).1; have g2 := (H8 (pr ny nx)).1; have g3 := (H8 (pr nx ny)).2; have g4 := (H8 (pr ny ny)).2
  simp only at g1 g2 g3 g4
  have nr1 := min_le_left r r'; have nr2 := min_le_right r r'; have nr5 := min_le_left r5 r6; have nr6 := min_le_right r5 r6
  have s1 := H (f y) (g x) (f x) y1 (by linarith) x3 (by linarith) x1 (by linarith) (by linarith) (by linarith)
  have s2 := H' (g y) (f y) (g x) y3 (by linarith) y1 (by linarith) x3 (by linarith) (by linarith) (by linarith)
  have t1 : us γ (f y) (g x) = 1 - us γ (g x) (f y) := us_symm h0 h1 x3 y1 (by linarith)
  have t2 : us γ (f y) (g y) = 1 - us γ (g y) (f y) := us_symm h0 h1 y3 y1 (by linarith)
  have e1 := H1 y x (by linarith) (by linarith); have e2 := H2 y x (by linarith) (by linarith); have e3 := H3 y x (by linarith) (by linarith); have e4 := H4 y x (by linarith) (by linarith)
  rw [norm_sub_rev] at e1 e2 e3 e4
  have two : ∀ {a b c d r : ℝ}, |a - c| < r → |b - d| < r → ‖((a, b) : ℝ × ℝ) - (c, d)‖ < r := fun h h' => by
    rw [Prod.mk_sub_mk, Prod.norm_def]; exact max_lt h h'
  have one : ∀ a b c : ℝ, ‖((a, b) : ℝ × ℝ) - (c, b)‖ = |a - c| := fun a b c => by rw [Prod.mk_sub_mk, sub_self, Prod.norm_def]; simp
  have e5 := H5 (f y ^ γ, g x ^ γ) (f x ^ γ, g x ^ γ) (two (by linarith) (by linarith)) (two (by linarith) (by linarith))
  have e6 := H6 (g y ^ γ, f y ^ γ) (g x ^ γ, f y ^ γ) (two (by linarith) (by linarith)) (two (by linarith) (by linarith))
  rw [one] at e5 e6
  simp only at e5 e6 e3 e4
  have e5' := e5.trans (mul_le_mul_of_nonneg_left e3 l5.le)
  have e6' := e6.trans (mul_le_mul_of_nonneg_left e4 l6.le)
  have k1 := s1.trans (mul_le_mul_of_nonneg_left (by linarith :
    _ ≤ L1 * ‖x - y‖ + L3 * ‖x - y‖ + L5 * (L3 * ‖x - y‖)) hL.le)
  have k2 := s2.trans (mul_le_mul_of_nonneg_left (by linarith :
    _ ≤ L2 * ‖x - y‖ + L4 * ‖x - y‖ + L6 * (L4 * ‖x - y‖)) hL'.le)
  have : us γ (f x) (g x) - us γ (f y) (g y) = (us γ (f x) (g x) - us γ (f y) (g x)) - (us γ (g x) (f y) - us γ (g y) (f y)) := by rw [t1, t2]; ring
  rw [this]
  refine (abs_sub _ _).trans ?_
  calc _ ≤ _ := add_le_add k1 k2
    _ = _ := by ring

/-- The best division between a half and dust. -/
theorem LL.us_half : ∃ r > 0, ∀ {f g : E → ℝ} {p : E}, LL f p → LL g p → |f p - 1 / 2| < r → 0 < g p → g p < r → LL (fun x => us γ (f x) (g x)) p := by
  obtain ⟨L, hL, r, hr, H⟩ := half_lip h0 h1
  refine ⟨r, hr, fun {f g p} hf hg a b c => ?_⟩
  have hv := hg.rpow (γ := γ) b
  obtain ⟨L1, l1, r1, hr1, H1⟩ := hf.num; obtain ⟨L2, l2, r2, hr2, H2⟩ := hg.num; obtain ⟨L3, l3, r3, hr3, H3⟩ := hv.num
  have ev : ∀ᶠ x in 𝓝 p, |f x - 1 / 2| < r ∧ 0 < g x ∧ g x < r :=
    ((hf.cont.sub continuousAt_const).abs.eventually_lt continuousAt_const a).and ((continuousAt_const.eventually_lt hg.cont b).and (hg.cont.eventually_lt continuousAt_const c))
  obtain ⟨r4, hr4, H4⟩ := Metric.eventually_nhds_iff.1 ev
  refine LL.of_num (L := L * (L1 + L2 + L3)) (r := min (min r1 r2) (min r3 r4)) (by positivity) (by positivity) fun x y hx hy => ?_
  have m1 := (min_le_left (min r1 r2) (min r3 r4)).trans (min_le_left _ _); have m2 := (min_le_left (min r1 r2) (min r3 r4)).trans (min_le_right _ _)
  have m3 := (min_le_right (min r1 r2) (min r3 r4)).trans (min_le_left _ _); have m4 := (min_le_right (min r1 r2) (min r3 r4)).trans (min_le_right _ _)
  obtain ⟨x1, x2, x3⟩ := H4 (y := x) (by rw [dist_eq_norm]; linarith); obtain ⟨y1, y2, y3⟩ := H4 (y := y) (by rw [dist_eq_norm]; linarith)
  have := H (f y) (g y) (f x) (g x) y1 y2 y3 x1 x2 x3
  refine this.trans ?_
  have e1 := H1 y x (by linarith) (by linarith); have e2 := H2 y x (by linarith) (by linarith); have e3 := H3 y x (by linarith) (by linarith)
  rw [norm_sub_rev] at e1 e2 e3
  calc _ ≤ L * (L1 * ‖x - y‖ + L2 * ‖x - y‖ + L3 * ‖x - y‖) := mul_le_mul_of_nonneg_left (by linarith) hL.le
    _ = _ := by ring

end

end SR06
