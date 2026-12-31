/- SR04BQ: the best division of the middle ruler depends smoothly on the shares of the outer rulers. -/
import SR04BP
import SR04F

open Real Set Filter Topology

namespace SR04

open SR01 SR03

variable {γ b c x : ℝ}

/-! ### Roots of smooth equations -/

theorem strict_eps {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : E → ℝ} {G' : E →L[ℝ] ℝ} {a : E} (h : HasStrictFDerivAt G G' a) {e : ℝ} (he : 0 < e) :
    ∃ r > 0, ∀ u v, ‖u - a‖ < r → ‖v - a‖ < r → |G u - G v - G' (u - v)| ≤ e * ‖u - v‖ := by
  have := h.isLittleO.def he
  rw [Metric.eventually_nhds_iff] at this
  obtain ⟨r, hr, H⟩ := this
  refine ⟨r, hr, fun u v hu hv => ?_⟩
  have := H (y := (u, v)) (by rw [Prod.dist_eq]; exact max_lt (by rwa [dist_eq_norm]) (by rwa [dist_eq_norm]))
  simpa [Real.norm_eq_abs] using this

/-- A continuous solution of a smooth equation is smooth. -/
theorem root_strict {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E × ℝ → ℝ} {F' : E × ℝ →L[ℝ] ℝ} {a : E} {σ : E → ℝ} {ν : ℝ}
    (h : HasStrictFDerivAt F F' (a, σ a)) (hν : F' (0, 1) = ν) (ν0 : 0 < ν) (hc : ContinuousAt σ a) (hz : ∀ᶠ p in 𝓝 a, F (p, σ p) = 0) :
    HasStrictFDerivAt σ (-(ν⁻¹ • F'.comp (ContinuousLinearMap.inl ℝ E ℝ))) a := by
  set m : E →L[ℝ] ℝ := F'.comp (ContinuousLinearMap.inl ℝ E ℝ) with hm
  have split : ∀ (v : E) (s : ℝ), F' (v, s) = m v + s * ν := fun v s => by
    have : (v, s) = ContinuousLinearMap.inl ℝ E ℝ v + s • ((0 : E), (1:ℝ)) := by simp
    rw [this, map_add, map_smul, hν, hm]; rfl
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro e he
  set N := ‖m‖ with hN
  have N0 : 0 ≤ N := norm_nonneg _
  set C := 2 * (N + ν) / ν with hC
  have C0 : 0 < C := by rw [hC]; positivity
  set e1 := min (ν / 2) (e * ν / (1 + C)) with he1
  have e10 : 0 < e1 := by rw [he1]; positivity
  have e1a : e1 ≤ ν / 2 := min_le_left _ _
  have e1b : e1 * (1 + C) ≤ e * ν := by
    have := mul_le_mul_of_nonneg_right (min_le_right (ν / 2) (e * ν / (1 + C))) (by positivity : 0 ≤ 1 + C)
    rwa [div_mul_cancel₀ _ (by positivity)] at this
  obtain ⟨r, r0, H⟩ := strict_eps h e10
  obtain ⟨r1, r10, H1⟩ := Metric.continuousAt_iff.1 hc r r0
  obtain ⟨r2, r20, H2⟩ := Metric.eventually_nhds_iff.1 hz
  rw [Metric.eventually_nhds_iff]
  refine ⟨min r (min r1 r2), by positivity, fun pq hpq => ?_⟩
  obtain ⟨p, q⟩ := pq
  rw [Prod.dist_eq] at hpq
  have hp := (le_max_left _ _).trans_lt hpq
  have hq := (le_max_right _ _).trans_lt hpq
  simp only [lt_min_iff] at hp hq
  have near : ∀ {p : E}, dist p a < r → dist p a < r1 → ‖(p, σ p) - (a, σ a)‖ < r := fun {p} g1 g2 => by
    rw [← dist_eq_norm, Prod.dist_eq]; exact max_lt g1 (H1 g2)
  have g := H (p, σ p) (q, σ q) (near hp.1 hp.2.1) (near hq.1 hq.2.1)
  rw [H2 hp.2.2, H2 hq.2.2, sub_zero, zero_sub, abs_neg, Prod.mk_sub_mk, split] at g
  set d := σ p - σ q with hd
  have nn : ‖(p - q, d)‖ ≤ ‖p - q‖ + |d| := by
    rw [Prod.norm_def]; exact max_le (le_add_of_nonneg_right (abs_nonneg d)) (le_add_of_nonneg_left (norm_nonneg (p - q)))
  have g2 := g.trans (mul_le_mul_of_nonneg_left nn e10.le)
  have mb : |m (p - q)| ≤ N * ‖p - q‖ := m.le_opNorm _
  have dn : |d| * ν ≤ N * ‖p - q‖ + e1 * (‖p - q‖ + |d|) := by
    have t1 : |d * ν| ≤ |m (p - q) + d * ν| + |m (p - q)| := by
      have := abs_sub (m (p - q) + d * ν) (m (p - q))
      rwa [add_sub_cancel_left] at this
    calc |d| * ν = |d * ν| := by rw [abs_mul, abs_of_pos ν0]
      _ ≤ |m (p - q) + d * ν| + |m (p - q)| := t1
      _ ≤ N * ‖p - q‖ + e1 * (‖p - q‖ + |d|) := by linarith [g2, mb]
  have dC : |d| ≤ C * ‖p - q‖ := by
    have h1 : e1 * |d| ≤ ν / 2 * |d| := mul_le_mul_of_nonneg_right e1a (abs_nonneg _)
    have h2 : e1 * ‖p - q‖ ≤ ν * ‖p - q‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    rw [hC, div_mul_eq_mul_div, le_div_iff₀ ν0]
    nlinarith
  have fin : |d + ν⁻¹ * m (p - q)| ≤ e * ‖p - q‖ := by
    have h1 : d + ν⁻¹ * m (p - q) = ν⁻¹ * (m (p - q) + d * ν) := by field_simp; ring
    rw [h1, abs_mul, abs_of_pos (inv_pos.2 ν0), inv_mul_le_iff₀ ν0]
    calc _ ≤ e1 * (‖p - q‖ + |d|) := g2
      _ ≤ e1 * (‖p - q‖ + C * ‖p - q‖) := mul_le_mul_of_nonneg_left (by linarith) e10.le
      _ = e1 * (1 + C) * ‖p - q‖ := by ring
      _ ≤ e * ν * ‖p - q‖ := mul_le_mul_of_nonneg_right e1b (norm_nonneg _)
      _ = _ := by ring
  have : d - (-(ν⁻¹ • m)) (p - q) = d + ν⁻¹ * m (p - q) := by simp
  show ‖d - (-(ν⁻¹ • m)) (p - q)‖ ≤ _
  rw [this, Real.norm_eq_abs]
  exact fin

/-! ### The best division -/

theorem wn_cd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℝ} {a : E} {n : ℕ∞} (hg : ContDiffAt ℝ n g a) (h : 0 < g a) :
    ContDiffAt ℝ n (fun p => wn γ (g p)) a := by
  have p := hg.rpow_const_of_ne (p := γ) h.ne'
  exact p.div (contDiffAt_const.add p) (one_add_pow_pos h).ne'

theorem S_cd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℝ} {a : E} {n : ℕ∞} (hg : ContDiffAt ℝ n g a) (h : 0 < g a) :
    ContDiffAt ℝ n (fun p => S γ (g p)) a := by
  have p := hg.rpow_const_of_ne (p := γ) h.ne'
  exact (contDiffAt_const.add hg).div (contDiffAt_const.add p) (one_add_pow_pos h).ne'

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ} {a : E} {n : ℕ∞}

theorem pd_cd (hf : ContDiffAt ℝ n f a) (hg : ContDiffAt ℝ n g a) (h0 : 0 < f a) (h1 : f a < g a) (h2 : g a < 1) :
    ContDiffAt ℝ n (fun p => pd γ (f p) (g p)) a := by
  have a1 : 0 < g a - f a := by linarith
  have a2 : 0 < 1 - g a := by linarith
  have a3 : 0 < g a := by linarith
  exact (wn_cd (hf.div (hg.sub hf) a1.ne') (div_pos h0 a1)).mul (wn_cd (hg.div (contDiffAt_const.sub hg) a2.ne') (div_pos a3 a2))

theorem pd1_cd (hf : ContDiffAt ℝ n f a) (hg : ContDiffAt ℝ n g a) (h0 : 0 < f a) (h1 : f a < g a) (h2 : g a < 1) :
    ContDiffAt ℝ n (fun p => pd1 γ (f p) (g p)) a := by
  have a1 : 0 < g a - f a := by linarith
  have a2 : 0 < 1 - g a := by linarith
  have a3 : 0 < g a := by linarith
  exact (contDiffAt_const.mul (pd_cd hf hg h0 h1 h2)).mul (((S_cd (hg.div (contDiffAt_const.sub hg) a2.ne') (div_pos a3 a2)).sub
    (S_cd (hf.div (hg.sub hf) a1.ne') (div_pos h0 a1))).div hg a3.ne')

end

/-- The share that the attacked outer ruler `b` controls after his defence, with the best division. -/
noncomputable def xs (γ b c : ℝ) : ℝ := by
  classical
  exact b + if h : ∃ s, Bst (tullock γ) (1 - b - c) b c s then h.choose else 0

theorem tullock_cont (h0 : 0 < γ) : Continuous (tullock γ) := continuous_id.rpow_const fun _ => Or.inr h0.le

theorem xs_spec (h0 : 0 < γ) (hb : 0 < b) (hc : 0 < c) (h : b + c < 1) : Bst (tullock γ) (1 - b - c) b c (xs γ b c - b) := by
  classical
  have ex := best_exists (f := tullock γ) (fun x hx => rpow_pos_of_pos hx γ) (tz h0) (tullock_cont h0).continuousOn
    (X := 1 - b - c) (Y := b) (Z := c) (by linarith) hb hc
  have : xs γ b c - b = ex.choose := by unfold xs; rw [dite_eq_left ex]; ring
  rw [this]; exact ex.choose_spec

theorem win_flip0 (h0 : 0 < γ) {s y : ℝ} (hs : 0 ≤ s) (hy : 0 < y) : 1 - win (tullock γ) s y = win (tullock γ) y s := by
  rcases hs.eq_or_lt with rfl | hs
  · have := rpow_pos_of_pos hy γ
    simp only [win, tz h0]; rw [tullock_app]; simp [this.ne']
  · rw [win_flip γ hy hs]

/-- The shares left to the outer rulers. -/
theorem GG_loss (h0 : 0 < γ) (hb : 0 < b) (hc : 0 < c) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1 - b - c) :
    GG (tullock γ) (1 - b - c) b c s = 1 - loss (tullock γ) (1 - b - c) b c s := by
  have e1 := win_flip0 h0 s0 hb
  have e2 := win_flip0 h0 (s := 1 - b - c - s) (by linarith) hc
  have e3 := win_flip (γ := γ) (x := b + s) (y := 1 - b - c + c - s) (by linarith) (by linarith)
  unfold GG loss VV
  rw [← e1, ← e2, show c + (1 - b - c - s) = 1 - b - c + c - s by ring, show s + b = b + s by ring, show 1 - b - c - s + c = 1 - b - c + c - s by ring, e3]
  ring

theorem Bst.iff_loss (h0 : 0 < γ) (hb : 0 < b) (hc : 0 < c) {s : ℝ} : Bst (tullock γ) (1 - b - c) b c s ↔
    s ∈ Icc 0 (1 - b - c) ∧ ∀ t ∈ Icc 0 (1 - b - c), loss (tullock γ) (1 - b - c) b c s ≤ loss (tullock γ) (1 - b - c) b c t := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, fun t ht => ?_⟩
    have := h3 t ht.1 ht.2
    rw [GG_loss h0 hb hc ht.1 ht.2, GG_loss h0 hb hc h1 h2] at this
    linarith
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, h2, fun t t0 t1 => ?_⟩
    rw [GG_loss h0 hb hc t0 t1, GG_loss h0 hb hc h1 h2]
    linarith [h3 t ⟨t0, t1⟩]

/-- What is needed of the shares `b`, `c`. -/
structure Dm (b c : ℝ) : Prop where
  b0 : 0 < b
  c0 : 0 < c
  s : b + c < 1
  big : 1 / 4 < b ∨ 1 / 4 < c

section
variable (h0 : 0 < γ) (h1 : γ < 1) (hd : Dm b c)
include h0 h1 hd

theorem xs_least : Least γ b c (xs γ b c) := by
  have hb := hd.b0; have hc := hd.c0; have hs := hd.s
  obtain ⟨i, m⟩ := (Bst.iff_loss h0 hb hc).1 (xs_spec h0 hb hc hs)
  have ha : 0 < 1 - b - c := by linarith
  obtain ⟨i1, i2⟩ := (tullock_tri h0 h1).inner _ _ _ ha hb hc _ i m
  refine ⟨⟨by linarith, by linarith⟩, fun y hy => ?_⟩
  have := m (y - b) ⟨by linarith [hy.1], by linarith [hy.2]⟩
  rw [loss_lf ha hb hc i1 i2, loss_lf ha hb hc (by linarith [hy.1]) (by linarith [hy.2])] at this
  simpa [show 1 - b - c + b + c = 1 by ring] using this

theorem xs_foc : pd1 γ b (xs γ b c) - pd1 γ c (1 - xs γ b c) = 0 := (xs_least h0 h1 hd).crit hd.b0 hd.c0

omit h0 h1 in
theorem foc_symm : pd1 γ c (1 - x) - pd1 γ b (1 - (1 - x)) = -(pd1 γ b x - pd1 γ c (1 - x)) := by rw [sub_sub_cancel]; ring

theorem crit_dm (h : b < x) (hx : x < 1 - c) (e : pd1 γ b x - pd1 γ c (1 - x) = 0) : 0 < pd2 γ b x + pd2 γ c (1 - x) := by
  rcases hd.big with g | g
  · exact crit_big h0 h1 g.le hd.c0 h hx e
  · have := crit_big (b := c) (c := b) (x := 1 - x) h0 h1 g.le hd.b0 (by linarith) (by linarith) (by rw [foc_symm hd, e, neg_zero])
    rw [sub_sub_cancel] at this; linarith

/-- The first-order condition has only one solution. -/
theorem foc_unique (h : b < x) (hx : x < 1 - c) (e : pd1 γ b x - pd1 γ c (1 - x) = 0) : x = xs γ b c :=
  zero_unique (p := b) (q := 1 - c) (fun _ hz => lf1_deriv hd.b0 hd.c0 hz.1 hz.2) (fun _ hz hz' => crit_dm h0 h1 hd hz.1 hz.2 hz') ⟨h, hx⟩ (xs_least h0 h1 hd).1 e
    (xs_foc h0 h1 hd)

theorem foc_cont : ContinuousOn (fun x => pd1 γ b x - pd1 γ c (1 - x)) (Ioo b (1 - c)) := fun _ hz =>
  (lf1_deriv hd.b0 hd.c0 hz.1 hz.2).continuousAt.continuousWithinAt

/-- A change of sign of the first-order condition encloses the best division. -/
theorem xs_between {u v : ℝ} (hu : b < u) (huv : u ≤ v) (hv : v < 1 - c) (su : pd1 γ b u - pd1 γ c (1 - u) < 0) (sv : 0 < pd1 γ b v - pd1 γ c (1 - v)) :
    u < xs γ b c ∧ xs γ b c < v := by
  have sub : Icc u v ⊆ Ioo b (1 - c) := fun x hx => ⟨hu.trans_le hx.1, hx.2.trans_lt hv⟩
  obtain ⟨x, hx, e⟩ := intermediate_value_Icc huv ((foc_cont h0 h1 hd).mono sub) ⟨su.le, sv.le⟩
  have := foc_unique h0 h1 hd (sub hx).1 (sub hx).2 e
  simp only at e
  rw [← this]
  refine ⟨lt_of_le_of_ne hx.1 fun h => ?_, lt_of_le_of_ne hx.2 fun h => ?_⟩
  · rw [← h] at e; linarith
  · rw [h] at e; linarith

theorem foc_strict : HasStrictFDerivAt (fun q : (ℝ × ℝ) × ℝ => pd1 γ q.1.1 q.2 - pd1 γ q.1.2 (1 - q.2))
    (fderiv ℝ (fun q : (ℝ × ℝ) × ℝ => pd1 γ q.1.1 q.2 - pd1 γ q.1.2 (1 - q.2)) ((b, c), xs γ b c)) ((b, c), xs γ b c) := by
  obtain ⟨⟨i1, i2⟩, -⟩ := xs_least h0 h1 hd
  have hb := hd.b0; have hc := hd.c0
  refine ContDiffAt.hasStrictFDerivAt_fderiv (n := ((1:ℕ∞) : WithTop ℕ∞)) ?_ one_ne_zero
  have f1 : ContDiffAt ℝ ((1:ℕ∞) : WithTop ℕ∞) (fun q : (ℝ × ℝ) × ℝ => q.1.1) ((b, c), xs γ b c) := (contDiff_fst.comp contDiff_fst).contDiffAt
  have f2 : ContDiffAt ℝ ((1:ℕ∞) : WithTop ℕ∞) (fun q : (ℝ × ℝ) × ℝ => q.1.2) ((b, c), xs γ b c) := (contDiff_snd.comp contDiff_fst).contDiffAt
  have f3 : ContDiffAt ℝ ((1:ℕ∞) : WithTop ℕ∞) (fun q : (ℝ × ℝ) × ℝ => q.2) ((b, c), xs γ b c) := contDiff_snd.contDiffAt
  exact (pd1_cd f1 f3 hb i1 (by show xs γ b c < 1; linarith)).sub
    (pd1_cd f2 (contDiffAt_const.sub f3) hc (by show c < 1 - xs γ b c; linarith) (by show 1 - xs γ b c < 1; linarith))

end

end SR04
