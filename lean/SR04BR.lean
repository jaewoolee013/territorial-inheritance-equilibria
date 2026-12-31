/- SR04BR: shares after every attack in a row of three as smooth functions of the shares of the outer rulers. -/
import SR04BQ

open Real Set Filter Topology

namespace SR04

open SR01 SR03

variable {γ b c x : ℝ}

theorem Dm.near (hd : Dm b c) : ∀ᶠ p : ℝ × ℝ in 𝓝 (b, c), Dm p.1 p.2 := by
  have c1 : ContinuousAt (fun p : ℝ × ℝ => p.1) (b, c) := continuousAt_fst
  have c2 : ContinuousAt (fun p : ℝ × ℝ => p.2) (b, c) := continuousAt_snd
  have a1 := c1.eventually_const_lt (u := 0) hd.b0
  have a2 := c2.eventually_const_lt (u := 0) hd.c0
  have a3 := (c1.add c2).eventually_lt_const (u := 1) hd.s
  have a4 : ∀ᶠ p : ℝ × ℝ in 𝓝 (b, c), 1 / 4 < p.1 ∨ 1 / 4 < p.2 := by
    rcases hd.big with g | g
    · exact (c1.eventually_const_lt (u := 1 / 4) g).mono fun _ h => Or.inl h
    · exact (c2.eventually_const_lt (u := 1 / 4) g).mono fun _ h => Or.inr h
  filter_upwards [a1, a2, a3, a4] with p h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

section
variable (h0 : 0 < γ) (h1 : γ < 1) (hd : Dm b c)
include h0 h1 hd

theorem xs_mem : b < xs γ b c ∧ xs γ b c < 1 - c := (xs_least h0 h1 hd).1

theorem xs_cont : ContinuousAt (fun p : ℝ × ℝ => xs γ p.1 p.2) (b, c) := by
  obtain ⟨i1, i2⟩ := xs_mem h0 h1 hd
  have hb := hd.b0; have hc := hd.c0
  set x0 := xs γ b c with hx0
  rw [Metric.continuousAt_iff]
  intro e he
  have foc := xs_foc h0 h1 hd
  have ν := crit_dm h0 h1 hd i1 i2 foc
  have dr := lf1_deriv (γ := γ) hb hc i1 i2
  -- the sign of the first-order condition on both sides
  have sg : ∀ᶠ t in 𝓝[>] (0:ℝ), t < e ∧ b < x0 - t ∧ x0 + t < 1 - c ∧ pd1 γ b (x0 - t) - pd1 γ c (1 - (x0 - t)) < 0 ∧ 0 < pd1 γ b (x0 + t) - pd1 γ c (1 - (x0 + t)) := by
    have t1 := (hasDerivAt_iff_tendsto_slope_zero.1 dr)
    have t2 := t1.eventually_const_lt (u := 0) ν
    have t3 : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t⁻¹ • ((pd1 γ b (x0 + t) - pd1 γ c (1 - (x0 + t))) - (pd1 γ b x0 - pd1 γ c (1 - x0))) :=
      t2.filter_mono (nhdsWithin_mono _ fun t ht => ne_of_gt ht)
    have neg : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 (-0)) := tendsto_id.neg
        rw [neg_zero] at this; exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have : (0:ℝ) < t := ht
        exact neg_ne_zero.2 this.ne'
    have t4 := neg.eventually t2
    have a : ∀ v : ℝ, 0 < v → ∀ᶠ t in 𝓝[>] (0:ℝ), t < v := fun v hv => (eventually_lt_nhds hv).filter_mono nhdsWithin_le_nhds
    filter_upwards [t3, t4, a e he, a _ (sub_pos.2 i1), a _ (sub_pos.2 i2), self_mem_nhdsWithin] with t h3 h4 h5 h6 h7 h8
    have t0 : (0:ℝ) < t := h8
    rw [foc, sub_zero, smul_eq_mul] at h3 h4
    refine ⟨h5, by linarith, by linarith, ?_, ?_⟩
    · have : (-t)⁻¹ < 0 := inv_neg_iff.2 (by linarith)
      have := neg_of_mul_pos_right h4 this.le
      rwa [← sub_eq_add_neg] at this
    · exact pos_of_mul_pos_right h3 (inv_pos.2 t0).le
  obtain ⟨t, ⟨h5, h6, h7, h8, h9⟩, h10⟩ := (sg.and self_mem_nhdsWithin).exists
  have t0 : (0:ℝ) < t := h10
  have co : ∀ y, b < y → y < 1 - c → ContinuousAt (fun p : ℝ × ℝ => pd1 γ p.1 y - pd1 γ p.2 (1 - y)) (b, c) := fun y y1 y2 => by
    have f1 : ContDiffAt ℝ ((1:ℕ∞) : WithTop ℕ∞) (fun q : ℝ × ℝ => q.1) (b, c) := contDiff_fst.contDiffAt
    have f2 : ContDiffAt ℝ ((1:ℕ∞) : WithTop ℕ∞) (fun q : ℝ × ℝ => q.2) (b, c) := contDiff_snd.contDiffAt
    exact ((pd1_cd f1 (contDiffAt_const (c := y)) hb y1 (by linarith)).sub
      (pd1_cd f2 (contDiffAt_const (c := 1 - y)) hc (by show c < 1 - y; linarith) (by linarith))).continuousAt
  have e1 := (co _ h6 (by linarith)).eventually_lt_const (u := 0) h8
  have e2 := (co _ (by linarith) h7).eventually_const_lt (u := 0) h9
  have c1 : ContinuousAt (fun p : ℝ × ℝ => p.1) (b, c) := continuousAt_fst
  have c2 : ContinuousAt (fun p : ℝ × ℝ => p.2) (b, c) := continuousAt_snd
  have e3 := c1.eventually_lt_const (u := x0 - t) h6
  have e4 := c2.eventually_lt_const (u := 1 - (x0 + t)) (by show c < _; linarith)
  have ev := hd.near.and (e1.and (e2.and (e3.and e4)))
  obtain ⟨r, r0, H⟩ := Metric.eventually_nhds_iff.1 ev
  refine ⟨r, r0, fun {p} hp => ?_⟩
  obtain ⟨g1, g2, g3, g4, g5⟩ := H hp
  obtain ⟨k1, k2⟩ := xs_between h0 h1 g1 g4 (by linarith) (by linarith) g2 g3
  show dist (xs γ p.1 p.2) x0 < e
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end

/-! ### The shares -/

/-- `W` is smooth at `(b, c)`. -/
def Sm (W : ℝ → ℝ → ℝ) (b c : ℝ) : Prop := ∃ m : ℝ × ℝ →L[ℝ] ℝ, HasStrictFDerivAt (fun p : ℝ × ℝ => W p.1 p.2) m (b, c)

/-! ### Compositions, for functions that are not unfolded -/

theorem part_x {G : (ℝ × ℝ) × ℝ → ℝ} {G' : (ℝ × ℝ) × ℝ →L[ℝ] ℝ} {d : ℝ} (h : HasStrictFDerivAt G G' ((b, c), x)) (g : HasDerivAt (fun x => G ((b, c), x)) d x) :
    G' (0, 1) = d := by
  have k : HasDerivAt (fun x : ℝ => (((b, c), x) : (ℝ × ℝ) × ℝ)) (0, 1) x := (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  exact (h.hasFDerivAt.comp_hasDerivAt x k).unique g

theorem xs_sm (h0 : 0 < γ) (h1 : γ < 1) (hd : Dm b c) : Sm (xs γ) b c := by
  obtain ⟨i1, i2⟩ := xs_mem h0 h1 hd
  have st := foc_strict h0 h1 hd
  have hz : ∀ᶠ p : ℝ × ℝ in 𝓝 (b, c), pd1 γ p.1 (xs γ p.1 p.2) - pd1 γ p.2 (1 - xs γ p.1 p.2) = 0 := hd.near.mono fun p hp => xs_foc h0 h1 hp
  exact ⟨_, root_strict (σ := fun p : ℝ × ℝ => xs γ p.1 p.2) st (part_x (G := fun q : (ℝ × ℝ) × ℝ => pd1 γ q.1.1 q.2 - pd1 γ q.1.2 (1 - q.2)) st
    (lf1_deriv hd.b0 hd.c0 i1 i2)) (crit_dm h0 h1 hd i1 i2 (xs_foc h0 h1 hd)) (xs_cont h0 h1 hd) hz⟩

section
variable (h0 : 0 < γ) (h1 : γ < 1) (hd : Dm b c)
include h0 h1 hd

end

end SR04
