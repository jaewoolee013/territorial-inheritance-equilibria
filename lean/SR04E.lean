/- SR04E: three neighbouring rulers, the best division of the army is unique (all cases). -/
import SR04D

open Real Set

namespace SR04

variable {γ b c x y : ℝ}

/-- A defender with less than a quarter: beyond one half his share rises with his territory. -/
theorem small_up (h0 : 0 < γ) (h1 : γ < 1) (hb : 0 < b) (hb4 : b < 1 / 4) (h : 1 / 2 ≤ x) (hx : x < 1) : 0 < pd1 γ b x := by
  refine (pd1_sign h0 hb (by linarith) hx).1.2 ?_
  have u1 : S γ (b / (x - b)) < 1 := S_lt_one h1 (div_pos hb (by linarith)) ((div_lt_one (by linarith)).2 (by linarith))
  have v1 : 1 ≤ x / (1 - x) := (one_le_div (by linarith)).2 (by linarith)
  rcases v1.eq_or_lt with e | e
  · rw [← e, S_one]; exact u1
  · exact u1.trans (one_lt_S h1 e)

/-- Reflection of the territory in the symmetric point. -/
theorem pd_refl (hb : 0 < b) (h : b < x) (h1 : x < 1) : pd γ b (b / x) = pd γ b x := by
  have hx : 0 < x := by linarith
  have a1 : 0 < x - b := by linarith
  have a2 : 0 < 1 - x := by linarith
  have e1 : b / (b / x - b) = x / (1 - x) := by field_simp
  have e2 : b / x / (1 - b / x) = b / (x - b) := by field_simp
  rw [pd, pd, e1, e2, mul_comm]

theorem pd_strict (h0 : 0 < γ) (h1 : γ < 1) (hb : 0 < b) (hb4 : b < 1 / 4) (h : 1 / 2 ≤ x) (hxy : x < y) (hy : y < 1) :
    pd γ b x < pd γ b y := by
  have : StrictMonoOn (pd γ b) (Icc x y) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc x y)
      (fun z hz => (pd_deriv hb (by linarith [hz.1]) (by linarith [hz.2])).continuousAt.continuousWithinAt) fun z hz => ?_
    rw [interior_Icc] at hz
    rw [(pd_deriv hb (by linarith [hz.1]) (by linarith [hz.2])).deriv]
    exact small_up h0 h1 hb hb4 (by linarith [hz.1]) (by linarith [hz.2])
  exact this ⟨le_rfl, hxy.le⟩ ⟨hxy.le, le_rfl⟩ hxy

/-- `x` leaves the least to the two defenders. -/
def Least (γ b c x : ℝ) : Prop := x ∈ Ioo b (1 - c) ∧ ∀ y ∈ Ioo b (1 - c), lf γ b c x ≤ lf γ b c y

theorem Least.crit (hb : 0 < b) (hc : 0 < c) (h : Least γ b c x) : pd1 γ b x - pd1 γ c (1 - x) = 0 :=
  IsLocalMin.hasDerivAt_eq_zero (Filter.mem_of_superset (Ioo_mem_nhds h.1.1 h.1.2) fun y hy => h.2 y hy)
    (lf_deriv hb hc h.1.1 h.1.2)

theorem lf_symm : lf γ b c x = lf γ c b (1 - x) := by unfold lf; rw [sub_sub_cancel, add_comm]

theorem Least.symm (h : Least γ b c x) : Least γ c b (1 - x) := by
  refine ⟨⟨by linarith [h.1.2], by linarith [h.1.1]⟩, fun y hy => ?_⟩
  rw [← lf_symm]
  have := h.2 (1 - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
  rwa [lf_symm (x := 1 - y), sub_sub_cancel] at this

theorem least_big (h0 : 0 < γ) (h1 : γ < 1) (hb : 1 / 4 ≤ b) (hc : 0 < c) (hx : Least γ b c x) (hy : Least γ b c y) : x = y := by
  have b0 : 0 < b := by linarith
  exact zero_unique (p := b) (q := 1 - c) (fun z hz => lf1_deriv b0 hc hz.1 hz.2)
    (fun z hz e => crit_big h0 h1 hb hc hz.1 hz.2 e) hx.1 hy.1 (hx.crit b0 hc) (hy.crit b0 hc)

/-- With both defenders below a quarter, a best division leaves each of them beyond his symmetric point. -/
theorem Least.beyond (h0 : 0 < γ) (h1 : γ < 1) (hb : 0 < b) (hc : 0 < c) (hb4 : b < 1 / 4) (hc4 : c < 1 / 4) (h : Least γ b c x) :
    b < x ^ 2 := by
  by_contra hcon
  have hx2 : x < 1 / 2 := by nlinarith [not_lt.1 hcon, h.1.1]
  obtain ⟨⟨i1, i2⟩, i3⟩ := h
  have x0 : 0 < x := by linarith
  have e := Least.crit hb hc ⟨⟨i1, i2⟩, i3⟩
  have pc := small_up h0 h1 hc hc4 (x := 1 - x) (by linarith) (by linarith)
  have pb : 0 < pd1 γ b x := by linarith
  have hS := (pd1_sign h0 hb i1 (by linarith)).1.1 pb
  have v1 : x / (1 - x) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have sv := S_lt_one h1 (div_pos x0 (by linarith)) v1
  have u1 : b / (x - b) < 1 := by
    by_contra hu
    rcases (not_lt.1 hu).eq_or_lt with e1 | e1
    · rw [← e1, S_one] at hS; linarith
    · linarith [one_lt_S h1 e1]
  have x2 : 2 * b < x := by rw [div_lt_one (by linarith)] at u1; linarith
  rcases (not_lt.1 hcon).eq_or_lt with e1 | e1
  · have : b / (x - b) = x / (1 - x) := by rw [div_eq_div_iff (by linarith) (by linarith), ← e1]; ring
    rw [this] at hS; exact lt_irrefl _ hS
  · -- the reflected point is better
    have q1 : x < b / x := by rw [lt_div_iff₀ x0]; nlinarith
    have q2 : b / x < 1 / 2 := by rw [div_lt_iff₀ x0]; linarith
    have := i3 (b / x) ⟨by linarith, by linarith⟩
    unfold lf at this
    rw [pd_refl hb i1 (by linarith)] at this
    have := pd_strict h0 h1 hc hc4 (x := 1 - b / x) (y := 1 - x) (by linarith) (by linarith) (by linarith)
    linarith

theorem least_small (h0 : 0 < γ) (h1 : γ < 1) (hb : 0 < b) (hc : 0 < c) (hb4 : b < 1 / 4) (hc4 : c < 1 / 4)
    (hx : Least γ b c x) (hy : Least γ b c y) : x = y := by
  have sb : √b ^ 2 = b := sq_sqrt hb.le
  have sc : √c ^ 2 = c := sq_sqrt hc.le
  have sb0 := sqrt_pos.2 hb
  have sc0 := sqrt_pos.2 hc
  have sb2 : √b < 1 / 2 := by nlinarith
  have sc2 : √c < 1 / 2 := by nlinarith
  have mem : ∀ z, Least γ b c z → z ∈ Ioo (√b) (1 - √c) := by
    intro z hz
    have a := hz.beyond h0 h1 hb hc hb4 hc4
    have b' := hz.symm.beyond h0 h1 hc hb hc4 hb4
    have z0 : 0 < z := hb.trans hz.1.1
    have z1 : 0 < 1 - z := by linarith [hz.1.2]
    exact ⟨(sqrt_lt' z0).2 a, by linarith [(sqrt_lt' z1).2 b']⟩
  have inb : ∀ z ∈ Ioo (√b) (1 - √c), b < z ∧ z < 1 - c := fun z hz =>
    ⟨by nlinarith [hz.1], by nlinarith [hz.2]⟩
  refine zero_unique (p := √b) (q := 1 - √c) (f' := fun z => pd2 γ b z + pd2 γ c (1 - z)) (fun z hz => lf1_deriv hb hc (inb z hz).1 (inb z hz).2) (fun z hz e => ?_)
    (mem x hx) (mem y hy) (hx.crit hb hc) (hy.crit hb hc)
  obtain ⟨i1, i2⟩ := inb z hz
  have hz2 : b < z ^ 2 := by nlinarith [hz.1]
  have hz3 : c < (1 - z) ^ 2 := by nlinarith [hz.2]
  -- both sides rise
  have both : 0 ≤ pd1 γ b z ∧ 0 ≤ pd1 γ c (1 - z) := by
    rcases le_total (1 / 2) z with h | h
    · have := small_up h0 h1 hb hb4 h (by linarith); constructor <;> linarith
    · have := small_up h0 h1 hc hc4 (x := 1 - z) (by linarith) (by linarith); constructor <;> linarith
  have go : ∀ {b x : ℝ}, 0 < b → b < x → x < 1 → b < x ^ 2 → 0 ≤ pd1 γ b x → 0 < pd2 γ b x := by
    intro b x hb h hx hs hp
    refine pd2_pos h0 hb h hx (FF_pos h0 h1 (div_pos hb (by linarith)) ((ratio_lt hb h hx).2 hs) ?_)
    by_contra hS
    linarith [(pd1_sign (γ := γ) h0 hb h hx).2.2 (not_le.1 hS)]
  exact add_pos (go hb i1 (by linarith) hz2 both.1) (go hc (by linarith) (by linarith) hz3 both.2)

/-- **The best division is unique**: all resources one, both defenders attacked. -/
theorem least_unique (h0 : 0 < γ) (h1 : γ < 1) (hb : 0 < b) (hc : 0 < c) (hx : Least γ b c x) (hy : Least γ b c y) : x = y := by
  rcases le_or_gt (1 / 4) b with h | h
  · exact least_big h0 h1 h hc hx hy
  rcases le_or_gt (1 / 4) c with h' | h'
  · have := least_big h0 h1 h' hb hx.symm hy.symm; linarith
  · exact least_small h0 h1 hb hc h h' hx hy

end SR04
