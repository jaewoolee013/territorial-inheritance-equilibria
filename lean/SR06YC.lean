/- SR06YC: **the switch.** One small attack is added to a plan when a gap `d` becomes positive. The size `t` of the attack starts at zero, and what the attacked ruler gets rises at most linearly. -/
import SR05W
import SR05Y

open Filter Topology

set_option linter.unusedSectionVars false

namespace SR06

open Real SR03 SR04 SR05
open SR01 hiding stk
open Set (Icc)

variable {γ : ℝ}

/-- The loss of the attacker: he sends `t` against a ruler with `J`; `A` is the loss when this attack fails and `B` when it succeeds. -/
noncomputable def Fl (γ : ℝ) (A B : ℝ → ℝ → ℝ) (J t y : ℝ) : ℝ := (1 - win (tullock γ) t J) * A (J + t) y + win (tullock γ) t J * B (J + t) y

/-- `y` is a best division for `C`. -/
def Mn (A : ℝ → ℝ → ℝ) (r C y : ℝ) : Prop := |y| ≤ r ∧ ∀ s, |s| ≤ r → A C y ≤ A C s

structure Loc (γ : ℝ) (A B G : ℝ → ℝ → ℝ) (J1 J2 r c ω Λ g0 : ℝ) : Prop where
  j1 : 0 < J1
  j2 : J1 ≤ J2
  r0 : 0 < r
  c0 : 0 < c
  ω0 : 0 < ω
  Λ0 : 0 < Λ
  gp : 0 < g0
  mono : ∀ C C' y, J1 ≤ C → C ≤ C' → C' ≤ J2 → |y| ≤ r → 7 / 32 * (C' ^ γ - C ^ γ) ≤ A C' y - A C y ∧ A C' y - A C y ≤ 6 * (C' ^ γ - C ^ γ) ∧ |B C' y - B C y| ≤ 5 / 32 * (C' ^ γ - C ^ γ)
  gap : ∀ C C', J1 ≤ C → C ≤ C' → C' ≤ J2 → C' - C ≤ C' ^ γ - C ^ γ
  flat : ∀ C y y', J1 ≤ C → C ≤ J2 → |y| ≤ r → |y'| ≤ r → |B C y - B C y'| ≤ ω * |y - y'|
  conv : ∀ C y y', J1 ≤ C → C ≤ J2 → |y| ≤ r → |y'| ≤ r → c * (y - y') ^ 2 ≤ A C y + A C y' - 2 * A C ((y + y') / 2)
  mins : ∀ C C' y y', J1 ≤ C → C ≤ C' → C' ≤ J2 → Mn A r C y → Mn A r C' y' → |y - y'| ≤ Λ * (C' ^ γ - C ^ γ)
  cont : ∀ C, J1 ≤ C → C ≤ J2 → ContinuousOn (A C) (Icc (-r) r)
  third : ∀ C C' y y', J1 ≤ C → C ≤ C' → C' ≤ J2 → |y| ≤ r → |y'| ≤ r → |G C y - G C' y'| ≤ Λ * ((C' ^ γ - C ^ γ) + |y - y'|)
  size : ∀ C y, J1 ≤ C → C ≤ J2 → |y| ≤ r → g0 ≤ G C y ∧ G C y ≤ 1
  small : ∀ t J, 0 ≤ t → J1 ≤ J → J + t ≤ J2 → win (tullock γ) t J ≤ 1 / 256
  ω1 : ω * Λ ≤ 1 / 64
  ω2 : 2 * Λ * ω ≤ c * g0
  sq : (1 / 2 ≤ γ ∧ ω ^ 2 ≤ c * J1 / 16) ∨ ∀ C y s, J1 ≤ C → C ≤ J2 → Mn A r C y → |s| ≤ r → B C y ≤ B C s

section
variable (h0 : 0 < γ) (h1 : γ < 1)
include h0 h1

theorem Loc.ex {A B G : ℝ → ℝ → ℝ} {J1 J2 r c ω Λ g0 : ℝ} (h : Loc γ A B G J1 J2 r c ω Λ g0) {C : ℝ} (a : J1 ≤ C) (b : C ≤ J2) : ∃ y, Mn A r C y := by
  obtain ⟨y, hy, H⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 (by linarith [h.r0] : -r ≤ r)) (h.cont C a b)
  exact ⟨y, abs_le.2 hy, fun s hs => H (abs_le.1 hs)⟩

theorem Loc.grow {A B G : ℝ → ℝ → ℝ} {J1 J2 r c ω Λ g0 : ℝ} (h : Loc γ A B G J1 J2 r c ω Λ g0) {C y s : ℝ} (a : J1 ≤ C) (b : C ≤ J2) (hy : Mn A r C y) (hs : |s| ≤ r) :
    c * (s - y) ^ 2 ≤ A C s - A C y := by
  have := h.conv C s y a b hs hy.1
  have m : |(s + y) / 2| ≤ r := by
    obtain ⟨a1, a2⟩ := abs_le.1 hs; obtain ⟨a3, a4⟩ := abs_le.1 hy.1
    rw [abs_le]; constructor <;> linarith
  have := hy.2 _ m
  linarith

/-- The gap moves with `C`. -/
theorem Loc.gapd {A B G : ℝ → ℝ → ℝ} {J1 J2 r c ω Λ g0 : ℝ} (h : Loc γ A B G J1 J2 r c ω Λ g0) {C C' y y' : ℝ} (a : J1 ≤ C) (e : C ≤ C') (b : C' ≤ J2) (hy : Mn A r C y) (hy' : Mn A r C' y') :
    7 / 32 * (C' ^ γ - C ^ γ) ≤ A C' y' - A C y ∧ A C' y' - A C y ≤ 6 * (C' ^ γ - C ^ γ) ∧
    3 / 64 * (C' ^ γ - C ^ γ) ≤ (A C' y' - B C' y') - (A C y - B C y) ∧ (A C' y' - B C' y') - (A C y - B C y) ≤ 7 * (C' ^ γ - C ^ γ) := by
  have g : 0 ≤ C' ^ γ - C ^ γ := by have := h.gap C C' a e b; linarith
  obtain ⟨m1, m2, m3⟩ := h.mono C C' y' a e b hy'.1
  obtain ⟨n1, n2, n3⟩ := h.mono C C' y a e b hy.1
  have k1 := hy.2 _ hy'.1
  have k2 := hy'.2 _ hy.1
  have f := h.flat C y' y a (e.trans b) hy'.1 hy.1
  have mn := h.mins C C' y y' a e b hy hy'
  rw [abs_sub_comm] at mn
  have f2 : ω * |y' - y| ≤ 1 / 64 * (C' ^ γ - C ^ γ) := by
    have a1 := mul_le_mul_of_nonneg_left mn h.ω0.le
    have a2 := mul_le_mul_of_nonneg_right h.ω1 g
    linarith
  obtain ⟨p1, p2⟩ := abs_le.1 m3; obtain ⟨p3, p4⟩ := abs_le.1 f
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **The loss of any plan**, against the best loss without an attack. -/
theorem Loc.low {A B G : ℝ → ℝ → ℝ} {J1 J2 r c ω Λ g0 : ℝ} (h : Loc γ A B G J1 J2 r c ω Λ g0) {J t y y0 : ℝ} (a : J1 ≤ J) (t0 : 0 ≤ t) (b : J + t ≤ J2) (hy : |y| ≤ r) (h0' : Mn A r J y0) :
    A J y0 + 5 / 32 * ((J + t) ^ γ - J ^ γ) - win (tullock γ) t J * (A J y0 - B J y0) ≤ Fl γ A B J t y := by
  obtain ⟨yC, hC⟩ := h.ex h0 h1 (by linarith : J1 ≤ J + t) b
  have Jp : 0 < J := by linarith [h.j1]
  have T0 : 0 ≤ win (tullock γ) t J := win_nonneg t0 Jp.le
  have T1 := h.small t J t0 a b
  obtain ⟨g1, -, g3, g4⟩ := h.gapd h0 h1 a (by linarith : J ≤ J + t) b h0' hC
  have g := h.gap J (J + t) a (by linarith) b
  have gr := h.grow h0 h1 (by linarith : J1 ≤ J + t) b hC hy
  have fl := (abs_le.1 (h.flat (J + t) yC y (by linarith) b hC.1 hy)).2
  have rest : -(1 / 32 * ((J + t) ^ γ - J ^ γ)) ≤ (1 - win (tullock γ) t J) * (A (J + t) y - A (J + t) yC) + win (tullock γ) t J * (B (J + t) y - B (J + t) yC) := by
    have s0 : c * (y - yC) ^ 2 / 2 ≤ (1 - win (tullock γ) t J) * (A (J + t) y - A (J + t) yC) := by
      have := mul_nonneg h.c0.le (sq_nonneg (y - yC))
      have := mul_le_mul_of_nonneg_left gr (by linarith : 0 ≤ 1 - win (tullock γ) t J)
      have : (1 / 2 : ℝ) * (c * (y - yC) ^ 2) ≤ (1 - win (tullock γ) t J) * (c * (y - yC) ^ 2) := mul_le_mul_of_nonneg_right (by linarith) (by assumption)
      linarith
    rcases h.sq with ⟨hγ, hω⟩ | hs
    · set T := win (tullock γ) t J with hT
      set z := |yC - y| with hz
      have z2 : (y - yC) ^ 2 = z ^ 2 := by rw [hz, sq_abs]; ring
      have s1 : -(T * (ω * z)) ≤ T * (B (J + t) y - B (J + t) yC) := by
        have := mul_le_mul_of_nonneg_left (by linarith : -(ω * z) ≤ B (J + t) y - B (J + t) yC) T0; linarith
      have tJ : t ≤ J := by
        by_contra hn; push Not at hn
        have : 1 / 2 ≤ T := by
          rw [hT, twin, le_div_iff₀ (by have := rpow_pos_of_pos Jp γ; have := rpow_nonneg t0 γ; linarith)]
          have := rpow_le_rpow Jp.le hn.le h0.le; linarith
        linarith
      have T2 : T ^ 2 ≤ t / J := by
        rcases t0.eq_or_lt with e | e
        · rw [hT, ← e, twin, zero_rpow h0.ne', zero_div]; norm_num
        · have u := win_up h0 h1 e Jp
          rw [← div_rpow e.le Jp.le] at u
          have q0 : 0 < t / J := by positivity
          have q1 : t / J ≤ 1 := (div_le_one Jp).2 tJ
          have u2 : T ^ 2 ≤ ((t / J) ^ γ) ^ 2 := pow_le_pow_left₀ T0 u 2
          refine u2.trans ?_
          rw [← rpow_natCast, ← rpow_mul q0.le]
          have := rpow_le_rpow_of_exponent_ge q0 q1 (by push_cast; linarith : (1:ℝ) ≤ γ * ((2:ℕ) : ℝ))
          rwa [rpow_one] at this
      have T3 : T ^ 2 * J1 ≤ (J + t) ^ γ - J ^ γ := by
        have : T ^ 2 * J ≤ t := (le_div_iff₀ Jp).1 T2
        have : T ^ 2 * J1 ≤ T ^ 2 * J := mul_le_mul_of_nonneg_left a (sq_nonneg _)
        linarith
      -- complete the square
      have k : 0 ≤ (c * z - T * ω) ^ 2 := sq_nonneg _
      have k2 : T ^ 2 * ω ^ 2 ≤ c / 16 * ((J + t) ^ γ - J ^ γ) := by
        have a1 := mul_le_mul_of_nonneg_left hω (sq_nonneg T)
        have a2 := mul_le_mul_of_nonneg_left T3 (by have := h.c0; positivity : 0 ≤ c / 16)
        linarith
      have k3 : 0 ≤ c * (c * z ^ 2 / 2 - T * (ω * z) + 1 / 32 * ((J + t) ^ γ - J ^ γ)) := by linarith
      have k4 := nonneg_of_mul_nonneg_right k3 h.c0
      rw [z2] at s0
      linarith
    · have := mul_le_mul_of_nonneg_left (sub_nonneg.2 (hs _ _ y (by linarith) b hC hy)) T0
      have := mul_nonneg h.c0.le (sq_nonneg (y - yC))
      linarith
  have m1 : win (tullock γ) t J * ((A (J + t) yC - B (J + t) yC) - (A J y0 - B J y0)) ≤ 1 / 256 * (7 * ((J + t) ^ γ - J ^ γ)) :=
    mul_le_mul T1 g4 (by linarith) (by norm_num)
  unfold Fl
  linarith

/-- A small attack pays as soon as the gap is positive. -/
theorem Loc.start {A B G : ℝ → ℝ → ℝ} {J1 J2 r c ω Λ g0 : ℝ} (h : Loc γ A B G J1 J2 r c ω Λ g0) {J y0 : ℝ} (a : J1 ≤ J) (b : J < J2) (h0' : Mn A r J y0) (g0' : B J y0 < A J y0) :
    ∃ t > 0, J + t ≤ J2 ∧ Fl γ A B J t y0 < A J y0 := by
  have hJ : 0 < J := by linarith [h.j1]
  set g := A J y0 - B J y0 with hg
  have g0 : 0 < g := by linarith
  have Jp := rpow_pos_of_pos hJ γ
  obtain ⟨s, hs, H6⟩ := dust_small h0 h1 (d := g * J / (24 * J ^ γ * J ^ γ)) (by positivity)
  have dJ : 0 < J2 - J := by linarith
  set t' := min (s / 2) (min (J / 2) (J2 - J)) with ht'
  have tp : 0 < t' := by positivity
  have c1 : t' < s := (min_le_left _ _).trans_lt (by linarith)
  have c2 : t' ≤ J / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have c3 : t' ≤ J2 - J := (min_le_right _ _).trans (min_le_right _ _)
  have sm := (H6 t' tp c1).2
  refine ⟨t', tp, by linarith, ?_⟩
  obtain ⟨-, u2, u3⟩ := h.mono J (J + t') y0 a (by linarith) (by linarith) h0'.1
  obtain ⟨u5, u6⟩ := abs_le.1 u3
  set Δ' := (J + t') ^ γ - J ^ γ with hΔ'
  have t'p := rpow_pos_of_pos tp γ
  have t'J : t' ^ γ ≤ J ^ γ := rpow_le_rpow tp.le (by linarith) h0.le
  have D1 : Δ' ≤ J ^ γ * (t' / J) := by
    have a := rpow_one_add_le_one_add_mul_self (s := t' / J) (p := γ) (by have := div_pos tp hJ; linarith) h0.le h1.le
    have e : (J + t') ^ γ = J ^ γ * (1 + t' / J) ^ γ := by rw [← mul_rpow hJ.le (by positivity)]; congr 1; field_simp
    have : γ * (t' / J) ≤ t' / J := mul_le_of_le_one_left (by positivity) h1.le
    have := mul_le_mul_of_nonneg_left (a.trans (by linarith : 1 + γ * (t' / J) ≤ 1 + t' / J)) Jp.le
    rw [hΔ', e]; linarith
  have D0 : 0 ≤ Δ' := by have := rpow_le_rpow hJ.le (by linarith : J ≤ J + t') h0.le; linarith
  have T1 : t' ^ γ / (2 * J ^ γ) ≤ win (tullock γ) t' J := by
    unfold win; simp only [tullock_app]
    exact div_le_div_of_nonneg_left t'p.le (by positivity) (by linarith)
  have T2 : win (tullock γ) t' J ≤ 1 := win_le_one tp.le hJ
  have T3 : 0 ≤ win (tullock γ) t' J := win_nonneg tp.le hJ.le
  unfold Fl
  set T' := win (tullock γ) t' J with hT'
  have D2 : Δ' ≤ T' * g / 12 := by
    have a1 : J ^ γ * (t' / J) ≤ J ^ γ * (g * J / (24 * J ^ γ * J ^ γ) * t' ^ γ / J) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right sm hJ.le) Jp.le
    have a2 : J ^ γ * (g * J / (24 * J ^ γ * J ^ γ) * t' ^ γ / J) = t' ^ γ / (2 * J ^ γ) * g / 12 := by field_simp; norm_num
    have a3 : t' ^ γ / (2 * J ^ γ) * g / 12 ≤ T' * g / 12 := by
      have := mul_le_mul_of_nonneg_right T1 g0.le; linarith
    linarith
  have a1 : (1 - T') * A (J + t') y0 ≤ (1 - T') * (A J y0 + 6 * Δ') := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have a2 : T' * B (J + t') y0 ≤ T' * (A J y0 - g + 6 * Δ') := mul_le_mul_of_nonneg_left (by linarith) T3
  have a3 : 0 < T' * g := mul_pos (lt_of_lt_of_le (by positivity) T1) g0
  linarith

set_option maxHeartbeats 1000000 in
/-- **The switch.** -/
theorem Loc.switch {A B G : ℝ → ℝ → ℝ} {J1 J2 r c ω Λ g0 : ℝ} (h : Loc γ A B G J1 J2 r c ω Λ g0) (d1 : ∀ y, Mn A r J1 y → A J1 y < B J1 y) (d2 : ∀ y, Mn A r J2 y → B J2 y < A J2 y) :
    ∃ Js ys, J1 < Js ∧ Js < J2 ∧ Mn A r Js ys ∧ (∀ C y, J1 ≤ C → C ≤ J2 → Mn A r C y → (A C y < B C y → C < Js) ∧ (B C y < A C y → Js < C)) ∧
      ∀ J t y, J1 ≤ J → J < J2 → 0 ≤ t → J + t ≤ J2 → |y| ≤ r → (∀ t' y', 0 ≤ t' → J + t' ≤ J2 → |y'| ≤ r → Fl γ A B J t y ≤ Fl γ A B J t' y') →
        |Fl γ A B J t y - A Js ys| ≤ 6 * |J ^ γ - Js ^ γ| ∧ (J ≤ Js → t = 0) ∧
        (Js < J → 0 < t ∧ (1 - win (tullock γ) t J) * G (J + t) y ≤ G Js ys + 2 * Λ * (1 + Λ) * (J ^ γ - Js ^ γ) ∧
          G Js ys - (2 * Λ * (1 + Λ) * (J ^ γ - Js ^ γ) + (1 + g0) * ((J ^ γ - Js ^ γ) / J1) ^ γ) ≤ (1 - win (tullock γ) t J) * G (J + t) y) := by
  have ex : ∀ C : ℝ, ∃ y, J1 ≤ C → C ≤ J2 → Mn A r C y := fun C => by
    by_cases hC : J1 ≤ C ∧ C ≤ J2
    · obtain ⟨y, hy⟩ := h.ex h0 h1 hC.1 hC.2; exact ⟨y, fun _ _ => hy⟩
    · exact ⟨0, fun a b => absurd ⟨a, b⟩ hC⟩
  choose Y hY using ex
  set D : ℝ → ℝ := fun C => A C (Y C) - B C (Y C) with hD
  have uni : ∀ C y, J1 ≤ C → C ≤ J2 → Mn A r C y → y = Y C := fun C y a b hy => by
    have := h.mins C C y (Y C) a le_rfl b hy (hY C a b)
    rw [sub_self, mul_zero] at this
    exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  have cont : ContinuousOn D (Icc J1 J2) := by
    intro C hC
    have cp : ContinuousAt (fun x : ℝ => 7 * |x ^ γ - C ^ γ|) C :=
      continuousAt_const.mul (((Real.continuousAt_rpow_const C γ (Or.inr h0.le)).sub continuousAt_const).abs)
    refine Metric.continuousWithinAt_iff.2 fun e he => ?_
    obtain ⟨δ, hδ, H⟩ := Metric.continuousAt_iff.1 cp e he
    refine ⟨δ, hδ, fun {x} hx hxd => ?_⟩
    have hb := H hxd
    rw [sub_self, abs_zero, mul_zero, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hb
    rw [Real.dist_eq]
    refine lt_of_le_of_lt ?_ hb
    rcases le_total C x with e1 | e1
    · obtain ⟨-, -, k1, k2⟩ := h.gapd h0 h1 hC.1 e1 hx.2 (hY C hC.1 hC.2) (hY x hx.1 hx.2)
      have g := h.gap C x hC.1 e1 hx.2
      rw [abs_of_nonneg (by linarith : 0 ≤ x ^ γ - C ^ γ), abs_of_nonneg (by simp only [hD]; linarith)]; exact k2
    · obtain ⟨-, -, k1, k2⟩ := h.gapd h0 h1 hx.1 e1 hC.2 (hY x hx.1 hx.2) (hY C hC.1 hC.2)
      have g := h.gap x C hx.1 e1 hC.2
      rw [abs_sub_comm, abs_sub_comm (x ^ γ), abs_of_nonneg (by linarith : 0 ≤ C ^ γ - x ^ γ), abs_of_nonneg (by simp only [hD]; linarith)]; exact k2
  have D1 : D J1 < 0 := by have := d1 _ (hY J1 le_rfl h.j2); simp only [hD]; linarith
  have D2 : 0 < D J2 := by have := d2 _ (hY J2 h.j2 le_rfl); simp only [hD]; linarith
  obtain ⟨Js, ⟨j1, j2⟩, hJs⟩ := intermediate_value_Icc h.j2 cont ⟨D1.le, D2.le⟩
  have hJs : D Js = 0 := hJs
  have k1 : J1 < Js := lt_of_le_of_ne j1 fun e => by rw [e] at D1; linarith
  have k2 : Js < J2 := lt_of_le_of_ne j2 fun e => by rw [← e] at D2; linarith
  have hs := hY Js j1 j2
  have hz : A Js (Y Js) - B Js (Y Js) = 0 := hJs
  refine ⟨Js, Y Js, k1, k2, hs, fun C y a b hy => ⟨fun e => ?_, fun e => ?_⟩, fun J t y a b t0 b' hy opt => ?_⟩
  · by_contra hn; push Not at hn
    obtain ⟨-, -, k3, -⟩ := h.gapd h0 h1 j1 hn b hs hy
    have := h.gap Js C j1 hn b; linarith
  · by_contra hn; push Not at hn
    obtain ⟨-, -, k3, -⟩ := h.gapd h0 h1 a hn j2 hy hs
    have := h.gap C Js a hn j2; linarith
  have Jp : 0 < J := by linarith [h.j1]
  have hJ := hY J a b.le
  have T0 : 0 ≤ win (tullock γ) t J := win_nonneg t0 Jp.le
  have T1 := h.small t J t0 a b'
  have w0 : win (tullock γ) 0 J = 0 := by rw [twin, zero_rpow h0.ne', zero_div]
  have F0 : ∀ y, Fl γ A B J 0 y = A J y := fun y => by unfold Fl; rw [w0, add_zero]; ring
  have up : Fl γ A B J t y ≤ A J (Y J) := by have := opt 0 (Y J) le_rfl (by linarith) hJ.1; rwa [F0] at this
  have lo := h.low h0 h1 a t0 b' hy hJ
  have g := h.gap J (J + t) a (by linarith) b'
  set T := win (tullock γ) t J with hT
  set Δ := (J + t) ^ γ - J ^ γ with hΔ
  have Δ0 : 0 ≤ Δ := by linarith
  rcases le_or_gt J Js with hc | hc
  · obtain ⟨m1, m2, k3, k4⟩ := h.gapd h0 h1 a hc j2 hJ hs
    have gs := h.gap J Js a hc j2
    have dn : T * (A J (Y J) - B J (Y J)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos T0 (by linarith)
    refine ⟨?_, fun _ => by linarith, fun hn => absurd hn (not_lt.2 hc)⟩
    rw [abs_sub_comm (J ^ γ), abs_of_nonneg (by linarith : 0 ≤ Js ^ γ - J ^ γ), abs_le]; constructor <;> linarith
  · obtain ⟨m1, m2, k3, k4⟩ := h.gapd h0 h1 j1 hc.le b.le hs hJ
    have gs := h.gap Js J j1 hc.le b.le
    set Δs := J ^ γ - Js ^ γ with hΔs
    have Δs0 : 0 < Δs := by linarith
    have dp : 0 < A J (Y J) - B J (Y J) := by linarith
    have dT : T * (A J (Y J) - B J (Y J)) ≤ 1 / 256 * (7 * Δs) := mul_le_mul T1 (by linarith) dp.le (by norm_num)
    have ΔΔ : Δ ≤ Δs := by linarith
    refine ⟨?_, fun hn => absurd hc (not_lt.2 hn), fun _ => ?_⟩
    · rw [abs_of_pos Δs0, abs_le]; constructor <;> linarith
    have tp : 0 < t := by
      refine lt_of_le_of_ne t0 fun e => ?_
      obtain ⟨t', p1, p2, p3⟩ := h.start h0 h1 a b hJ (by linarith)
      have q1 := opt t' (Y J) p1.le p2 hJ.1
      have q2 : Fl γ A B J t y = A J y := by rw [← e]; exact F0 y
      have := hJ.2 y hy
      linarith
    -- the division is close to the best one for `J + t`
    have hC := hY (J + t) (by linarith) b'
    set yC := Y (J + t) with hyC
    have opt2 := opt t yC t0 b' hC.1
    have gr := h.grow h0 h1 (by linarith : J1 ≤ J + t) b' hC hy
    have fl := (abs_le.1 (h.flat (J + t) yC y (by linarith) b' hC.1 hy)).2
    unfold Fl at opt2
    rw [← hT] at opt2
    set z := |yC - y| with hz'
    have z0 : 0 ≤ z := abs_nonneg _
    have z2 : (y - yC) ^ 2 = z ^ 2 := by rw [hz', sq_abs]; ring
    rw [z2] at gr
    have cz : c * z ≤ 2 * (T * ω) := by
      have s0 : c * z ^ 2 / 2 ≤ (1 - T) * (A (J + t) y - A (J + t) yC) := by
        have p := mul_nonneg h.c0.le (sq_nonneg z)
        have := mul_le_mul_of_nonneg_left gr (by linarith : 0 ≤ 1 - T)
        have : (1 / 2 : ℝ) * (c * z ^ 2) ≤ (1 - T) * (c * z ^ 2) := mul_le_mul_of_nonneg_right (by linarith) p
        linarith
      have s1 := mul_le_mul_of_nonneg_left fl T0
      by_contra hn; push Not at hn
      have zp : 0 < z := by
        rcases z0.eq_or_lt with e | e
        · exfalso; rw [← e, mul_zero] at hn; have := mul_nonneg T0 h.ω0.le; linarith
        · exact e
      have := mul_lt_mul_of_pos_right hn zp
      have e : c * z * z = c * z ^ 2 := by ring
      linarith
    have mv := h.mins Js (J + t) (Y Js) yC j1 (by linarith) b' hs hC
    have th := h.third Js (J + t) (Y Js) y j1 (by linarith) b' hs.1 hy
    have ΔC : (J + t) ^ γ - Js ^ γ = Δ + Δs := by rw [hΔ, hΔs]; ring
    rw [ΔC] at mv th
    have tri : |Y Js - y| ≤ Λ * (Δ + Δs) + z := by
      have := abs_sub_le (Y Js) yC y; linarith
    have Λ0 := h.Λ0
    have b1 : |G Js (Y Js) - G (J + t) y| ≤ Λ * (1 + Λ) * (2 * Δs) + Λ * z := by
      refine th.trans ?_
      have a1 := mul_le_mul_of_nonneg_left tri Λ0.le
      have a2 : Λ * (1 + Λ) * (Δ + Δs) ≤ Λ * (1 + Λ) * (2 * Δs) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have b2 : Λ * z ≤ T * g0 := by
      have a1 := mul_le_mul_of_nonneg_left cz Λ0.le
      have a2 := mul_le_mul_of_nonneg_left h.ω2 T0
      have : c * (Λ * z) ≤ c * (T * g0) := by linarith
      exact le_of_mul_le_mul_left this h.c0
    obtain ⟨b3, b4⟩ := abs_le.1 b1
    obtain ⟨s1, s2⟩ := h.size (J + t) y (by linarith) b' hy
    have s3 := h.gp
    have T3 : T * g0 ≤ T * G (J + t) y := mul_le_mul_of_nonneg_left s1 T0
    have T4 : T * G (J + t) y ≤ T := mul_le_of_le_one_right T0 s2
    have T5 : T ≤ (Δs / J1) ^ γ := by
      refine (win_up h0 h1 tp Jp).trans ?_
      rw [← div_rpow tp.le Jp.le]
      refine rpow_le_rpow (by positivity) ?_ h0.le
      exact div_le_div₀ Δs0.le (by linarith) h.j1 a
    have T6 := mul_le_mul_of_nonneg_left T5 (by linarith : 0 ≤ 1 + g0)
    refine ⟨tp, by linarith, by linarith⟩

end

end SR06
