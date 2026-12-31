/- SR04F: three neighbouring rulers, the losses of an attacker as a function of the stake sent to the first defender. -/
import SR04E

open Real Set

namespace SR04

open SR01 SR03

/-- Share of all resources that the two defenders `b`, `c` expect to keep when the attacker `a` sends `s` against `b` and
`a - s` against `c`. -/
noncomputable def loss (f : ℝ → ℝ) (a b c s : ℝ) : ℝ :=
  win f b s * win f (b + s) (a + c - s) + win f c (a - s) * win f (c + (a - s)) (b + s)

/-- What is needed of a contest function for the analysis of three neighbouring rulers: the best division is unique, uses both
fronts, and is worth at least the fight against the union of the two others. -/
structure TriOK (f : ℝ → ℝ) : Prop where
  uniq : ∀ a b c, 0 < a → 0 < b → 0 < c → ∀ s ∈ Icc 0 a, ∀ s' ∈ Icc 0 a, (∀ t ∈ Icc 0 a, loss f a b c s ≤ loss f a b c t) →
    (∀ t ∈ Icc 0 a, loss f a b c s' ≤ loss f a b c t) → s = s'
  inner : ∀ a b c, 0 < a → 0 < b → 0 < c → ∀ s ∈ Icc 0 a, (∀ t ∈ Icc 0 a, loss f a b c s ≤ loss f a b c t) → 0 < s ∧ s < a
  low : ∀ a b c, 0 < a → 0 < b → 0 < c → ∃ t ∈ Icc 0 a, loss f a b c t ≤ win f (b + c) a
  step : ∀ a b c, 0 < a → 0 < b → 0 < c → win f a c * win f (a + c) b < win f a (b + c)

theorem loss_symm (f : ℝ → ℝ) (a b c s : ℝ) : loss f a b c s = loss f a c b (a - s) := by
  unfold loss
  rw [add_comm, show a - (a - s) = s by ring, show a + b - (a - s) = b + s by ring, show c + (a - s) = a + c - s by ring]

variable {γ a b c s : ℝ}

theorem win_wn (hb : 0 < b) (hs : 0 < s) : win (tullock γ) b s = wn γ (b / s) := by
  have := rpow_pos_of_pos hs γ
  have := rpow_pos_of_pos hb γ
  rw [wn, div_rpow hb.le hs.le]
  show b ^ γ / (b ^ γ + s ^ γ) = _
  field_simp
  ring

theorem loss_lf (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h0 : 0 < s) (h1 : s < a) :
    loss (tullock γ) a b c s = lf γ (b / (a + b + c)) (c / (a + b + c)) ((b + s) / (a + b + c)) := by
  have T : 0 < a + b + c := by linarith
  have e1 : b / (a + b + c) / ((b + s) / (a + b + c) - b / (a + b + c)) = b / s := by
    have : (b + s) / (a + b + c) - b / (a + b + c) = s / (a + b + c) := by rw [← sub_div]; ring_nf
    rw [this]; field_simp
  have e2 : (b + s) / (a + b + c) / (1 - (b + s) / (a + b + c)) = (b + s) / (a + c - s) := by
    have : a + c - s ≠ 0 := by linarith
    have : 1 - (b + s) / (a + b + c) = (a + c - s) / (a + b + c) := by field_simp; ring
    rw [this]; field_simp
  have e0 : 1 - (b + s) / (a + b + c) = (a + c - s) / (a + b + c) := by field_simp; ring
  have e3 : c / (a + b + c) / ((a + c - s) / (a + b + c) - c / (a + b + c)) = c / (a - s) := by
    have : (a + c - s) / (a + b + c) - c / (a + b + c) = (a - s) / (a + b + c) := by field_simp; ring
    rw [this]; field_simp
  have e4 : (a + c - s) / (a + b + c) / (1 - (a + c - s) / (a + b + c)) = (c + (a - s)) / (b + s) := by
    have : 1 - (a + c - s) / (a + b + c) = (b + s) / (a + b + c) := by field_simp; ring
    rw [this]; field_simp; ring
  rw [lf, pd, pd, e1, e2, e0, e3, e4, loss, win_wn hb h0, win_wn (by linarith) (by linarith), win_wn hc (by linarith),
    win_wn (by linarith) (by linarith)]

theorem rpow_add_lt (h1 : γ < 1) (ha : 0 < a) (hb : 0 < b) : (a + b) ^ γ < a ^ γ + b ^ γ := by
  have T : 0 < a + b := by linarith
  have p := rpow_pos_of_pos T γ
  have k1 := self_lt_pow h1 (div_pos ha T) ((div_lt_one T).2 (by linarith))
  have k2 := self_lt_pow h1 (div_pos hb T) ((div_lt_one T).2 (by linarith))
  rw [div_rpow ha.le T.le] at k1
  rw [div_rpow hb.le T.le] at k2
  have : 1 < (a ^ γ + b ^ γ) / (a + b) ^ γ := by
    have e : a / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_self T.ne']
    rw [add_div]; linarith
  rwa [one_lt_div p] at this

/-- Splitting an exponent below one: conquering one by one is worse than a fight against the union. -/
theorem one_by_one (h1 : γ < 1) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    win (tullock γ) a c * win (tullock γ) (a + c) b < win (tullock γ) a (b + c) := by
  show a ^ γ / (a ^ γ + c ^ γ) * ((a + c) ^ γ / ((a + c) ^ γ + b ^ γ)) < a ^ γ / (a ^ γ + (b + c) ^ γ)
  have pa := rpow_pos_of_pos ha γ
  have pb := rpow_pos_of_pos hb γ
  have pc := rpow_pos_of_pos hc γ
  have hac : 0 < a + c := by linarith
  have pac := rpow_pos_of_pos hac γ
  have pbc := rpow_pos_of_pos (by linarith : 0 < b + c) γ
  have k1 : (b + c) ^ γ < b ^ γ + c ^ γ := rpow_add_lt h1 hb hc
  have k2 : (a + c) ^ γ < a ^ γ + c ^ γ := rpow_add_lt h1 ha hc
  rw [div_mul_div_comm, div_lt_div_iff₀ (by positivity) (by positivity)]
  have : (a + c) ^ γ * (b + c) ^ γ < (a + c) ^ γ * c ^ γ + b ^ γ * (a ^ γ + c ^ γ) := by
    have q1 := mul_lt_mul_of_pos_left k1 pac
    have q2 := mul_lt_mul_of_pos_left k2 pb
    nlinarith
  nlinarith [mul_lt_mul_of_pos_left this pa]

theorem win_flip (γ : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : win (tullock γ) x y = 1 - win (tullock γ) y x := by
  have := win_add (f := tullock γ) (fun x h => rpow_pos_of_pos h _) hx hy; linarith

theorem tz (h0 : 0 < γ) : tullock γ 0 = 0 := zero_rpow h0.ne'

/-- All forces against `c`: the losses exceed those of the proportional division. -/
theorem loss_zero (h0 : 0 < γ) (h1 : γ < 1) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    win (tullock γ) (b + c) a < loss (tullock γ) a b c 0 := by
  have t := one_by_one h1 ha hb hc
  have tp : ∀ x : ℝ, 0 < x → 0 < tullock γ x := fun x h => rpow_pos_of_pos h _
  rw [win_flip γ (by linarith) ha]
  unfold loss
  rw [win_zero_right tp (tz h0) hb, add_zero, sub_zero, sub_zero, one_mul, win_flip γ hb (by linarith),
    win_flip γ hc ha, add_comm c a]
  nlinarith

theorem loss_prop (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    loss (tullock γ) a b c (a * b / (b + c)) = win (tullock γ) (b + c) a := by
  have hbc : 0 < b + c := by linarith
  have s0 : 0 < a * b / (b + c) := by positivity
  have s1 : a * b / (b + c) < a := by rw [div_lt_iff₀ hbc]; nlinarith
  have e1 : b / (a * b / (b + c)) = (b + c) / a := by field_simp
  have e2 : (b + a * b / (b + c)) / (a + c - a * b / (b + c)) = b / c := by
    have : a + c - a * b / (b + c) = c * (a + b + c) / (b + c) := by field_simp; ring
    rw [this]; field_simp; ring
  have e3 : c / (a - a * b / (b + c)) = (b + c) / a := by
    have : a - a * b / (b + c) = a * c / (b + c) := by field_simp; ring
    rw [this]; field_simp
  have e4 : (c + (a - a * b / (b + c))) / (b + a * b / (b + c)) = c / b := by
    have : c + (a - a * b / (b + c)) = c * (a + b + c) / (b + c) := by field_simp; ring
    rw [this]; field_simp; ring
  have x1 : 0 < a + c - a * b / (b + c) := by linarith
  have x2 : 0 < a - a * b / (b + c) := by linarith
  rw [loss, win_wn hb s0, win_wn (by linarith) x1, win_wn hc x2, win_wn (by linarith) (by linarith), e1, e2, e3, e4,
    win_wn hbc ha, ← mul_add, ← win_wn hb hc, ← win_wn hc hb,
    win_add (f := tullock γ) (fun x h => rpow_pos_of_pos h _) hb hc, mul_one]

/-- **Tullock contests with exponent below one satisfy the premise.** -/
theorem tullock_tri (h0 : 0 < γ) (h1 : γ < 1) : TriOK (tullock γ) := by
  have low : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → ∃ t ∈ Icc 0 a, loss (tullock γ) a b c t ≤ win (tullock γ) (b + c) a :=
    fun a b c ha hb hc => ⟨a * b / (b + c), ⟨by positivity, by
      rw [div_le_iff₀ (by linarith)]; nlinarith [mul_pos ha hc]⟩, (loss_prop ha hb hc).le⟩
  have inner : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → ∀ s ∈ Icc 0 a,
      (∀ t ∈ Icc 0 a, loss (tullock γ) a b c s ≤ loss (tullock γ) a b c t) → 0 < s ∧ s < a := by
    intro a b c ha hb hc s hs hm
    obtain ⟨t, ht, ht'⟩ := low a b c ha hb hc
    have hmt := (hm t ht).trans ht'
    constructor
    · rcases hs.1.eq_or_lt with e | e
      · rw [← e] at hmt; linarith [loss_zero h0 h1 ha hb hc]
      · exact e
    · rcases hs.2.eq_or_lt with e | e
      · rw [e, loss_symm, sub_self, add_comm b c] at hmt
        linarith [loss_zero h0 h1 ha hc hb]
      · exact e
  refine ⟨fun a b c ha hb hc s hs s' hs' hm hm' => ?_, inner, low, fun a b c ha hb hc => one_by_one h1 ha hb hc⟩
  obtain ⟨i1, i2⟩ := inner a b c ha hb hc s hs hm
  obtain ⟨j1, j2⟩ := inner a b c ha hb hc s' hs' hm'
  have T : 0 < a + b + c := by linarith
  have go : ∀ s, 0 < s → s < a → (∀ t ∈ Icc 0 a, loss (tullock γ) a b c s ≤ loss (tullock γ) a b c t) →
      Least γ (b / (a + b + c)) (c / (a + b + c)) ((b + s) / (a + b + c)) := by
    intro s i1 i2 hm
    refine ⟨⟨by gcongr; linarith, ?_⟩, fun y hy => ?_⟩
    · rw [div_lt_iff₀ T, sub_mul, div_mul_cancel₀ _ T.ne']; linarith
    · have y1 : 0 < y * (a + b + c) - b := by have := hy.1; rw [div_lt_iff₀ T] at this; linarith
      have y2 : y * (a + b + c) - b < a := by
        have := mul_lt_mul_of_pos_right hy.2 T
        rw [sub_mul, div_mul_cancel₀ _ T.ne'] at this; linarith
      have := hm _ ⟨y1.le, y2.le⟩
      rw [loss_lf ha hb hc i1 i2, loss_lf ha hb hc y1 y2] at this
      rwa [show (b + (y * (a + b + c) - b)) / (a + b + c) = y by field_simp; ring] at this
  have := least_unique h0 h1 (div_pos hb T) (div_pos hc T) (go s i1 i2 hm) (go s' j1 j2 hm')
  rw [div_left_inj₀ T.ne'] at this
  linarith

end SR04
