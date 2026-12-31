/- SR05D: a stronger bound for `b0`, the inequality for two dust rulers, and a separation lemma for compact sets. -/
import SR05A

open Set Real

namespace SR05

variable {γ y z t : ℝ}

/-- The chance that the dust ruler's army is beaten. -/
noncomputable def ph (γ y : ℝ) : ℝ := y ^ γ * Ph γ y

section
variable (h0 : 0 < γ) (h1 : γ < 1)

include h0 h1 in
/-- As `b0_big`, with `√½` instead of `2/3`. -/
theorem b0_big' : cc * kk γ * (1 - kk γ) < b0 γ := by
  set q := Real.sqrt 2 with hq
  have q2 : q ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have q0 : 0 < q := Real.sqrt_pos.2 (by norm_num)
  have q1 : 1.41421 < q := by nlinarith
  have q3 : q < 1.41422 := by nlinarith
  set s := q - 1 with hs
  have s0 : 0 < s := by linarith
  have ce : cc = q / 2 := by
    have : cc ^ 2 = (q / 2) ^ 2 := by rw [cc_sq, div_pow, q2]; norm_num
    exact (pow_left_inj₀ cc_pos.le (by positivity) (by norm_num)).1 this
  have ce' : 1 - cc = cc * s := by rw [ce, hs]; nlinarith
  have k0 := kk_pos (γ := γ)
  have G : gg γ cc ^ 2 = (1 + s ^ γ) ^ 2 / (2 * kk γ) := by
    rw [gg, ce', mul_rpow cc_pos.le s0.le]
    have : (cc ^ γ) ^ 2 = 1 / (2 * kk γ) := by
      rw [← half_pow, ← rpow_natCast (cc ^ γ) 2, ← rpow_mul cc_pos.le, mul_comm, rpow_mul cc_pos.le, rpow_natCast, cc_sq]
    calc (cc ^ γ + cc ^ γ * s ^ γ) ^ 2 = (cc ^ γ) ^ 2 * (1 + s ^ γ) ^ 2 := by ring
      _ = _ := by rw [this]; ring
  have tang : ∀ x : ℝ, 0 < x → x * (1 + (γ - 1) * Real.log x) ≤ x ^ γ := fun x hx => by
    have : x ^ γ = x * Real.exp ((γ - 1) * Real.log x) := by
      rw [show γ = 1 + (γ - 1) by ring, rpow_add hx, rpow_one, rpow_def_of_pos hx, show 1 + (γ - 1) - 1 = γ - 1 by ring, mul_comm (Real.log x)]
    rw [this]; exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ((γ - 1) * Real.log x)]) hx.le
  have two : (2:ℝ) ^ γ = 2 * kk γ := kk_eq
  have ss : s ^ 2 = 1 - 2 * s := by rw [hs]; nlinarith
  have F : (1 + s ^ γ) ^ 2 * (2 * (2 - q) + q * (2 * kk γ)) = 2 * (2 - q) * (1 + 2 * s ^ γ + (s ^ 2) ^ γ) + q * (2 ^ γ + 2 * (2 * s) ^ γ + (2 * s ^ 2) ^ γ) := by
    rw [mul_rpow (by norm_num) s0.le, mul_rpow (by norm_num) (sq_nonneg s), ← two, ← rpow_natCast s 2, ← rpow_mul s0.le, mul_comm ((2:ℕ):ℝ) γ, rpow_mul s0.le, rpow_natCast]
    ring
  have t1 := tang 2 (by norm_num); have t2 := tang s s0; have t3 := tang (2 * s) (by positivity); have t4 := tang (s ^ 2) (by positivity)
  have t5 := tang (2 * s ^ 2) (by positivity)
  rw [Real.log_mul (by norm_num) s0.ne'] at t3
  rw [Real.log_pow] at t4
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at t5
  push_cast at t4 t5
  have L2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have Ls : 4 * Real.log s < -(5 * Real.log 2) := by
    have a1 : s ^ 4 * 2 ^ 5 < 1 := by
      have : s ^ 4 = (1 - 2 * s) ^ 2 := by rw [← ss]; ring
      rw [this]; nlinarith
    have := Real.log_lt_log (by positivity) a1
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow, Real.log_pow, Real.log_one] at this
    push_cast at this; linarith
  have big : 8 < (1 + s ^ γ) ^ 2 * (2 * (2 - q) + q * (2 * kk γ)) := by
    rw [F]
    have sum : 2 * (2 - q) * (1 + 2 * (s * (1 + (γ - 1) * Real.log s)) + s ^ 2 * (1 + (γ - 1) * (2 * Real.log s))) +
        q * (2 * (1 + (γ - 1) * Real.log 2) + 2 * (2 * s * (1 + (γ - 1) * (Real.log 2 + Real.log s))) + 2 * s ^ 2 * (1 + (γ - 1) * (Real.log 2 + 2 * Real.log s))) =
        8 + (γ - 1) * (4 * q * Real.log 2 + 8 * q * s * Real.log s) := by
      have e : q = 1 + s := by rw [hs]; ring
      rw [e]
      have e3 : s ^ 3 = 5 * s - 2 := by linear_combination (s - 2) * ss
      ring_nf
      rw [e3, ss]; ring
    have n : 4 * q * Real.log 2 + 8 * q * s * Real.log s < 0 := by
      have a1 : 8 * q * s * Real.log s ≤ 8 * q * s * (-(5 / 4 * Real.log 2)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have a2 : 4 * q * Real.log 2 + 8 * q * s * (-(5 / 4 * Real.log 2)) = q * Real.log 2 * (4 - 10 * s) := by ring
      have a3 : q * Real.log 2 * (4 - 10 * s) < 0 := mul_neg_of_pos_of_neg (by positivity) (by linarith)
      linarith
    have := mul_pos_of_neg_of_neg (by linarith : γ - 1 < 0) n
    have b1 : 2 * (2 - q) * (1 + 2 * (s * (1 + (γ - 1) * Real.log s)) + s ^ 2 * (1 + (γ - 1) * (2 * Real.log s))) ≤ 2 * (2 - q) * (1 + 2 * s ^ γ + (s ^ 2) ^ γ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have b2 : q * (2 * (1 + (γ - 1) * Real.log 2) + 2 * (2 * s * (1 + (γ - 1) * (Real.log 2 + Real.log s))) + 2 * s ^ 2 * (1 + (γ - 1) * (Real.log 2 + 2 * Real.log s))) ≤
        q * (2 ^ γ + 2 * (2 * s) ^ γ + (2 * s ^ 2) ^ γ) := mul_le_mul_of_nonneg_left (by linarith) q0.le
    linarith
  have gp := gg_pos h0 h1 cc_mem
  have : Ph γ cc ^ 2 = 2 * kk γ / (1 + s ^ γ) ^ 2 := by
    rw [Ph, div_pow, G, one_pow, one_div_div]
  have sp : 0 < (1 + s ^ γ) ^ 2 := by have := rpow_pos_of_pos s0 γ; positivity
  unfold b0
  rw [this, ce]
  have : 2 * kk γ / (1 + s ^ γ) ^ 2 < kk γ * (2 * (2 - q) + q * (2 * kk γ)) / 4 := by
    rw [div_lt_div_iff₀ sp (by norm_num)]; nlinarith
  linarith

include h0 h1 in
theorem ph_mem (hy : y ∈ Icc (0:ℝ) 1) : 0 ≤ ph γ y ∧ ph γ y ≤ 1 ∧ ph γ y ≤ Ph γ y := by
  have a := rpow_nonneg hy.1 γ; have b := Ph_pos h0 h1 hy
  have c : y ^ γ ≤ 1 := rpow_le_one hy.1 hy.2 h0.le
  have d : ph γ y ≤ Ph γ y := mul_le_of_le_one_left b.le c
  exact ⟨mul_nonneg a b.le, d.trans (Ph_le h0 h1 hy), d⟩

include h0 h1 in
theorem ph_mono (hy : y ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1) (h : y ≤ z) : ph γ y ≤ ph γ z := by
  have a := rpow_le_rpow hy.1 h h0.le; have b := rpow_le_rpow (by linarith [hz.2] : 0 ≤ 1 - z) (by linarith : 1 - z ≤ 1 - y) h0.le
  have c := gg_pos h0 h1 hy; have d := gg_pos h0 h1 hz
  have e := rpow_nonneg hy.1 γ; have f := rpow_nonneg (by linarith [hz.2] : 0 ≤ 1 - z) γ
  unfold ph Ph
  rw [mul_one_div, mul_one_div, div_le_div_iff₀ c d]
  unfold gg
  nlinarith [mul_le_mul a b f (e.trans a)]

include h0 h1 in
theorem ph_cc : ph γ cc ≤ cc := by
  have g := gg_pos h0 h1 cc_mem
  have h := cc_half; have h2 := cc_lt
  unfold ph Ph
  rw [mul_one_div, div_le_iff₀ g]
  unfold gg
  have p := rpow_pos_of_pos cc_pos γ
  have q := rpow_pos_of_pos (by linarith : (0:ℝ) < 1 - cc) γ
  have r : (cc / (1 - cc)) ^ γ ≤ cc / (1 - cc) := by
    have : 1 ≤ cc / (1 - cc) := by rw [le_div_iff₀ (by linarith)]; linarith
    calc _ ≤ (cc / (1 - cc)) ^ (1:ℝ) := rpow_le_rpow_of_exponent_le this h1.le
      _ = _ := rpow_one _
  rw [div_rpow cc_pos.le (by linarith), div_le_div_iff₀ q (by linarith)] at r
  linarith

include h0 h1 in
/-- **Two dust rulers.** -/
theorem two_dust (hy : y ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1) :
    2 * kk γ < Ph γ y * (1 - (1 - kk γ) / 2 * ph γ z) + Ph γ z * (1 - (1 - kk γ) / 2 * ph γ y) + b0 γ := by
  set κ := kk γ with hκ
  set x := Ph γ cc with hx
  set t := 1 - κ with ht
  have k0 : 0 < κ := kk_pos
  have k1 : κ < 1 := kk_lt h1
  have k2 : 1 / 2 < κ := kk_half h0
  have B := b0_big' h0 h1
  have B' : b0 γ = κ - x ^ 2 := rfl
  have xg : κ < x := Phc_gt h0 h1
  have x1 : x < 1 := by have := Phc_lt h0 h1; nlinarith
  have c2 := cc_sq; have c0 := cc_half; have c3 := cc_lt
  have big : ∀ {y}, y ∈ Icc (0:ℝ) 1 → cc ≤ y → x ≤ Ph γ y := fun {y} hy h => by
    refine le_trans ?_ (Ph_tan h0 h1 hy)
    have : 0 ≤ tt γ * (y ^ 2 - 1 / 2) := mul_nonneg (tt_pos h0 h1).le (by rw [← c2]; nlinarith)
    exact le_mul_of_one_le_right (by linarith) (by linarith [Real.add_one_le_exp (tt γ * (y ^ 2 - 1 / 2))])
  have sm : ∀ {y}, y ∈ Icc (0:ℝ) 1 → y ≤ cc → ph γ y ≤ cc := fun {y} hy h => (ph_mono h0 h1 hy cc_mem h).trans (ph_cc h0 h1)
  have pr : ∀ {A a p P : ℝ}, 0 ≤ a → a ≤ A → 0 ≤ p → p ≤ P → P ≤ 1 → a * (1 - t / 2 * P) ≤ A * (1 - t / 2 * p) := fun {A a p P} ha h1 h2 h3 h4 => by
    have : t / 2 * P ≤ 1 := by nlinarith
    exact mul_le_mul h1 (by nlinarith) (by linarith) (ha.trans h1)
  have mixed : 0 < x * (1 - t / 2 * cc) + κ * (1 - t / 2) + b0 γ - 2 * κ := by
    set r := Real.sqrt (κ * (1 - cc * t)) with hr
    have r0 : 0 ≤ κ * (1 - cc * t) := mul_nonneg k0.le (by nlinarith)
    have r2 : r ^ 2 = κ * (1 - cc * t) := Real.sq_sqrt r0
    have rp : 0 ≤ r := Real.sqrt_nonneg _
    have xr : x < r := by
      have : x ^ 2 < r ^ 2 := by rw [r2]; nlinarith
      exact lt_of_pow_lt_pow_left₀ 2 rp this
    have hr2 : κ * (1 - (cc - 1 / 2) * t) ≤ r * (1 - t / 2 * cc) := by
      have a1 : 0 ≤ 1 - t / 2 * cc := by nlinarith
      refine le_of_sq_le_sq ?_ (mul_nonneg rp a1)
      rw [mul_pow r, r2]
      have t0 : 0 < t := by linarith
      have e : κ * (1 - cc * t) * (1 - t / 2 * cc) ^ 2 - (κ * (1 - (cc - 1 / 2) * t)) ^ 2 =
          κ * (t ^ 2 * ((7 / 8 - cc) + (3 / 4 - cc - cc / 8) * t)) := by
        have k : κ = 1 - t := by rw [ht]; ring
        have c3' : cc ^ 3 = cc / 2 := by rw [pow_succ, c2]; ring
        rw [k]; ring_nf; rw [c3', c2]; ring
      have : 0 ≤ (7 / 8 - cc) + (3 / 4 - cc - cc / 8) * t := by nlinarith
      have := mul_nonneg k0.le (mul_nonneg (sq_nonneg t) this)
      linarith
    have L1 : 0 < κ * (1 - t / 2 * cc) - κ ^ 2 - κ * t / 2 := by
      have : κ * (1 - t / 2 * cc) - κ ^ 2 - κ * t / 2 = κ * t * (1 - cc) / 2 := by rw [ht]; ring
      rw [this]; have : 0 < t := by linarith
      have : 0 < 1 - cc := by linarith
      positivity
    have L2 : 0 ≤ r * (1 - t / 2 * cc) - r ^ 2 - κ * t / 2 := by rw [r2]; linarith
    have key : (r - κ) * (x * (1 - t / 2 * cc) - x ^ 2 - κ * t / 2) = (r - x) * (κ * (1 - t / 2 * cc) - κ ^ 2 - κ * t / 2) + (x - κ) * (r * (1 - t / 2 * cc) - r ^ 2 - κ * t / 2) +
        (r - κ) * ((x - κ) * (r - x)) := by ring
    have p1 := mul_pos (sub_pos.2 xr) L1
    have p2 := mul_nonneg (sub_pos.2 xg).le L2
    have p3 := mul_pos (sub_pos.2 (xg.trans xr)) (mul_pos (sub_pos.2 xg) (sub_pos.2 xr))
    have : 0 < (r - κ) * (x * (1 - t / 2 * cc) - x ^ 2 - κ * t / 2) := by rw [key]; linarith
    have := pos_of_mul_pos_right this (sub_pos.2 (xg.trans xr)).le
    rw [B']; linarith
  have my := ph_mem h0 h1 hy; have mz := ph_mem h0 h1 hz
  have gy := Ph_ge h0 h1 hy; have gz := Ph_ge h0 h1 hz
  rcases le_total y cc with cy | cy <;> rcases le_total z cc with cz | cz
  · have a := pr k0.le gy mz.1 (sm hz cz) (by linarith); have b := pr k0.le gz my.1 (sm hy cy) (by linarith)
    nlinarith
  · have a := pr k0.le gy mz.1 mz.2.1 le_rfl; have b := pr (by linarith) (big hz cz) my.1 (sm hy cy) (by linarith)
    linarith
  · have a := pr (by linarith) (big hy cy) mz.1 (sm hz cz) (by linarith); have b := pr k0.le gz my.1 my.2.1 le_rfl
    linarith
  · have a := pr (by linarith) (big hy cy) mz.1 mz.2.1 le_rfl; have b := pr (by linarith) (big hz cz) my.1 my.2.1 le_rfl
    have : 0 < (1 - x) * (x - κ) := mul_pos (by linarith) (by linarith)
    rw [B']; nlinarith

end

/-- On a compact set, a condition that holds where `g` vanishes holds nearly where `g` is small. -/
theorem compact_sep {X : Type*} [TopologicalSpace X] {S U : Set X} {f g : X → ℝ} (hS : IsCompact S) (hU : IsOpen U) (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (g0 : ∀ x ∈ S, 0 ≤ g x) (h : ∀ x ∈ S, g x = 0 → f x ≤ 0 → x ∈ U) : ∃ η > 0, ∀ x ∈ S, g x < η → f x < η → x ∈ U := by
  have hC : IsCompact (S \ U) := hS.diff hU
  rcases (S \ U).eq_empty_or_nonempty with e | ne
  · exact ⟨1, one_pos, fun x hx _ _ => by_contra fun hn => by have : x ∈ S \ U := ⟨hx, hn⟩; rw [e] at this; exact this⟩
  obtain ⟨x0, hx0, hm⟩ := hC.exists_isMinOn ne ((hf.sup hg).mono sdiff_subset)
  have pos : 0 < max (f x0) (g x0) := by
    by_contra hn
    push Not at hn
    have a := (le_max_left _ _).trans hn; have b := (le_max_right _ _).trans hn
    exact hx0.2 (h x0 hx0.1 (le_antisymm b (g0 x0 hx0.1)) a)
  refine ⟨_, pos, fun x hx a b => by_contra fun hn => ?_⟩
  have := hm (⟨hx, hn⟩ : x ∈ S \ U)
  exact absurd (max_lt b a) (not_lt.2 this)

end SR05
