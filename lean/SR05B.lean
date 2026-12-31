/- SR05B: three rulers in a row with a Tullock contest.  What each outer ruler keeps, as an exact product of values of `Ph`; a lower bound for
the payoff of an outer ruler whatever the others do; the state in which all three attack. -/
import SR05A
import SR04BP

open Finset

namespace SR05

open SR01 SR03 SR04

/-! ### The product form -/

section
variable {γ B u s X Y Z z q : ℝ}

/-- What an outer ruler with `B` keeps when the middle ruler, sending `u - B`, separates the land at `u`. -/
noncomputable def lo (γ B u : ℝ) : ℝ := B ^ γ * (Ph γ (B / u) * Ph γ u)

theorem pr_front (h0 : 0 < γ) (hB : 0 < B) (hs : 0 ≤ s) : B ^ γ / (s ^ γ + B ^ γ) * (B + s) ^ γ = B ^ γ * Ph γ (B / (B + s)) := by
  have T : 0 < B + s := by linarith
  have e : 1 - B / (B + s) = s / (B + s) := by field_simp; ring
  have p := Real.rpow_pos_of_pos T γ
  have p' := Real.rpow_pos_of_pos hB γ
  have p'' := Real.rpow_nonneg hs γ
  rw [Ph, gg, e, Real.div_rpow hB.le T.le, Real.div_rpow hs T.le]
  field_simp; ring

theorem lose_eq (h0 : 0 < γ) (hB : 0 < B) (hs : 0 ≤ s) : 1 - win (tullock γ) s B = B ^ γ / (s ^ γ + B ^ γ) := by
  have p' := Real.rpow_pos_of_pos hB γ
  have p'' := Real.rpow_nonneg hs γ
  have : s ^ γ + B ^ γ ≠ 0 := by positivity
  show 1 - s ^ γ / (s ^ γ + B ^ γ) = _
  field_simp; ring

theorem win_ph (hu : 0 ≤ u) : win (tullock γ) u (1 - u) = u ^ γ * Ph γ u := by
  show u ^ γ / (u ^ γ + (1 - u) ^ γ) = _
  rw [Ph, gg]; ring

theorem EY_lo (h0 : 0 < γ) (hT : X + Y + Z = 1) (hY : 0 < Y) (hs : 0 ≤ s) : EY (tullock γ) X Y Z s = lo γ Y (Y + s) := by
  unfold EY VV
  rw [lose_eq h0 hY hs, show X - s + Z = 1 - (s + Y) by linarith, win_ph (by linarith), lo, add_comm s Y, ← mul_assoc, pr_front h0 hY hs]
  ring

theorem VV_flip (hY : 0 < Y) (hZ : 0 < Z) (hs : 0 ≤ s) (hs' : s ≤ X) : 1 - VV (tullock γ) X Y Z s = win (tullock γ) (X - s + Z) (s + Y) := by
  have := win_flip γ (by linarith : 0 < X - s + Z) (by linarith : 0 < s + Y)
  unfold VV; linarith

theorem EZ_lo (h0 : 0 < γ) (hT : X + Y + Z = 1) (hY : 0 < Y) (hZ : 0 < Z) (hs : 0 ≤ s) (hs' : s ≤ X) :
    EZ (tullock γ) X Y Z s = lo γ Z (1 - (Y + s)) := by
  unfold EZ
  rw [VV_flip hY hZ hs hs', lose_eq h0 hZ (by linarith), show s + Y = 1 - (X - s + Z) by linarith, win_ph (by linarith), lo, ← mul_assoc,
    show X - s + Z = Z + (X - s) by ring, pr_front h0 hZ (by linarith), show 1 - (Y + s) = Z + (X - s) by linarith]
  ring

theorem GG_lo (h0 : 0 < γ) (hT : X + Y + Z = 1) (hY : 0 < Y) (hZ : 0 < Z) (hs : 0 ≤ s) (hs' : s ≤ X) :
    SR04.GG (tullock γ) X Y Z s = 1 - lo γ Y (Y + s) - lo γ Z (1 - (Y + s)) := by
  rw [← EY_lo h0 hT hY hs, ← EZ_lo h0 hT hY hZ hs hs']; unfold SR04.GG EY EZ; ring

theorem lo_nonneg (h0 : 0 < γ) (h1 : γ < 1) (hB : 0 < B) (h : B ≤ u) (hu : u ≤ 1) : 0 ≤ lo γ B u := by
  have a : B / u ∈ Set.Icc (0:ℝ) 1 := ⟨div_nonneg hB.le (by linarith), by rw [div_le_one (by linarith)]; exact h⟩
  exact mul_nonneg (Real.rpow_nonneg hB.le γ) (mul_nonneg (Ph_pos h0 h1 a).le (Ph_pos h0 h1 ⟨by linarith, hu⟩).le)

theorem lo_one (h0 : 0 < γ) : lo γ B 1 = B ^ γ * Ph γ B := by unfold lo; rw [div_one, Ph_one h0, mul_one]

/-! ### Attacks of outer rulers -/

theorem win_le_one {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) : win (tullock γ) x y ≤ 1 := by
  have p := Real.rpow_nonneg hx γ; have q := Real.rpow_pos_of_pos hy γ
  show x ^ γ / (x ^ γ + y ^ γ) ≤ 1
  rw [div_le_one (by linarith)]; linarith

theorem win_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ win (tullock γ) x y := by
  have p := Real.rpow_nonneg hx γ; have q := Real.rpow_nonneg hy γ
  show 0 ≤ x ^ γ / (x ^ γ + y ^ γ); positivity

/-- The attack of the outer ruler `Y` on the middle ruler is not better for him than to be left alone with the union of the others. -/
theorem ae_le (h0 : 0 < γ) (h1 : γ < 1) (hT : X + Y + Z = 1) (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) : ae (tullock γ) X Y Z ≤ Y ^ γ * Ph γ Y := by
  have k := one_by_one (γ := γ) h1 hY hZ hX
  unfold ae
  rw [← win_ph hY.le, show 1 - Y = Z + X by linarith]; exact k.le

theorem ae_ge (h0 : 0 < γ) (h1 : γ < 1) (hT : X + Y + Z = 1) (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) :
    Y ^ γ * Ph γ Y * win (tullock γ) (1 - Z) Z ≤ ae (tullock γ) X Y Z := by
  unfold ae
  rw [← win_ph hY.le, show Y + X = 1 - Z by linarith]
  refine mul_le_mul_of_nonneg_right ?_ (win_nonneg (by linarith) hZ.le)
  have a := Real.rpow_pos_of_pos hY γ; have b := Real.rpow_pos_of_pos hX γ
  have c := Real.rpow_le_rpow hX.le (by linarith : X ≤ 1 - Y) h0.le
  show Y ^ γ / (Y ^ γ + (1 - Y) ^ γ) ≤ Y ^ γ / (Y ^ γ + X ^ γ)
  exact div_le_div_of_nonneg_left a.le (by linarith) (by linarith)

theorem ah_eq (hT : X + Y + Z = 1) (hZ : 0 < Z) : ah (tullock γ) X Y Z = Z ^ γ * Ph γ Z := by
  unfold ah; rw [show X + Y = 1 - Z by linarith, win_ph hZ.le]

end

/-! ### A lower bound for an outer ruler -/

variable {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c : Config V} {x y z : V} {a : Attack V} {P : Finset V}
  {l : List (Attack V)} {K : Config V → Finset V → Set (V → ℝ)} {v w A D : V → ℝ} {C : Set (V → ℝ)} {X Y Z Em Ep Eq b e γ : ℝ} {f : ℝ → ℝ}

/-- The two outer rulers are left. -/
theorem two_outer (H : Sys M K) (h : Row M c x y z X Y Z) (hw : w ∈ K c {x}) : ∃ D : V → V → ℝ, (∀ j, 2 * w j = D y j + D z j) ∧
    Ask M (fun c' => K c' ∅) (K c {x, y}) y c (D y) ∧ Ask M (fun c' => K c' ∅) (K c {x, z}) z c (D z) := by
  have hd : c.active \ {x} = {y, z} := by
    rw [h.act]; ext t; simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1 | h1 | h1, h2⟩
      · exact absurd h1 h2
      · exact Or.inl h1
      · exact Or.inr h1
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), h.xy.symm⟩
      · exact ⟨Or.inr (Or.inr rfl), h.xz.symm⟩
  obtain ⟨D, h1, h2⟩ := H.step c _ w hw (by rw [hd]; simp)
  rw [hd] at h1 h2
  refine ⟨D, fun j => ?_, by have := h2 y (by simp); rwa [pair_comm] at this, by have := h2 z (by simp); rwa [pair_comm] at this⟩
  have := h1 j
  rw [sum_pair h.yz, card_pair h.yz] at this
  push_cast at this; linarith

theorem leaf_low (H : Sys M K) (hM : Nice M) (h : Row M c x y z X Y Z) (hT : X + Y + Z = 1)
    (e1 : ∀ s, 0 ≤ s → s ≤ X → e ≤ EY M.f X Y Z s) (e2 : e ≤ ae M.f X Y Z) (e3 : ae M.f X Y Z ≤ ah M.f X Z Y) (hv : v ∈ K c ∅) :
    (e + ae M.f X Y Z) / 2 ≤ v y := by
  have hc := H.good _ _ _ hv
  have hT' : X + Z + Y = 1 := by linarith
  set β := ae M.f X Y Z with hβ
  -- only `y` is left
  have k1 : ∀ w ∈ K c {x, z}, β ≤ w y := fun w hw => (asky H hM hc h hT (last_y H hM hc h hw)).1
  have zatt : ∀ b ≤ β, ∀ a l, ValidPlan M z c (a :: l) → ∀ A ∈ Phi M (fun c' => K c' ∅) z (a :: l) c, b ≤ A y := fun b hb a l hl A hA => by
    rw [(row_end3 H hM hc h.symm hT' hl hA).2.2]; linarith
  have xatt : ∀ a l, ValidPlan M x c (a :: l) → ∀ A ∈ Phi M (fun c' => K c' ∅) x (a :: l) c, e ≤ A y := fun a l hl A hA => by
    obtain ⟨r1, r2, r3, r4, r5⟩ := row_mid H hM hc h hl hA
    rw [r4, hT, one_mul]; exact e1 _ r1 r2
  have k2 : ∀ w ∈ K c {x}, β ≤ w y := fun w hw => by
    obtain ⟨D, d, d1, d2⟩ := two_outer H h hw
    have b1 := (asky H hM hc h hT d1).1
    have b2 := Ask.lower d2 k1 (zatt β le_rfl)
    linarith [d y]
  have k3 : ∀ w ∈ K c {z}, (e + β) / 2 ≤ w y := fun w hw => by
    obtain ⟨D, d, d1, d2⟩ := two_left H hM hc h hw
    have b1 := Ask.lower d1 (fun w hw => e2.trans (k1 w hw)) xatt
    have b2 := (asky H hM hc h hT d2).1
    linarith [d y]
  obtain ⟨D, d, d1, d2, d3⟩ := three_left H hM hc h hv
  have b1 := Ask.lower d1 (fun w hw => e2.trans (k2 w hw)) xatt
  have b2 := (asky H hM hc h hT d2).1
  have b3 := Ask.lower d3 k3 (zatt _ (by linarith))
  linarith [d y]

/-- **What an outer ruler keeps at least**, whatever the three rulers decide. -/
theorem leaf_ph (h0 : 0 < γ) (h1 : γ < 1) (H : Sys M K) (hM : Nice M) (hf : M.f = tullock γ) (h : Row M c x y z X Y Z) (hT : X + Y + Z = 1) (hv : v ∈ K c ∅) :
    ∃ u ∈ Set.Icc Y 1, win (tullock γ) (1 - Z) Z / 2 * (Y ^ γ * (Ph γ (Y / u) * Ph γ u + Ph γ Y)) ≤ v y := by
  have hc := H.good _ _ _ hv
  obtain ⟨X0, Y0, Z0⟩ := h.pos hc
  have hT' : X + Z + Y = 1 := by linarith
  have w1 := win_le_one (γ := γ) (x := 1 - Z) (y := Z) (by linarith) Z0
  have w0 := win_nonneg (γ := γ) (x := 1 - Z) (y := Z) (by linarith) Z0.le
  have e3 : ae M.f X Y Z ≤ ah M.f X Z Y := by rw [hf, ah_eq hT' Y0]; exact ae_le h0 h1 hT X0 Y0 Z0
  have lb := ae_ge h0 h1 hT X0 Y0 Z0
  -- the least of the shares over all divisions
  have co : ContinuousOn (lo γ Y) (Set.Icc Y 1) := fun u hu => by
    have u0 : 0 < u := by linarith [hu.1]
    have a1 : Y / u ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity, by rw [div_le_one u0]; exact hu.1⟩
    have c1 : ContinuousAt (fun u : ℝ => Y / u) u := continuousAt_const.div continuousAt_id u0.ne'
    have c2 : ContinuousAt (fun u : ℝ => Ph γ (Y / u)) u := ContinuousAt.comp (f := fun u : ℝ => Y / u) (g := Ph γ) (Ph_cont h0 h1 a1) c1
    exact (continuousAt_const.mul (c2.mul (Ph_cont h0 h1 ⟨u0.le, hu.2⟩))).continuousWithinAt
  obtain ⟨u0, hu0, hm⟩ := isCompact_Icc.exists_isMinOn ⟨Y, le_rfl, by linarith⟩ co
  have low : ∀ s, 0 ≤ s → s ≤ X → lo γ Y u0 ≤ EY M.f X Y Z s := fun s s0 s1 => by
    rw [hf, EY_lo h0 hT Y0 s0]; exact hm ⟨by linarith, by linarith⟩
  have n := lo_nonneg h0 h1 Y0 hu0.1 hu0.2
  rw [← hf] at lb
  rcases le_total (lo γ Y u0) (ae M.f X Y Z) with g | g
  · refine ⟨u0, hu0, le_trans ?_ (leaf_low H hM h hT low g e3 hv)⟩
    have : lo γ Y u0 * win (tullock γ) (1 - Z) Z ≤ lo γ Y u0 := mul_le_of_le_one_right n w1
    rw [lo] at this
    rw [hf] at lb; rw [hf, lo]
    linarith
  · refine ⟨1, ⟨by linarith, le_rfl⟩, le_trans ?_ (leaf_low H hM h hT (e := ae M.f X Y Z) (fun s s0 s1 => g.trans (low s s0 s1)) le_rfl e3 hv)⟩
    rw [div_one, Ph_one h0, mul_one]
    rw [hf] at lb; rw [hf]
    linarith

/-! ### All three attack -/

/-- Every ruler attacks at once. -/
structure Al (f : ℝ → ℝ) (X Y Z Em Ep Eq : ℝ) : Prop extends Rc f X Y Z Em Ep Eq where
  y0 : Y < ae f X Y Z
  z0 : Z < ae f X Z Y
  py : Ep < ae f X Y Z
  pz : Eq < ae f X Z Y
  qy : Ep + ah f X Z Y < 2 * ae f X Y Z
  qz : Eq + ah f X Y Z < 2 * ae f X Z Y

/-- Only the middle ruler is left: the outer rulers keep what they have, or what a best attack leaves. -/
theorem last_low (H : Sys M K) (hM : Nice M) (hc : Good c) (h : Row M c x y z X Y Z) (R : Rc M.f X Y Z Em Ep Eq) (hw : w ∈ K c {y, z}) :
    w y ≤ max Ep Y ∧ w z ≤ max Eq Z := by
  have key : ∀ A, War M K c x A → A y = Ep ∧ A z = Eq := by
    rintro A ⟨⟨a, l, hl, hA⟩, best⟩
    obtain ⟨s0, hs0⟩ := R.ex
    obtain ⟨r1, r2, r3, r4, r5⟩ := row_mid H hM hc h hl hA
    rw [R.T, one_mul] at r3 r4 r5
    obtain ⟨b, hb, hs⟩ := row_plan hM hc h hs0.1 hs0.2.1
    obtain ⟨B, hB, hB'⟩ := best b [] hb
    rw [(row_mid H hM hc h hb hB).2.2.1, hs, R.T, one_mul, r3] at hB'
    have : Bst M.f X Y Z (SR04.stk a y) := ⟨r1, r2, fun s' h1 h2 => (hs0.2.2 s' h1 h2).trans hB'⟩
    exact ⟨by rw [r4, (R.b _ this).2.1], by rw [r5, (R.b _ this).2.2]⟩
  exact ⟨Ask.hull (last_x H hM hc h hw) (fun w hw => by rw [(all_done H hM hc h hw).2.1]; exact le_max_right _ _) fun A hA => by
      rw [(key A hA).1]; exact le_max_left _ _,
    Ask.hull (last_x H hM hc h hw) (fun w hw => by rw [(all_done H hM hc h hw).2.2]; exact le_max_right _ _) fun A hA => by
      rw [(key A hA).2]; exact le_max_left _ _⟩

/-- **All three attack**: the payoffs. -/
theorem Al.val (H : Sys M K) (hM : Nice M) (hc : Good c) (h : Row M c x y z X Y Z) (R : Al M.f X Y Z Em Ep Eq) (hw : w ∈ K c ∅) :
    3 * w x = Em + am M.f X Y Z + am M.f X Z Y ∧ 3 * w y = Ep + ae M.f X Y Z + ah M.f X Z Y ∧ 3 * w z = Eq + ah M.f X Y Z + ae M.f X Z Y := by
  have hT' : X + Z + Y = 1 := by linarith [R.T]
  have ly : ∀ w ∈ K c {x, z}, w x = am M.f X Y Z := fun w hw =>
    ((asky H hM hc h R.T (last_y H hM hc h hw)).2.1 fun w hw => by rw [(all_done H hM hc h hw).2.1]; exact R.y0).1
  have lz : ∀ w ∈ K c {x, y}, w x = am M.f X Z Y := fun w hw =>
    ((asky H hM hc h.symm hT' (last_y H hM hc h.symm hw)).2.1 fun w hw => by rw [(all_sym H hM hc h hw).2.2]; exact R.z0).1
  have post : ∀ w ∈ K c {x}, w x < Em := by
    intro w hw
    obtain ⟨D, d, d1, d2⟩ := two_outer H h hw
    have b1 : D y x ≤ max (am M.f X Y Z) (am M.f X Z Y) :=
      Ask.hull d1 (fun w hw => by rw [lz w hw]; exact le_max_right _ _) fun A ⟨⟨a, l, hl, hA⟩, _⟩ => by
        rw [(row_end3 H hM hc h R.T hl hA).1]; exact le_max_left _ _
    have b2 : D z x ≤ max (am M.f X Y Z) (am M.f X Z Y) :=
      Ask.hull d2 (fun w hw => by rw [ly w hw]; exact le_max_left _ _) fun A ⟨⟨a, l, hl, hA⟩, _⟩ => by
        rw [(row_end3 H hM hc h.symm hT' hl hA).1]; exact le_max_right _ _
    linarith [max_lt R.m1 R.m2, d x]
  have vy : ∀ w ∈ K c {y}, w y < ae M.f X Y Z := fun w hw => by
    obtain ⟨D, d, d1, d2⟩ := two_left H hM hc h.symm hw
    have d1 : Is x y z (D x) Em Ep Eq := R.toRc.askx H hM hc h (fun w hw => by rw [lz w hw]; exact R.m2) d1
    have d2 := (asky H hM hc h.symm hT' d2).2.1 (fun w hw => by
      rw [pair_comm] at hw; exact (last_low H hM hc h R.toRc hw).2.trans_lt (max_lt R.pz R.z0))
    linarith [d y, d1.2.1, d2.2.2, R.qy]
  have vz : ∀ w ∈ K c {z}, w z < ae M.f X Z Y := fun w hw => by
    obtain ⟨D, d, d1, d2⟩ := two_left H hM hc h hw
    have d1 : Is x y z (D x) Em Ep Eq := R.toRc.askx H hM hc h (fun w hw => by rw [ly w hw]; exact R.m1) d1
    have d2 := (asky H hM hc h R.T d2).2.1 (fun w hw => (last_low H hM hc h R.toRc hw).1.trans_lt (max_lt R.py R.y0))
    linarith [d z, d1.2.2, d2.2.2, R.qz]
  obtain ⟨D, d, d1, d2, d3⟩ := three_left H hM hc h hw
  have d1 : Is x y z (D x) Em Ep Eq := R.toRc.askx H hM hc h post d1
  have d2 := (asky H hM hc h R.T d2).2.1 vy
  have d3 := (asky H hM hc h.symm hT' d3).2.1 vz
  exact ⟨by linarith [d x, d1.1, d2.1, d3.1], by linarith [d y, d1.2.1, d2.2.1, d3.2.2], by linarith [d z, d1.2.2, d2.2.2, d3.2.1]⟩

end SR05
