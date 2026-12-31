/- SR05J: the best division of a ruler between two others: a single function `us`, and how it moves with the armies. -/
import SR05H
import SR05B

open Finset

set_option linter.unusedSectionVars false

namespace SR05

open Real SR01 SR03 SR04
open Set (Icc)

variable {γ B C X Y Z u u' s : ℝ}

/-! ### Minimisers of a function that is convex in one direction -/

section
open Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ × E → ℝ} {u0 : ℝ} {p0 : E}

/-- The place of the minimum moves at most in proportion to the parameters. -/
theorem argmin_lip (hF : ContDiffAt ℝ 2 F (u0, p0)) {c r0 : ℝ} (hc : 0 < c) (hr0 : 0 < r0)
    (h : ∀ δ, |δ| < r0 → c * δ ^ 2 ≤ F (u0 + δ, p0) + F (u0 - δ, p0) - 2 * F (u0, p0)) :
    ∃ L > 0, ∃ r > 0, ∀ u v p q, |u - u0| < r → |v - u0| < r → ‖p - p0‖ < r → ‖q - p0‖ < r →
      F (u, p) ≤ F ((u + v) / 2, p) → F (v, q) ≤ F ((u + v) / 2, q) → |v - u| ≤ L * ‖p - q‖ := by
  have nn : ∀ δ : ℝ, ‖((δ, 0) : ℝ × E)‖ = |δ| := fun δ => by simp [Prod.norm_def]
  obtain ⟨r1, hr1, H1⟩ := convex_near (D := {h : ℝ × E | ∃ δ : ℝ, h = (δ, 0)}) (c := c) (r0 := r0) hF (by rintro h ⟨δ, rfl⟩ s; exact ⟨s * δ, by simp⟩) hc hr0 (by
    rintro h ⟨δ, rfl⟩ hh
    rw [nn] at hh ⊢
    rw [sq_abs]
    have := h δ hh
    have e1 : ((u0, p0) : ℝ × E) + (δ, 0) = (u0 + δ, p0) := by simp
    have e2 : ((u0, p0) : ℝ × E) - (δ, 0) = (u0 - δ, p0) := by simp
    rwa [e1, e2])
  obtain ⟨M, M0, r2, hr2, H2⟩ := sd_bound hF
  refine ⟨4 * M / c, by positivity, min r1 r2 / 2, by positivity, fun u v p q hu hv hp hq h1 h2 => ?_⟩
  have m1 := min_le_left r1 r2; have m2 := min_le_right r1 r2
  obtain ⟨u1, u2⟩ := abs_lt.1 hu; obtain ⟨v1, v2⟩ := abs_lt.1 hv
  have mid : |(u + v) / 2 - u0| < min r1 r2 / 2 := by rw [abs_lt]; constructor <;> linarith
  have half : |(v - u) / 2| < min r1 r2 / 2 := by rw [abs_lt]; constructor <;> linarith
  have dist : ∀ {w : ℝ} {p' : E}, |w - u0| < min r1 r2 / 2 → ‖p' - p0‖ < min r1 r2 / 2 → ‖((w, p') : ℝ × E) - (u0, p0)‖ < min r1 r2 / 2 := by
    intro w p' h h'
    rw [Prod.mk_sub_mk, Prod.norm_def]; simp only [Real.norm_eq_abs]; exact max_lt h h'
  have cv : ∀ p', ‖p' - p0‖ < min r1 r2 / 2 → c / 2 * ((v - u) / 2) ^ 2 ≤ F (v, p') + F (u, p') - 2 * F ((u + v) / 2, p') := by
    intro p' hp'
    have := H1 ((u + v) / 2, p') (by have := dist mid hp'; linarith) ((v - u) / 2, 0) ⟨_, rfl⟩ (by rw [nn]; linarith)
    rw [nn, sq_abs] at this
    have e1 : (((u + v) / 2, p') : ℝ × E) + ((v - u) / 2, 0) = (v, p') := by simp; ring
    have e2 : (((u + v) / 2, p') : ℝ × E) - ((v - u) / 2, 0) = (u, p') := by simp; ring
    rwa [e1, e2] at this
  have a1 := cv p hp; have a2 := cv q hq
  have pq : ‖p - q‖ < min r1 r2 := by
    have : p - q = (p - p0) - (q - p0) := by abel
    rw [this]; exact (norm_sub_le _ _).trans_lt (by linarith)
  have mx := H2 (u, q) (v - u, 0) (0, p - q) (by have := dist hu hq; linarith) (by rw [nn, abs_lt]; constructor <;> linarith)
    (by simp [Prod.norm_def]; linarith)
  have n3 : ‖((0, p - q) : ℝ × E)‖ = ‖p - q‖ := by simp [Prod.norm_def]
  have e1 : ((u, q) : ℝ × E) + (v - u, 0) + (0, p - q) = (v, p) := by simp
  have e2 : ((u, q) : ℝ × E) + (v - u, 0) = (v, q) := by simp
  have e3 : ((u, q) : ℝ × E) + (0, p - q) = (u, p) := by simp
  rw [nn, n3, e1, e2, e3] at mx
  have b1 := (abs_le.1 mx).2
  have b2 : c / 4 * |v - u| ^ 2 ≤ M * |v - u| * ‖p - q‖ := by rw [sq_abs]; nlinarith
  rcases (abs_nonneg (v - u)).eq_or_lt with e | e
  · rw [← e]; positivity
  · have : c / 4 * |v - u| ≤ M * ‖p - q‖ := by
      by_contra hn
      push Not at hn
      have := mul_lt_mul_of_pos_right hn e
      nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith

end

/-! ### The best division -/

/-- What the attacked middle ruler leaves to `B` and `C` for the division `u`. -/
noncomputable def cut (γ B C u : ℝ) : ℝ := lo γ B u + lo γ C (1 - u)

/-- The best division: `B` holds `us γ B C` after the defence, `C` the rest. -/
noncomputable def us (γ B C : ℝ) : ℝ := 1 - xs γ C B

theorem cut_symm : cut γ C B (1 - u) = cut γ B C u := by unfold cut; rw [sub_sub_cancel, add_comm]

theorem lo_eq (h0 : 0 < γ) (hB : 0 < B) (hu : B ≤ u) : lo γ B u = B ^ γ * u ^ γ / (B ^ γ + (u - B) ^ γ) * Ph γ u := by
  rcases hu.eq_or_lt with rfl | hu
  · have p := rpow_pos_of_pos hB γ
    unfold lo; rw [div_self hB.ne', Ph_one h0, sub_self, zero_rpow h0.ne', add_zero]; field_simp
  · rw [front_ph hB hu]; unfold lo; ring

theorem cutl_eq (h0 : 0 < γ) (hB : 0 < B) (hC : 0 < C) (hu : B ≤ u) (hu' : u ≤ 1 - C) : cutl γ B u C (C ^ γ) = cut γ B C u := by
  unfold cutl cut
  rw [lo_eq h0 hB hu, lo_eq h0 hC (by linarith), Ph_symm]; ring

section
variable (h0 : 0 < γ) (h1 : γ < 1)
include h0 h1

theorem GG_cut (hT : X + Y + Z = 1) (hY : 0 < Y) (hZ : 0 < Z) (hs : 0 ≤ s) (hs' : s ≤ X) :
    GG (tullock γ) X Y Z s = 1 - cut γ Y Z (Y + s) := by
  rw [GG_lo h0 hT hY hZ hs hs']; unfold cut; rw [show 1 - (Y + s) = X - s + Z by linarith]; ring

theorem best_one (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) (hT : X + Y + Z = 1) (h : Bst (tullock γ) X Y Z s) {s' : ℝ} (h' : Bst (tullock γ) X Y Z s') : s = s' := by
  have e : X = 1 - Y - Z := by linarith
  subst e
  obtain ⟨a1, a2⟩ := (Bst.iff_loss h0 hY hZ).1 h
  obtain ⟨b1, b2⟩ := (Bst.iff_loss h0 hY hZ).1 h'
  exact (tullock_tri h0 h1).uniq _ _ _ hX hY hZ _ a1 _ b1 a2 b2

theorem us_bst (hB : 0 < B) (hC : 0 < C) (h : B + C < 1) : Bst (tullock γ) (1 - B - C) C B (1 - C - us γ B C) := by
  have := xs_spec (γ := γ) h0 hC hB (by linarith)
  unfold us
  rw [show 1 - C - (1 - xs γ C B) = xs γ C B - C by ring, show 1 - B - C = 1 - C - B by ring]; exact this

theorem us_mem (hB : 0 < B) (hC : 0 < C) (h : B + C < 1) : B < us γ B C ∧ us γ B C < 1 - C := by
  have b := us_bst h0 h1 hB hC h
  have b' := b
  rw [show 1 - B - C = 1 - C - B by ring] at b'
  obtain ⟨a1, a2⟩ := (Bst.iff_loss h0 hC hB).1 b'
  have := (tullock_tri h0 h1).inner _ _ _ (by linarith : 0 < 1 - C - B) hC hB _ a1 a2
  exact ⟨by linarith [this.2], by linarith [this.1]⟩

/-- Every best division is this one. -/
theorem us_uniq (hB : 0 < B) (hC : 0 < C) (h : B + C < 1) (hs : Bst (tullock γ) (1 - B - C) C B s) : s = 1 - C - us γ B C :=
  best_one h0 h1 (by linarith) hC hB (by ring) hs (us_bst h0 h1 hB hC h)

theorem us_min (hB : 0 < B) (hC : 0 < C) (h : B + C < 1) (hu : B ≤ u) (hu' : u ≤ 1 - C) : cut γ B C (us γ B C) ≤ cut γ B C u := by
  have b := us_bst h0 h1 hB hC h
  have := b.2.2 (1 - C - u) (by linarith) (by linarith)
  rw [GG_cut h0 h1 (by ring) hC hB b.1 b.2.1, GG_cut h0 h1 (by ring) hC hB (by linarith) (by linarith)] at this
  rw [show C + (1 - C - u) = 1 - u by ring, show C + (1 - C - us γ B C) = 1 - us γ B C by ring, cut_symm, cut_symm] at this
  linarith

theorem us_symm (hB : 0 < B) (hC : 0 < C) (h : B + C < 1) : us γ C B = 1 - us γ B C := by
  have b := us_bst h0 h1 hB hC h
  obtain ⟨m1, m2⟩ := us_mem h0 h1 hB hC h
  -- the mirrored division
  have : Bst (tullock γ) (1 - C - B) B C (us γ B C - B) := by
    refine ⟨by linarith, by linarith, fun s' a1 a2 => ?_⟩
    rw [GG_cut h0 h1 (by ring) hB hC a1 a2, GG_cut h0 h1 (by ring) hB hC (by linarith) (by linarith)]
    have := us_min h0 h1 hB hC h (u := B + s') (by linarith) (by linarith)
    rw [show B + (us γ B C - B) = us γ B C by ring]; linarith
  have := us_uniq h0 h1 hC hB (by linarith) this
  linarith

/-- The best division, written for the row with `Y` first. -/
theorem us_row (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) (hT : X + Y + Z = 1) : (∃ s, Bst (tullock γ) X Y Z s) ∧
    ∀ s, Bst (tullock γ) X Y Z s → GG (tullock γ) X Y Z s = 1 - cut γ Y Z (us γ Y Z) ∧ EY (tullock γ) X Y Z s = lo γ Y (us γ Y Z) ∧
      EZ (tullock γ) X Y Z s = lo γ Z (1 - us γ Y Z) := by
  have e : X = 1 - Z - Y := by linarith
  subst e
  refine ⟨⟨_, us_bst h0 h1 hZ hY (by linarith)⟩, fun s hs => ?_⟩
  have e := us_uniq h0 h1 hZ hY (by linarith) hs
  have sy := us_symm h0 h1 hY hZ (by linarith)
  have u1 : Y + s = us γ Y Z := by rw [e, sy]; ring
  exact ⟨by rw [GG_cut h0 h1 (by ring) hY hZ hs.1 hs.2.1, u1], by rw [EY_lo h0 (by ring) hY hs.1, u1], by
    rw [EZ_lo h0 (by ring) hY hZ hs.1 hs.2.1, u1]⟩

end

end SR05
