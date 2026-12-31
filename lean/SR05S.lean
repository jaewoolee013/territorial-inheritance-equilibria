/- SR05S: four rulers, one in the middle, near the tie: whoever is asked first attacks at once. -/
import SR05Q

open Finset

set_option linter.unusedSectionVars false

namespace SR05

open Real SR03 SR04
open SR01 hiding stk
open Set (Icc)

variable {γ B C X Y Z ε J : ℝ}

/-- The share of the winner between two armies `ε`. -/
noncomputable def Eme (γ ε : ℝ) : ℝ := 1 - cut γ ε ε (us γ ε ε)
noncomputable def mE (γ ε : ℝ) : ℝ := (Eme γ ε + am (tullock γ) (1 - ε - ε) ε ε + am (tullock γ) (1 - ε - ε) ε ε) / 3
noncomputable def wI (γ ε J : ℝ) : ℝ := win (tullock γ) J (1 - J - ε - ε)
noncomputable def wK (γ ε J : ℝ) : ℝ := win (tullock γ) ε (1 - J - ε - ε)
noncomputable def mJ (γ ε J : ℝ) : ℝ := (1 - cut γ J ε (us γ J ε) + am (tullock γ) (1 - J - ε) J ε + am (tullock γ) (1 - J - ε) ε J) / 3
noncomputable def vK (γ ε J : ℝ) : ℝ :=
  wK γ ε J * lo γ J (us γ J ε) + (1 - wK γ ε J) * ((lo γ J (us γ J ε) + ae (tullock γ) (1 - J - ε) J ε + ah (tullock γ) (1 - J - ε) ε J) / 3)
/-- What the attacks of the three outer rulers bring to the third neighbour and to the middle ruler, added up. -/
noncomputable def gi (γ ε J : ℝ) : ℝ := wI γ ε J * Eme γ ε + 2 * vK γ ε J
noncomputable def gj (γ ε J : ℝ) : ℝ := (1 - wI γ ε J) * mE γ ε + 2 * ((1 - wK γ ε J) * mJ γ ε J)

section
variable (h0 : 0 < γ) (h1 : γ < 1)
include h0 h1

/-- An attacked ruler has less than with the same army in a duel. -/
theorem lo_le {u : ℝ} (hY : 0 < Y) (hu : Y ≤ u) (hu' : u ≤ 1) : lo γ Y u ≤ ph γ Y := by
  have hY1 : Y ≤ 1 := hu.trans hu'
  rcases hu.eq_or_lt with rfl | hu
  · unfold lo; rw [div_self hY.ne', Ph_one h0, one_mul]; rfl
  rcases hu'.eq_or_lt with rfl | hu'
  · rw [lo_one h0]; rfl
  have s := (tullock_tri h0 h1).step Y (1 - u) (u - Y) hY (by linarith) (by linarith)
  have u0 : 0 < u := hY.trans hu
  have e1 : win (tullock γ) Y (u - Y) = (Y / u) ^ γ * Ph γ (Y / u) := by
    have a := rpow_pos_of_pos hY γ; have b := rpow_pos_of_pos (sub_pos.2 hu) γ; have d := rpow_pos_of_pos u0 γ
    unfold win Ph gg; simp only [tullock_app]
    rw [show 1 - Y / u = (u - Y) / u by field_simp, div_rpow hY.le u0.le, div_rpow (by linarith) u0.le]
    field_simp
  have e2 : win (tullock γ) (Y + (u - Y)) (1 - u) = u ^ γ * Ph γ u := by rw [show Y + (u - Y) = u by ring, win_ph u0.le]
  have e3 : win (tullock γ) Y (1 - u + (u - Y)) = ph γ Y := by rw [show 1 - u + (u - Y) = 1 - Y by ring, win_ph hY.le]; rfl
  rw [e1, e2, e3, div_rpow hY.le u0.le] at s
  have d := rpow_pos_of_pos u0 γ
  have : Y ^ γ / u ^ γ * Ph γ (Y / u) * (u ^ γ * Ph γ u) = lo γ Y u := by unfold lo; field_simp
  rw [this] at s; exact s.le

theorem ph_self (hY : 0 < Y) (hY' : Y ≤ 1 / 2) : Y ≤ ph γ Y := by
  have a := rpow_pos_of_pos hY γ
  have q : (0:ℝ) < 1 - Y := by linarith
  have b := rpow_pos_of_pos q γ
  unfold ph Ph gg
  rw [mul_one_div, le_div_iff₀ (by positivity)]
  -- `Y (1-Y)^γ ≤ (1-Y) Y^γ`
  have e1 : (1 - Y) ^ γ = (1 - Y) * (1 - Y) ^ (γ - 1) := by rw [← rpow_one_add' q.le (by linarith)]; congr 1; ring
  have e2 : Y ^ γ = Y * Y ^ (γ - 1) := by rw [← rpow_one_add' hY.le (by linarith)]; congr 1; ring
  have m : (1 - Y) ^ (γ - 1) ≤ Y ^ (γ - 1) := rpow_le_rpow_of_nonpos hY (by linarith) (by linarith)
  have : Y * (1 - Y) ^ γ ≤ (1 - Y) * Y ^ γ := by
    rw [e1, e2]; have := mul_le_mul_of_nonneg_left m (mul_nonneg hY.le q.le); linarith
  linarith

/-- An outer ruler with at most half of the total gets at most what he would get in a duel with all the others. -/
theorem outer_ub {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c : Config V} {x y z : V} {K : Config V → Finset V → Set (V → ℝ)} {w : V → ℝ}
    (H : Sys M K) (hM : Nice M) (hf : M.f = tullock γ) (hc : Good c) (h : Row M c x y z X Y Z) (hT : X + Y + Z = 1) (hY : Y ≤ 1 / 2) (hw : w ∈ K c ∅) : w y ≤ ph γ Y := by
  have hT' : X + Z + Y = 1 := by linarith
  obtain ⟨X0, Y0, Z0⟩ := h.pos hc
  refine H.bound (c := c) (t := y) (R := ∅) (b := ph γ Y) (by rw [h.ry]; exact ph_self h0 h1 Y0 hY) (fun r hr _ A hA => ?_) ∅ (empty_subset _) w hw
  obtain ⟨⟨a, l, hl, hA⟩, -⟩ := hA
  rw [h.act] at hr
  simp only [mem_insert, mem_singleton] at hr
  rcases hr with rfl | rfl | rfl
  · obtain ⟨r1, r2, -, r4, -⟩ := row_mid H hM hc h hl hA
    rw [hT, one_mul, hf, EY_lo h0 hT Y0 r1] at r4
    rw [r4]; exact lo_le h0 h1 Y0 (by linarith) (by linarith)
  · rw [(row_end3 H hM hc h hT hl hA).2.1, hf]; exact ae_le h0 h1 hT X0 Y0 Z0
  · rw [(row_end3 H hM hc h.symm hT' hl hA).2.2, hf, ah_eq hT' Y0]; exact le_rfl

end

end SR05
