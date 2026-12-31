/- SR05Q: the best plans of the ruler in the middle of four, near the tie. -/
import SR05P
import SR05O
import SR05I

open Finset

set_option linter.unusedSectionVars false

namespace SR05

open Real SR03 SR04
open SR01 hiding stk
open Set (Icc)

variable {γ B C X Y Z ε : ℝ}

/-- The chance to lose one of the two large fronts. -/
noncomputable def qq (γ ε C : ℝ) : ℝ := ε ^ γ * pr γ ((1 - C) / 2) ε (ε ^ γ)

/-- What the dust ruler `C` gets next to a half that he does not touch. -/
noncomputable def vd (γ C : ℝ) : ℝ := (lo γ C (1 - us γ ((1 - C) / 2) C) + ph γ C) / 2

/-- Payoff of the third neighbour when he is not attacked, and when he is attacked and holds out. -/
noncomputable def psi0 (γ ε C : ℝ) : ℝ := (1 - qq γ ε C) ^ 2 * ph γ C + (2 * qq γ ε C * (1 - qq γ ε C) + qq γ ε C ^ 2) * vd γ C
noncomputable def psi1 (γ ε C : ℝ) : ℝ := (1 - qq γ ε C) ^ 2 * ph γ C + 2 * qq γ ε C * (1 - qq γ ε C) * vd γ C + qq γ ε C ^ 2 * ph γ C

theorem S0_mono {u u' e τ : ℝ} (p : 0 ≤ pr γ B ε e) (q : e * pr γ B ε e ≤ 1) (h : aa γ B u C τ ≤ aa γ B u' C τ) : S0 γ B u B u ε e C τ ≤ S0 γ B u' B u' ε e C τ := by
  unfold S0
  generalize aa γ B u C τ = x at *
  generalize aa γ B u' C τ = x' at *
  generalize pr γ B ε e = P at *
  have := mul_le_mul_of_nonneg_left h (mul_nonneg (by linarith : 0 ≤ 2 * P) (by linarith : 0 ≤ 1 - e * P))
  linarith

section
variable (h0 : 0 < γ) (h1 : γ < 1)
include h0 h1

/-- The middle ruler of three gets at most the largest of the numbers in question. -/
theorem row_ub {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c : Config V} {x y z : V} {K : Config V → Finset V → Set (V → ℝ)} {w : V → ℝ} {b : ℝ}
    (H : Sys M K) (hM : Nice M) (hf : M.f = tullock γ) (hc : Good c) (h : Row M c x y z X Y Z) (hT : X + Y + Z = 1) (b0 : X ≤ b)
    (b1 : ph γ X ≤ b) (b2 : ∀ s, 0 ≤ s → s ≤ X → SR04.GG (tullock γ) X Y Z s ≤ b) (hw : w ∈ K c ∅) : w x ≤ b := by
  have hT' : X + Z + Y = 1 := by linarith
  obtain ⟨X0, Y0, Z0⟩ := h.pos hc
  have am_le : ∀ {Y Z : ℝ}, 0 < Y → 0 < Z → X + Y + Z = 1 → am (tullock γ) X Y Z ≤ ph γ X := fun {Y Z} hY hZ hT => by
    have s := (tullock_tri h0 h1).step X Z Y X0 hZ hY
    have e : win (tullock γ) X (Z + Y) = ph γ X := by rw [show Z + Y = 1 - X by linarith, win_ph X0.le]; rfl
    unfold am; rw [← win_flip γ X0 hY, ← e]
    exact s.le
  refine H.bound (c := c) (t := x) (R := ∅) (b := b) (by rw [h.rx]; exact b0) (fun r hr _ A hA => ?_) ∅ (empty_subset _) w hw
  obtain ⟨⟨a, l, hl, hA⟩, -⟩ := hA
  rw [h.act] at hr
  simp only [mem_insert, mem_singleton] at hr
  rcases hr with rfl | rfl | rfl
  · obtain ⟨r1, r2, r3, -, -⟩ := row_mid H hM hc h hl hA
    rw [hT, one_mul, hf] at r3; rw [r3]; exact b2 _ r1 r2
  · rw [(row_end3 H hM hc h hT hl hA).1, hf]; exact (am_le Y0 Z0 hT).trans b1
  · rw [(row_end3 H hM hc h.symm hT' hl hA).1, hf]; exact (am_le Z0 Y0 hT').trans b1

/-- The dust ruler between two nearly equal halves. -/
theorem dust_ub : ∃ N > 0, ∃ r > 0, ∀ Ba Bb C : ℝ, |Ba - 1 / 2| < r → |Bb - 1 / 2| < r → 0 < C → C < r → Ba + Bb + C = 1 →
    ∀ {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c : Config V} {x y z : V} {K : Config V → Finset V → Set (V → ℝ)} {w : V → ℝ}, Sys M K → Nice M → M.f = tullock γ →
    Good c → Row M c x y z C Ba Bb → w ∈ K c ∅ → w x ≤ ph γ C + N * ((Ba - Bb) / 2) ^ 2 := by
  obtain ⟨N, hN, r1, hr1, H1⟩ := dust_mid h0 h1
  obtain ⟨r2, hr2, H2⟩ := mid_Cl h0 h1
  refine ⟨N, hN, min r1 r2, by positivity, fun Ba Bb C ha hb hC hCr hs V _ _ M c x y z K w H hM hf hc h hw => ?_⟩
  have m1 := min_le_left r1 r2; have m2 := min_le_right r1 r2
  have q : 0 ≤ N * ((Ba - Bb) / 2) ^ 2 := by positivity
  obtain ⟨a1, a2⟩ := abs_lt.1 ha; obtain ⟨b1, b2⟩ := abs_lt.1 hb
  refine row_ub h0 h1 H hM hf hc h (by linarith) (by linarith [(H2 C hC (by linarith)).m0]) (by linarith) (fun s s0 s1 => ?_) hw
  have := H1 ((Ba - Bb) / 2) C s (by rw [abs_lt]; constructor <;> linarith) hC (by linarith) s0 s1
  rwa [show 1 / 2 - C / 2 + (Ba - Bb) / 2 = Ba by linarith, show 1 / 2 - C / 2 - (Ba - Bb) / 2 = Bb by linarith] at this

set_option maxHeartbeats 1000000 in
/-- The scaled loss is least with equal halves and best continuations. -/
theorem S0_least : ∃ m > 0, ∃ r > 0, ∀ Ba Bb C ε : ℝ, |Ba - 1 / 2| < r → |Bb - 1 / 2| < r → 0 < C → C < r → Ba + Bb + C = 1 → 0 < ε → ε < r →
    S0 γ ((1 - C) / 2) (us γ ((1 - C) / 2) C) ((1 - C) / 2) (us γ ((1 - C) / 2) C) ε (ε ^ γ) C (C ^ γ) + m * ((Ba - Bb) / 2) ^ 2 ≤
      S0 γ Ba (us γ Ba C) Bb (us γ Bb C) ε (ε ^ γ) C (C ^ γ) ∧
    S1 γ ((1 - C) / 2) ((1 - C) / 2) ε (ε ^ γ) C (C ^ γ) + m * ((Ba - Bb) / 2) ^ 2 ≤ S1 γ Ba Bb ε (ε ^ γ) C (C ^ γ) ∧
    0 ≤ pr γ Ba ε (ε ^ γ) ∧ pr γ Ba ε (ε ^ γ) ≤ 4 ∧ 0 ≤ pr γ Bb ε (ε ^ γ) ∧ pr γ Bb ε (ε ^ γ) ≤ 4 := by
  obtain ⟨m1, hm1, r1, hr1, H1⟩ := halves0 h0 h1
  obtain ⟨m2, hm2, r2, hr2, H2⟩ := halves1 h0 h1
  have rm : 0 < min (min r1 r2) (1 / 100) := by positivity
  obtain ⟨r3, hr3, H3⟩ := half_near h0 h1 rm
  obtain ⟨r4, hr4, H4⟩ := dust_small h0 h1 rm
  set r := min (min (min r1 r2) (1 / 100)) (min r3 r4) with hr
  have n1 : r ≤ min (min r1 r2) (1 / 100) := min_le_left _ _
  have n2 : r ≤ r3 := (min_le_right _ _).trans (min_le_left _ _)
  have n3 : r ≤ r4 := (min_le_right _ _).trans (min_le_right _ _)
  have n4 : min (min r1 r2) (1 / 100) ≤ r1 := (min_le_left _ _).trans (min_le_left _ _)
  have n5 : min (min r1 r2) (1 / 100) ≤ r2 := (min_le_left _ _).trans (min_le_right _ _)
  have n6 : min (min r1 r2) (1 / 100) ≤ 1 / 100 := min_le_right _ _
  have c1 := cc_half; have c2 := cc_lt
  have c7 : (7:ℝ) / 10 < cc := by nlinarith [cc_sq, cc_pos]
  refine ⟨min m1 m2, by positivity, r, by positivity, fun Ba Bb C ε ha hb hC hCr hs hε hεr => ?_⟩
  have mm1 := min_le_left m1 m2; have mm2 := min_le_right m1 m2
  have y2 : 0 ≤ ((Ba - Bb) / 2) ^ 2 := sq_nonneg _
  have mm1' := mul_le_mul_of_nonneg_right mm1 y2; have mm2' := mul_le_mul_of_nonneg_right mm2 y2
  obtain ⟨a1, a2⟩ := abs_lt.1 ha; obtain ⟨b1, b2⟩ := abs_lt.1 hb
  have ua := H3 Ba C (by linarith) hC (by linarith); have ub := H3 Bb C (by linarith) hC (by linarith)
  have hy : |(Ba - Bb) / 2| < min (min r1 r2) (1 / 100) := by rw [abs_lt]; constructor <;> linarith
  have ec := (H4 ε hε (by linarith)).1; have tc := (H4 C hC (by linarith)).1
  have e0 := rpow_pos_of_pos hε γ; have t0 := rpow_pos_of_pos hC γ
  have pe : |ε| < min (min r1 r2) (1 / 100) := by rw [abs_of_pos hε]; linarith
  have pe' : |ε ^ γ| < min (min r1 r2) (1 / 100) := by rw [abs_of_pos e0]; linarith
  have pC : |C| < min (min r1 r2) (1 / 100) := by rw [abs_of_pos hC]; linarith
  have pC' : |C ^ γ| < min (min r1 r2) (1 / 100) := by rw [abs_of_pos t0]; linarith
  have g0 := H1 ((Ba - Bb) / 2) (us γ Ba C) (us γ Bb C) ε (ε ^ γ) C (C ^ γ) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have g1 := H2 ((Ba - Bb) / 2) ε (ε ^ γ) C (C ^ γ) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have ea : 1 / 2 - C / 2 + (Ba - Bb) / 2 = Ba := by linarith
  have eb : 1 / 2 - C / 2 - (Ba - Bb) / 2 = Bb := by linarith
  have ec' : 1 / 2 - C / 2 = (1 - C) / 2 := by ring
  rw [ea, eb, ec'] at g0 g1
  have prb : ∀ {B : ℝ}, |B - 1 / 2| < r → 0 ≤ pr γ B ε (ε ^ γ) ∧ pr γ B ε (ε ^ γ) ≤ 4 := fun {B} hB => by
    obtain ⟨b1, b2⟩ := abs_lt.1 hB
    have : B - ε ≤ (B - ε) ^ γ := by
      have := rpow_le_rpow_of_exponent_ge (by linarith : 0 < B - ε) (by linarith) h1.le
      rwa [rpow_one] at this
    unfold pr
    exact ⟨div_nonneg one_pos.le (by linarith), by rw [div_le_iff₀ (by linarith)]; linarith⟩
  have hB : |(1 - C) / 2 - 1 / 2| < r := by rw [show (1 - C) / 2 - 1 / 2 = -(C / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith
  obtain ⟨p1, p2⟩ := prb ha; obtain ⟨p3, p4⟩ := prb hb; obtain ⟨p5, p6⟩ := prb hB
  refine ⟨?_, by linarith, p1, p2, p3, p4⟩
  -- the best continuation
  set B := (1 - C) / 2 with hBd
  set ū := (us γ Ba C + us γ Bb C) / 2 with hū
  obtain ⟨u1, u2⟩ := abs_lt.1 ua; obtain ⟨u3, u4⟩ := abs_lt.1 ub
  have B0 : 0 < B := by rw [hBd]; linarith
  obtain ⟨v1, v2⟩ := us_mem h0 h1 B0 hC (by rw [hBd]; linarith)
  have mn := us_min h0 h1 B0 hC (by rw [hBd]; linarith) (u := ū) (by rw [hBd, hū]; linarith) (by rw [hū]; linarith)
  have aal : aa γ B (us γ B C) C (C ^ γ) ≤ aa γ B ū C (C ^ γ) := by
    unfold aa
    rw [cutl_eq h0 B0 hC v1.le v2.le, cutl_eq h0 B0 hC (by rw [hBd, hū]; linarith) (by rw [hū]; linarith)]
    linarith
  have := S0_mono (C := C) (τ := C ^ γ) p5 (by nlinarith : ε ^ γ * pr γ B ε (ε ^ γ) ≤ 1) aal
  linarith

end

end SR05
