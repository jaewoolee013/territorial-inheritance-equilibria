/- SR06ZO: **no equilibrium payoffs in the fork when a lottery of nature decides ties** between the two candidates for the inheritance (compare SR06V, SR06RV, SR06RW): one of the two candidates
inherits for sure on each side of the tie, and at the tie `o` inherits with probability `p < 1`. -/
import SR06ZN
import SR06U
import SR06RV

open Finset Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SR06

open Real SR03 SR04 SR05
open SR01 hiding stk
open Set (Icc)

variable {γ : ℝ}

/-- The payoff of `o` after beating `u` only: `o` inherits when he is the poorer (`w`) or the richer (`¬ w`) of the two leaves; at equal armies with probability `p`. -/
def Q1T (γ p : ℝ) (w : Bool) (L U Q R z v : ℝ) : Prop :=
  ((bif w then U + z < R else R < U + z) → |v - WH γ (R, R, Q, 0) / 4| ≤ L * |U + z - R|) ∧ ((bif w then R < U + z else U + z < R) → |v - WN γ (R, R, Q, 0) / 4| ≤ L * |U + z - R|) ∧
    (U + z = R → v = (p * WH γ (R, R, Q, 0) + (1 - p) * WN γ (R, R, Q, 0)) / 4)

section
variable (h0 : 0 < γ) (h1 : γ < 1)
include h0 h1

theorem vl_le {U S z y a b c a' b' c' : ℝ} (hU : 0 < U) (hS : 0 < S) (hz : 0 ≤ z) (hy : 0 ≤ y) (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') : vl γ U S z y a b c ≤ vl γ U S z y a' b' c' := by
  have w1 := win_nonneg (γ := γ) hz hU.le; have w2 := win_le_one (γ := γ) hz hU
  have w3 := win_nonneg (γ := γ) hy hS.le; have w4 := win_le_one (γ := γ) hy hS
  unfold vl
  have a1 := mul_le_mul_of_nonneg_left ha (mul_nonneg w1 (by linarith : 0 ≤ 1 - win (tullock γ) y S))
  have a2 := mul_le_mul_of_nonneg_left hb (mul_nonneg (by linarith : 0 ≤ 1 - win (tullock γ) z U) w3)
  have a3 := mul_le_mul_of_nonneg_left hc (mul_nonneg w1 w3)
  linarith

theorem vl_lt {U S z y a b c a' b' c' : ℝ} (hU : 0 < U) (hS : 0 < S) (hz : 0 < z) (hy : 0 ≤ y) (ha : a < a') (hb : b ≤ b') (hc : c ≤ c') : vl γ U S z y a b c < vl γ U S z y a' b' c' := by
  refine lt_of_le_of_lt (vl_le h0 h1 hU hS hz.le hy le_rfl hb hc) ?_
  have zg := rpow_pos_of_pos hz γ; have ug := rpow_pos_of_pos hU γ; have sg := rpow_pos_of_pos hS γ; have yg := rpow_nonneg hy γ
  have w1 : 0 < win (tullock γ) z U := by unfold win; simp only [tullock_app]; positivity
  have w4 : win (tullock γ) y S < 1 := by unfold win; simp only [tullock_app]; rw [div_lt_one (by linarith)]; linarith
  unfold vl
  have a1 := mul_lt_mul_of_pos_left ha (mul_pos w1 (by linarith : 0 < 1 - win (tullock γ) y S))
  linarith

set_option maxHeartbeats 1000000 in
/-- The conditions of `fork_none` from those of `Win`. -/
theorem win_TT {p : ℝ} (hp : p < 1) {L P Q0 F μ δ U S Q R A' C' V : ℝ} (hL : 0 < L) (v0 : 0 ≤ V) (hF : ∀ t ∈ Icc (0:ℝ) 1, P * t ^ γ + Q0 * (1 - t) ^ γ + μ ≤ F)
    (W : Win γ true L P Q0 F μ δ S U (δ - (R - U)) (WM γ (R, R, Q, 0) / 4) (WH γ (R, R, Q, 0) / 4) A' C' V) (hA : WM γ (R, R, Q, 0) / 4 + L * δ ≤ A') (hC : WN γ (R, R, Q, 0) / 4 + L * δ ≤ C') :
    let T := vl γ S U (δ - (R - U)) (δ - (δ - (R - U))) (WM γ (R, R, Q, 0) / 4) (WH γ (R, R, Q, 0) / 4) V
    δ < T ∧ win (tullock γ) δ S < T ∧ win (tullock γ) δ U * win (tullock γ) (U + δ) S < T ∧
    (∀ z v1 v2 v3, 0 ≤ z → z ≤ δ → v3 ≤ V → Q1T γ p true L U Q R z v1 → Q2 γ L U Q R z v2 → vl γ U S z (δ - z) v1 v2 v3 < T) ∧ (∀ v1, Q1T γ p true L U Q R δ v1 → win (tullock γ) δ U * v1 < T) ∧
    (∀ t < T, ∃ z, 0 < z ∧ z < δ ∧ ∀ v1 v2, Q1T γ p true L U Q R z v1 → Q2 γ L U Q R z v2 → t ≤ vl γ U S z (δ - z) v1 v2 V) := by
  intro T
  have hTdef : T = vl γ S U (δ - (R - U)) (δ - (δ - (R - U))) (WM γ (R, R, Q, 0) / 4) (WH γ (R, R, Q, 0) / 4) V := rfl
  have N := Win.none h0 h1 hL.le v0 hF W
  obtain ⟨d0, S0, U0, x0, x1, a0, c0, a1, c1, -, -, o1, o2, o3⟩ := W
  have lt : WN γ (R, R, Q, 0) < WH γ (R, R, Q, 0) := by
    by_contra hh; push Not at hh
    have d1 : 0 ≤ L * δ := by positivity
    have n1 := N (δ - (R - U)) A' C' V x0.le x1.le le_rfl (fun _ => ⟨le_rfl, le_rfl⟩) (fun h => absurd h (lt_irrefl _))
    have n2 := vl_le h0 h1 (a := WM γ (R, R, Q, 0) / 4) (a' := A') (b := WH γ (R, R, Q, 0) / 4) (b' := C') (c := V) (c' := V) S0 U0 x0.le (by linarith : 0 ≤ δ - (δ - (R - U))) (by linarith) (by linarith) le_rfl
    linarith
  have k4 : ∀ z v1 v2 v3, 0 ≤ z → z ≤ δ → v3 ≤ V → Q1T γ p true L U Q R z v1 → (Q2 γ L U Q R z v2 ∨ v2 = 0) → vl γ U S z (δ - z) v1 v2 v3 < T := by
    intro z v1 v2 v3 z0 z1 e3 q1 q2
    have q1a : U + z < R → |v1 - WH γ (R, R, Q, 0) / 4| ≤ L * |U + z - R| := q1.1
    have q1b : R < U + z → |v1 - WN γ (R, R, Q, 0) / 4| ≤ L * |U + z - R| := q1.2.1
    rcases eq_or_ne (U + z) R with et | et
    · have ez : z = R - U := by linarith
      have zp : 0 < z := by linarith
      have M := vl_lt h0 h1 (a := v1) (a' := WH γ (R, R, Q, 0) / 4) (b := v2) (b' := WM γ (R, R, Q, 0) / 4) (c := v3) (c' := V) U0 S0 zp (by linarith : 0 ≤ δ - z) (by rw [q1.2.2 et]; have := mul_pos (by linarith : 0 < 1 - p) (sub_pos.2 lt); linarith)
        (by rcases q2 with q2 | rfl
            · have := (abs_le.1 q2).2; rw [et, sub_self, abs_zero, mul_zero] at this; linarith
            · exact a0.le) e3
      rw [vl_symm (v1 := WH γ (R, R, Q, 0) / 4)] at M
      rw [show T = vl γ S U (δ - z) z (WM γ (R, R, Q, 0) / 4) (WH γ (R, R, Q, 0) / 4) V by rw [ez, hTdef]; congr 1; ring]
      exact M
    rw [vl_symm]
    have := N (δ - z) v2 v1 v3 (by linarith) (by linarith) e3 (fun h => ?_) (fun h => ?_)
    · rwa [sub_sub_cancel] at this
    · have hz : R < U + z := lt_of_le_of_ne (by linarith) (Ne.symm et)
      have e := q1b hz
      have b : L * |U + z - R| ≤ L * δ := mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (by linarith)]; linarith) hL.le
      refine ⟨?_, by have := (abs_le.1 e).2; linarith⟩
      rcases q2 with q2 | rfl
      · have := (abs_le.1 q2).2; linarith
      · exact a1.le
    · have hz : U + z < R := by linarith
      have e := q1a hz
      have b : L * |U + z - R| = L * (δ - z - (δ - (R - U))) := by rw [abs_of_neg (by linarith)]; ring
      rw [b] at e
      refine ⟨?_, by have := (abs_le.1 e).2; linarith⟩
      rcases q2 with q2 | rfl
      · have q2 : |v2 - WM γ (R, R, Q, 0) / 4| ≤ L * |U + z - R| := q2
        rw [b] at q2
        have := (abs_le.1 q2).2; linarith
      · have := mul_nonneg hL.le (by linarith : 0 ≤ δ - z - (δ - (R - U))); linarith
  refine ⟨o1, o2, o3, fun z v1 v2 v3 z0 z1 e3 q1 q2 => k4 z v1 v2 v3 z0 z1 e3 q1 (Or.inl q2), fun v1 q1 => ?_, fun t ht => ?_⟩
  · have := k4 δ v1 0 0 d0.le le_rfl v0 q1 (Or.inr rfl)
    have e : vl γ U S δ (δ - δ) v1 0 0 = win (tullock γ) δ U * v1 := by
      unfold vl; rw [sub_self, SR06.win_zero_left h0]; ring
    rwa [e] at this
  · obtain ⟨ζ, hζ, Z⟩ := near_best h0 h1 S0 U0 x0 x1 ht
    set e := min (ζ / 2) (ζ / (L + 1)) with he
    have e0 : 0 < e := by positivity
    have e1 : e ≤ ζ / 2 := min_le_left _ _
    have e2 : e * (L + 1) ≤ ζ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    obtain ⟨b1, b2⟩ := Z (δ - (R - U) + e) (by linarith) (by linarith)
    refine ⟨δ - (δ - (R - U) + e), by linarith, by linarith, fun v1 v2 q1 q2 => ?_⟩
    have hz : U + (δ - (δ - (R - U) + e)) < R := by linarith
    have q1 : |v1 - WH γ (R, R, Q, 0) / 4| ≤ L * |U + (δ - (δ - (R - U) + e)) - R| := q1.1 hz
    have q2 : |v2 - WM γ (R, R, Q, 0) / 4| ≤ L * |U + (δ - (δ - (R - U) + e)) - R| := q2
    have b : L * |U + (δ - (δ - (R - U) + e)) - R| ≤ ζ := by
      rw [show U + (δ - (δ - (R - U) + e)) - R = -e by ring, abs_neg, abs_of_pos e0]; linarith
    rw [vl_symm, sub_sub_cancel]
    exact (b2 v2 v1 V (by have := (abs_le.1 q2).1; linarith) (by have := (abs_le.1 q1).1; linarith) le_rfl).le

set_option maxHeartbeats 1000000 in
/-- The conditions of `fork_none` from those of `Win`. -/
theorem rich_TT {p : ℝ} (hp : p < 1) {L P Q0 F μ δ U S Q R A' C' V : ℝ} (hL : 0 < L) (v0 : 0 ≤ V) (hF : ∀ t ∈ Icc (0:ℝ) 1, P * t ^ γ + Q0 * (1 - t) ^ γ + μ ≤ F)
    (W : Win γ false L P Q0 F μ δ U S (R - U) (WH γ (R, R, Q, 0) / 4) (WM γ (R, R, Q, 0) / 4) A' C' V) (hA : WN γ (R, R, Q, 0) / 4 + L * δ ≤ A') (hC : WM γ (R, R, Q, 0) / 4 + L * δ ≤ C') :
    let T := vl γ U S (R - U) (δ - (R - U)) (WH γ (R, R, Q, 0) / 4) (WM γ (R, R, Q, 0) / 4) V
    δ < T ∧ win (tullock γ) δ S < T ∧ win (tullock γ) δ U * win (tullock γ) (U + δ) S < T ∧
    (∀ z v1 v2 v3, 0 ≤ z → z ≤ δ → v3 ≤ V → Q1T γ p false L U Q R z v1 → Q2 γ L U Q R z v2 → vl γ U S z (δ - z) v1 v2 v3 < T) ∧ (∀ v1, Q1T γ p false L U Q R δ v1 → win (tullock γ) δ U * v1 < T) ∧
    (∀ t < T, ∃ z, 0 < z ∧ z < δ ∧ ∀ v1 v2, Q1T γ p false L U Q R z v1 → Q2 γ L U Q R z v2 → t ≤ vl γ U S z (δ - z) v1 v2 V) := by
  intro T
  have hTdef : T = vl γ U S (R - U) (δ - (R - U)) (WH γ (R, R, Q, 0) / 4) (WM γ (R, R, Q, 0) / 4) V := rfl
  have N := Win.none h0 h1 hL.le v0 hF W
  obtain ⟨d0, U0, S0, x0, x1, a0, c0, a1, c1, -, -, o1, o2, o3⟩ := W
  have lt : WN γ (R, R, Q, 0) < WH γ (R, R, Q, 0) := by
    by_contra hh; push Not at hh
    have d1 : 0 ≤ L * δ := by positivity
    have n1 := N (R - U) A' C' V x0.le x1.le le_rfl (fun _ => ⟨le_rfl, le_rfl⟩) (fun h => absurd h (lt_irrefl _))
    have n2 := vl_le h0 h1 (a := WH γ (R, R, Q, 0) / 4) (a' := A') (b := WM γ (R, R, Q, 0) / 4) (b' := C') (c := V) (c' := V) U0 S0 x0.le (by linarith : 0 ≤ δ - (R - U)) (by linarith) (by linarith) le_rfl
    linarith
  have k4 : ∀ z v1 v2 v3, 0 ≤ z → z ≤ δ → v3 ≤ V → Q1T γ p false L U Q R z v1 → (Q2 γ L U Q R z v2 ∨ v2 = 0) → vl γ U S z (δ - z) v1 v2 v3 < T := by
    intro z v1 v2 v3 z0 z1 e3 q1 q2
    have q1a : R < U + z → |v1 - WH γ (R, R, Q, 0) / 4| ≤ L * |U + z - R| := q1.1
    have q1b : U + z < R → |v1 - WN γ (R, R, Q, 0) / 4| ≤ L * |U + z - R| := q1.2.1
    rcases eq_or_ne (U + z) R with et | et
    · have ez : z = R - U := by linarith
      have zp : 0 < z := by linarith
      have M := vl_lt h0 h1 (a := v1) (a' := WH γ (R, R, Q, 0) / 4) (b := v2) (b' := WM γ (R, R, Q, 0) / 4) (c := v3) (c' := V) U0 S0 zp (by linarith : 0 ≤ δ - z) (by rw [q1.2.2 et]; have := mul_pos (by linarith : 0 < 1 - p) (sub_pos.2 lt); linarith)
        (by rcases q2 with q2 | rfl
            · have := (abs_le.1 q2).2; rw [et, sub_self, abs_zero, mul_zero] at this; linarith
            · exact c0.le) e3
      rw [show T = vl γ U S z (δ - z) (WH γ (R, R, Q, 0) / 4) (WM γ (R, R, Q, 0) / 4) V by rw [ez, hTdef]]
      exact M
    refine N z v1 v2 v3 z0 z1 e3 (fun h => ?_) (fun h => ?_)
    · have hz : U + z < R := lt_of_le_of_ne (by linarith) et
      have e := q1b hz
      have b : L * |U + z - R| ≤ L * δ := mul_le_mul_of_nonneg_left (by rw [abs_of_nonpos (by linarith)]; linarith) hL.le
      refine ⟨by have := (abs_le.1 e).2; linarith, ?_⟩
      rcases q2 with q2 | rfl
      · have := (abs_le.1 q2).2; linarith
      · exact c1.le
    · have hz : R < U + z := by linarith
      have e := q1a hz
      have b : L * |U + z - R| = L * (z - (R - U)) := by rw [abs_of_pos (by linarith)]; ring
      rw [b] at e
      refine ⟨by have := (abs_le.1 e).2; linarith, ?_⟩
      rcases q2 with q2 | rfl
      · have q2 : |v2 - WM γ (R, R, Q, 0) / 4| ≤ L * |U + z - R| := q2
        rw [b] at q2
        have := (abs_le.1 q2).2; linarith
      · have := mul_nonneg hL.le (by linarith : 0 ≤ z - (R - U)); linarith
  refine ⟨o1, o2, o3, fun z v1 v2 v3 z0 z1 e3 q1 q2 => k4 z v1 v2 v3 z0 z1 e3 q1 (Or.inl q2), fun v1 q1 => ?_, fun t ht => ?_⟩
  · have := k4 δ v1 0 0 d0.le le_rfl v0 q1 (Or.inr rfl)
    have e : vl γ U S δ (δ - δ) v1 0 0 = win (tullock γ) δ U * v1 := by
      unfold vl; rw [sub_self, SR06.win_zero_left h0]; ring
    rwa [e] at this
  · obtain ⟨ζ, hζ, Z⟩ := near_best h0 h1 U0 S0 x0 x1 ht
    set e := min (ζ / 2) (ζ / (L + 1)) with he
    have e0 : 0 < e := by positivity
    have e1 : e ≤ ζ / 2 := min_le_left _ _
    have e2 : e * (L + 1) ≤ ζ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    obtain ⟨b1, b2⟩ := Z (R - U + e) (by linarith) (by linarith)
    refine ⟨R - U + e, by linarith, by linarith, fun v1 v2 q1 q2 => ?_⟩
    have q1 : |v1 - WH γ (R, R, Q, 0) / 4| ≤ L * |U + (R - U + e) - R| := q1.1 (by simp only [cond_false]; linarith)
    have q2 : |v2 - WM γ (R, R, Q, 0) / 4| ≤ L * |U + (R - U + e) - R| := q2
    have b : L * |U + (R - U + e) - R| ≤ ζ := by
      rw [show U + (R - U + e) - R = e by ring, abs_of_pos e0]; linarith
    exact (b2 v1 v2 V (by have := (abs_le.1 q1).1; linarith) (by have := (abs_le.1 q2).1; linarith) le_rfl).le

end

end SR06
