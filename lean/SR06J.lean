/- SR06J: two leaves with different armies near `ε`: a plan that loses little divides the army into two nearly equal halves. -/
import SR06JA

open Finset

set_option linter.unusedSectionVars false

namespace SR06

open Real SR03 SR04 SR05
open SR01 hiding stk
open Set (Icc)

variable {γ B C X Y Z ε : ℝ}

section
variable (h0 : 0 < γ) (h1 : γ < 1)
include h0 h1

set_option maxHeartbeats 1000000 in
/-- **Plans that lose little are near two halves.** -/
theorem centre_near2 {r : ℝ} (hr : 0 < r) : ∃ η0 > 0, ∀ ε : ℝ, 0 < ε → ε < η0 → ∃ ξ > 0, ∀ ε1 ε2 I X : ℝ, |ε1 - ε| < ξ → |ε2 - ε| < ξ → 0 < I → I < η0 → |I ^ γ / ε ^ γ - b0 γ| < η0 →
    ∀ {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c : Config V} {i j k m : V}
    {K : Config V → Finset V → Set (V → ℝ)} {a : Attack V} {l : List (Attack V)} {A : V → ℝ}, Sys M K → Full K → Nice M → M.f = tullock γ → Good c → total c = 1 →
    Fan M c j i k m X I ε1 ε2 → ValidPlan M j c (a :: l) → A ∈ Phi M (fun c' => K c' ∅) j (a :: l) c → 1 - A j < (2 * kk γ + η0) * ε ^ γ →
    |ε1 + stk a k - 1 / 2| < r ∧ |ε2 + stk a m - 1 / 2| < r ∧ |I / (I + stk a i) - 1| < r := by
  obtain ⟨η1, hη1, H1⟩ := near_base h0 h1 hr
  have k0 := kk_pos (γ := γ); have k1 := kk_lt h1; have k2 := kk_half h0
  have bp := b0_pos h0 h1
  have b1 : b0 γ ≤ 1 := by have q := sq_nonneg (Ph γ cc); unfold b0; linarith
  set d := min (b0 γ) (1 - kk γ) / 16 with hd
  have d0 : 0 < d := by have : 0 < min (b0 γ) (1 - kk γ) := lt_min bp (by linarith)
                        positivity
  have db : 16 * d ≤ b0 γ := by have := min_le_left (b0 γ) (1 - kk γ); linarith
  have dk : 16 * d ≤ 1 - kk γ := by have := min_le_right (b0 γ) (1 - kk γ); linarith
  obtain ⟨r2, hr2, H2⟩ := cut_low h0 h1 (β := b0 γ / 4) (by positivity) d0
  obtain ⟨r3, hr3, H3⟩ := dust_Al h0 h1 (β := b0 γ / 4) (by positivity)
  obtain ⟨r4, hr4, H4⟩ := dust_small h0 h1 (d := d / 4) (by positivity)
  set η := min (min η1 d) (min r2 (min r3 (min r4 (1 / 8)))) with hη
  have n1 : η ≤ η1 := (min_le_left _ _).trans (min_le_left _ _)
  have n2 : η ≤ d := (min_le_left _ _).trans (min_le_right _ _)
  have n3 : η ≤ r2 := (min_le_right _ _).trans (min_le_left _ _)
  have n4 : η ≤ r3 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have n5 : η ≤ r4 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have n6 : η ≤ 1 / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have η0 : 0 < η := by positivity
  have ηs : η ≤ 1 / 8 := n6
  refine ⟨η / 2, by positivity, fun ε' hε' hεr' => ?_⟩
  have e0' := rpow_pos_of_pos hε' γ
  set δ := η * ε' ^ γ / 64 with hδ
  have δ0 : 0 < δ := by positivity
  obtain ⟨ξ1, hξ1, U⟩ := ph_unif h0 h1 δ0
  -- the powers near `ε'`
  obtain ⟨ξ2, hξ2, U2⟩ := Metric.continuousAt_iff.1 (Real.continuousAt_rpow_const ε' γ (Or.inl hε'.ne')) (η * ε' ^ γ / 64) (by positivity)
  refine ⟨min (min (ε' / 2) ξ2) (ξ1 * ε' / 8), by positivity, fun ε1 ε2 I X hε1 hε2 hI hIr hx' V _ _ M c i j k m K a l A H F hM hf hc hT h hl hA hlo' => ?_⟩
  have o1 := (min_le_left (min (ε' / 2) ξ2) (ξ1 * ε' / 8)).trans (min_le_left _ _); have o2 := (min_le_left (min (ε' / 2) ξ2) (ξ1 * ε' / 8)).trans (min_le_right _ _)
  have o3 := min_le_right (min (ε' / 2) ξ2) (ξ1 * ε' / 8)
  have pw : ∀ {t : ℝ}, |t - ε'| < min (min (ε' / 2) ξ2) (ξ1 * ε' / 8) → |t ^ γ - ε' ^ γ| < η * ε' ^ γ / 64 := fun {t} ht => U2 (by rw [Real.dist_eq]; linarith)
  obtain ⟨g1, g2⟩ := abs_lt.1 (pw hε1); obtain ⟨g3, g4⟩ := abs_lt.1 (pw hε2)
  obtain ⟨f1, f2⟩ := abs_lt.1 hε1; obtain ⟨f3, f4⟩ := abs_lt.1 hε2
  -- the smaller of the two leaves
  obtain ⟨ε, hε, hh1, hh2, hh3, hh4, hh5⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε1 ∧ ε ≤ ε2 ∧ |ε - ε'| < min (min (ε' / 2) ξ2) (ξ1 * ε' / 8) ∧ ε1 - ε < ξ1 * ε' / 4 ∧ ε2 - ε < ξ1 * ε' / 4 := by
    rcases le_total ε1 ε2 with h | h
    · exact ⟨ε1, by linarith, le_rfl, h, hε1, by rw [sub_self]; positivity, by linarith⟩
    · exact ⟨ε2, by linarith, h, le_rfl, hε2, by linarith, by rw [sub_self]; positivity⟩
  obtain ⟨g5, g6⟩ := abs_lt.1 (pw hh3); obtain ⟨f5, f6⟩ := abs_lt.1 hh3
  have hε1' : 0 < ε1 := by linarith
  have hε2' : 0 < ε2 := by linarith
  have e0 := rpow_pos_of_pos hε γ
  have e1 := rpow_pos_of_pos hε1' γ
  have e2 := rpow_pos_of_pos hε2' γ
  have i0 := rpow_pos_of_pos hI γ
  have ee1 : ε ^ γ ≤ ε1 ^ γ := rpow_le_rpow hε.le hh1 h0.le
  have ee2 : ε ^ γ ≤ ε2 ^ γ := rpow_le_rpow hε.le hh2 h0.le
  have hεr : ε < η := by linarith
  have k3 : (2 * kk γ + η) ≤ 3 := by linarith
  have hlo : 1 - A j + 4 * δ < (2 * kk γ + η) * ε ^ γ := by
    have a1 : (2 * kk γ + η) * (ε' ^ γ - ε ^ γ) ≤ 3 * (η * ε' ^ γ / 64) :=
      (mul_le_mul_of_nonneg_left (by linarith : ε' ^ γ - ε ^ γ ≤ η * ε' ^ γ / 64) (by linarith)).trans (mul_le_mul_of_nonneg_right k3 (by positivity))
    have a2 : (2 * kk γ + η) * ε' ^ γ = (2 * kk γ + η / 2) * ε' ^ γ + η / 2 * ε' ^ γ := by ring
    have a3 : 0 < η * ε' ^ γ := by positivity
    rw [hδ]
    linarith
  have hx : |I ^ γ / ε ^ γ - b0 γ| < η := by
    obtain ⟨y1, y2⟩ := abs_lt.1 hx'
    have y1 : (b0 γ - η / 2) * ε' ^ γ < I ^ γ := (lt_div_iff₀ e0').1 (by linarith)
    have y2 : I ^ γ < (b0 γ + η / 2) * ε' ^ γ := (div_lt_iff₀ e0').1 (by linarith)
    have a3 : 0 < η * ε' ^ γ := by positivity
    have : (b0 γ - η) * ε ^ γ < I ^ γ := by
      have : (b0 γ - η) * ε ^ γ ≤ (b0 γ - η) * (ε' ^ γ + η * ε' ^ γ / 64) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have : (b0 γ - η) * (η * ε' ^ γ / 64) ≤ 1 * (η * ε' ^ γ / 64) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have : I ^ γ < (b0 γ + η) * ε ^ γ := by
      have : (b0 γ + η) * (ε' ^ γ - η * ε' ^ γ / 64) ≤ (b0 γ + η) * ε ^ γ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have : (b0 γ + η) * (η * ε' ^ γ / 64) ≤ 2 * (η * ε' ^ γ / 64) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    rw [abs_lt]
    exact ⟨by rw [lt_sub_iff_add_lt, lt_div_iff₀ e0]; linarith, by rw [sub_lt_iff_lt_add, div_lt_iff₀ e0]; linarith⟩
  have hIr : I < η := by linarith
  obtain ⟨x1, x2⟩ := abs_lt.1 hx
  have x1 : (b0 γ - η) * ε ^ γ < I ^ γ := (lt_div_iff₀ e0).1 (by linarith)
  have x2 : I ^ γ < (b0 γ + η) * ε ^ γ := (div_lt_iff₀ e0).1 (by linarith)
  have hv := hl.1
  have t1 : X + I + ε1 + ε2 = 1 := by rw [← hT]; exact (h.sumR hc).symm
  have zi := stk_nonneg hv i; have zk := stk_nonneg hv k; have zm := stk_nonneg hv m
  have sum := stk_sum hv (h.targets hv)
  rw [sum_insert (by simp [h.ik, h.im]), sum_pair h.km, h.rj] at sum
  have ed := (H4 ε hε (by linarith)).1; have id := (H4 I hI (by linarith)).1; have ed1 := (H4 ε1 hε1' (by linarith)).1; have ed2 := (H4 ε2 hε2' (by linarith)).1
  have gd : ∀ {W}, W ⊆ a.targets → Good (after M c j a W) := fun hW => hc.after hM.heir hv hW
  have tt : ∀ {W}, W ⊆ a.targets → total (after M c j a W) = 1 := fun hW => by rw [← hT]; exact total_after hv hW
  obtain ⟨w1, w2, w3, q1, q2, q3, e⟩ := fanG H hM hc hT h hl hA
  have R1 := h.mid_one hv (i := i)
  have R2 := h.swap.mid_one hv
  have R3 := h.swap'.swap.mid_one hv
  rw [hf] at e
  have z0 : ∀ {t R}, t ∉ a.targets → win (tullock γ) (stk a t) R = 0 := fun {t R} ht => by rw [← hf]; exact win_zero hM ht
  have s0 : ∀ {t}, t ∉ a.targets → stk a t = 0 := fun ht => by rw [stk, ite_eq_right ht]
  -- both leaves and the third neighbour are of the same order
  have ηe : η * ε' ^ γ ≤ 1 / 8 * ε' ^ γ := mul_le_mul_of_nonneg_right ηs e0'.le
  have ηe2 : η * ε ^ γ ≤ b0 γ / 16 * ε ^ γ := mul_le_mul_of_nonneg_right (by linarith) e0.le
  have be0 : b0 γ * ε ^ γ ≤ 1 * ε ^ γ := mul_le_mul_of_nonneg_right b1 e0.le
  have bei : b0 γ * I ^ γ ≤ 1 * I ^ γ := mul_le_mul_of_nonneg_right b1 i0.le
  have be00 : 0 < b0 γ * ε ^ γ := mul_pos bp e0
  have u1 : ε1 ^ γ ≤ 2 * ε ^ γ := by linarith only [ηe, g2, g5, e0']
  have u2 : ε2 ^ γ ≤ 2 * ε ^ γ := by linarith only [ηe, g4, g5, e0']
  have bw : ∀ {p q : ℝ}, 0 < p → 0 < q → q ≤ 3 * p → b0 γ / 4 * (p + q) ≤ p := fun {p q} a b h => by
    have := mul_le_mul_of_nonneg_right b1 (by linarith : 0 ≤ p + q); linarith
  have be1 : b0 γ / 4 * (ε1 ^ γ + ε2 ^ γ) ≤ ε1 ^ γ := bw e1 e2 (by linarith)
  have be2 : b0 γ / 4 * (ε1 ^ γ + ε2 ^ γ) ≤ ε2 ^ γ := by rw [add_comm (ε1 ^ γ)]; exact bw e2 e1 (by linarith)
  have iw : ∀ {t : ℝ}, ε ^ γ ≤ t → t ≤ 2 * ε ^ γ → b0 γ / 4 * (I ^ γ + t) ≤ I ^ γ ∧ b0 γ / 4 * (I ^ γ + t) ≤ t := fun {t} a b => by
    have c2 := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ b0 γ / 4)
    have c3 := mul_le_mul_of_nonneg_right b1 (e0.le.trans a)
    constructor
    · linarith only [c2, bei, x1, ηe2, be00, i0]
    · linarith only [c3, bei, x2, ηe2, be0, a, e0]
  obtain ⟨bi1, bi2⟩ := iw ee2 u2
  obtain ⟨bi3, bi4⟩ := iw ee1 u1
  by_cases si : a.targets = {i}
  · -- all against the third neighbour
    exfalso
    have hi : i ∈ a.targets := by rw [si]; simp
    have nk : k ∉ a.targets := by rw [si, mem_singleton]; exact h.ik.symm
    have nm : m ∉ a.targets := by rw [si, mem_singleton]; exact h.im.symm
    have ek := s0 nk; have em := s0 nm
    have hw : w1 ≤ 1 - cut γ ε1 ε2 (us γ ε1 ε2) := by
      rcases q1 hi with ⟨n, -⟩ | ⟨-, v, hv', e'⟩
      · exact absurd si n
      · rw [e']
        have R := H3 ε1 ε2 hε1' (by linarith) hε2' (by linarith) be1 be2
        rw [← hf] at R
        refine (row_exact H hM (gd (singleton_subset_iff.2 hi)) ((R1 hi).cong (X' := 1 - ε1 - ε2) (by linarith) (by linarith) (by linarith)) R (l := l) ?_ hv').1
        have := hl.2.2; rwa [si] at this
    have cl := H2 ε1 ε2 hε1' (by linarith) hε2' (by linarith) be1 be2
    have cu := (us_min h0 h1 hε1' hε2' (by linarith) (u := 1 / 2) (by linarith) (by linarith)).trans (cut_mid h0 h1 hε1' hε2' (by linarith) (by linarith))
    have cd : cut γ ε1 ε2 (us γ ε1 ε2) ≤ d := cu.trans (by
      have := mul_le_mul_of_nonneg_right k1.le (by linarith : 0 ≤ ε1 ^ γ + ε2 ^ γ); linarith only [this, ed1, ed2, d0])
    have cl' : kk γ * (1 - d) * (ε ^ γ + ε ^ γ) ≤ cut γ ε1 ε2 (us γ ε1 ε2) := le_trans (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg k0.le (by linarith))) cl
    rw [z0 nk, z0 nm] at e
    have hs : stk a i = X := by linarith
    have wl := win_dust h0 h1 (d := d) (by linarith) hI (by linarith : 0 < X) (by linarith) (by linarith)
    have wf : win (tullock γ) X I = 1 - win (tullock γ) I X := win_flip γ (by linarith) hI
    have wn : win (tullock γ) I X ≤ 1 := win_le_one hI.le (by linarith)
    rw [hs, wf] at e
    have := single_i' d0 db b1 k1 k0 n2 e0 i0 x1 wl wn cl' cd (L := 1 - A j) (by
      have := mul_le_mul_of_nonneg_left (by linarith : cut γ ε1 ε2 (us γ ε1 ε2) ≤ 1 - w1) (by linarith : 0 ≤ 1 - win (tullock γ) I X)
      have : 1 - A j = win (tullock γ) I X + (1 - win (tullock γ) I X) * (1 - w1) := by rw [e]; unfold G3; ring
      linarith)
    linarith
  have side : ∀ {k m : V} {ε1 ε2 : ℝ} (_ : 0 < ε1) (_ : 0 < ε2) (_ : ε ^ γ ≤ ε1 ^ γ) (_ : ε ^ γ ≤ ε2 ^ γ) (_ : ε1 < η) (_ : ε2 < η) (_ : b0 γ / 4 * (I ^ γ + ε2 ^ γ) ≤ I ^ γ) (_ : b0 γ / 4 * (I ^ γ + ε2 ^ γ) ≤ ε2 ^ γ)
      (h : Fan M c j i k m X I ε1 ε2) (w2 : ℝ), (k ∈ a.targets → After1 M K c j a l k w2) → a.targets = {k} →
      A j = win (tullock γ) (stk a k) ε1 * w2 → False := by
    intro k m ε1 ε2 hε1' hε2' ee1 ee2 q1 q2' be bi h w2 q2 sk e
    have t1 : X + I + ε1 + ε2 = 1 := by rw [← hT]; exact (h.sumR hc).symm
    have hk : k ∈ a.targets := by rw [sk]; simp
    have ni : i ∉ a.targets := by rw [sk, mem_singleton]; exact h.ik
    have nm : m ∉ a.targets := by rw [sk, mem_singleton]; exact h.km.symm
    have ei := s0 ni; have em := s0 nm
    have sum := stk_sum hv (h.targets hv)
    rw [sum_insert (by simp [h.ik, h.im]), sum_pair h.km, h.rj] at sum
    have hs : stk a k = X := by linarith
    have hw : w2 ≤ 1 - cut γ I ε2 (us γ I ε2) := by
      rcases q2 hk with ⟨n, -⟩ | ⟨-, v, hv', e'⟩
      · exact absurd sk n
      · rw [e']
        have R := H3 I ε2 hI (by linarith) hε2' (by linarith) be bi
        rw [← hf] at R
        refine (row_exact H hM (gd (singleton_subset_iff.2 hk)) ((h.swap.mid_one hv hk).cong (X' := 1 - I - ε2) (by linarith) (by linarith) (by linarith)) R (l := l) ?_ hv').1
        have := hl.2.2; rwa [sk] at this
    have cl := H2 I ε2 hI (by linarith) hε2' (by linarith) be bi
    have cu := (us_min h0 h1 hI hε2' (by linarith) (u := 1 / 2) (by linarith) (by linarith)).trans (cut_mid h0 h1 hI hε2' (by linarith) (by linarith))
    have ed2 := (H4 ε2 hε2' (by linarith)).1; have ed1 := (H4 ε1 hε1' (by linarith)).1
    have e2 := rpow_pos_of_pos hε2' γ
    have cd : cut γ I ε2 (us γ I ε2) ≤ d := cu.trans (by
      have := mul_le_mul_of_nonneg_right k1.le (by linarith : 0 ≤ I ^ γ + ε2 ^ γ); linarith only [this, id, ed2, d0])
    have cl' : kk γ * (1 - d) * (I ^ γ + ε ^ γ) ≤ cut γ I ε2 (us γ I ε2) := le_trans (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg k0.le (by linarith))) cl
    have wl := win_dust h0 h1 (d := d) (by linarith) hε1' (by linarith : 0 < X) (by linarith) (by linarith)
    have wl' : ε ^ γ * (1 - d) ≤ win (tullock γ) ε1 X := le_trans (mul_le_mul_of_nonneg_right ee1 (by linarith)) wl
    have wf : win (tullock γ) X ε1 = 1 - win (tullock γ) ε1 X := win_flip γ (by linarith) hε1'
    have wn : win (tullock γ) ε1 X ≤ 1 := win_le_one hε1'.le (by linarith)
    rw [hs, wf] at e
    have := single_k' k0 d0 dk n2 e0 i0 wl' wn cl' cd (L := 1 - A j) (by
      have := mul_le_mul_of_nonneg_left (by linarith : cut γ I ε2 (us γ I ε2) ≤ 1 - w2) (by linarith : 0 ≤ 1 - win (tullock γ) ε1 X)
      have : 1 - A j = win (tullock γ) ε1 X + (1 - win (tullock γ) ε1 X) * (1 - w2) := by rw [e]; ring
      linarith)
    linarith
  by_cases sk : a.targets = {k}
  · refine (side hε1' hε2' ee1 ee2 (by linarith) (by linarith) bi1 bi2 h w2 q2 sk ?_).elim
    have ni : i ∉ a.targets := by rw [sk, mem_singleton]; exact h.ik
    have nm : m ∉ a.targets := by rw [sk, mem_singleton]; exact h.km.symm
    rw [e, z0 ni, z0 nm]; unfold G3; ring
  by_cases sm : a.targets = {m}
  · refine (side hε2' hε1' ee2 ee1 (by linarith) (by linarith) bi3 bi4 h.swap' w3 q3 sm ?_).elim
    have ni : i ∉ a.targets := by rw [sm, mem_singleton]; exact h.im
    have nk : k ∉ a.targets := by rw [sm, mem_singleton]; exact h.km
    rw [e, z0 ni, z0 nk]; unfold G3; ring
  -- at least two fronts
  set Bk := ε1 + stk a k with hBk
  set Bm := ε2 + stk a m with hBm
  set C := I + stk a i with hC
  have Bk0 : 0 < Bk := by linarith
  have Bm0 : 0 < Bm := by linarith
  have C0 : 0 < C := by linarith
  have T1 : Bk + Bm + C = 1 := by linarith
  have low1 : ∃ u ∈ Icc Bk 1, ∃ u' ∈ Icc Bm 1, win (tullock γ) (stk a i) I * (low γ Bk Bm u + low γ Bm Bk u') ≤ win (tullock γ) (stk a i) I * (1 - w1) := by
    by_cases hi : i ∈ a.targets
    · rcases q1 hi with ⟨-, v, hv', e'⟩ | ⟨e', -⟩
      · obtain ⟨u, hu, u', hu', b⟩ := mid_low h0 h1 H F hM hf ((R1 hi).cong (X' := C) (Y' := Bk) (Z' := Bm) (by linarith) (by linarith) (by linarith)) (by linarith) (tt (singleton_subset_iff.2 hi)) hv'
        exact ⟨u, hu, u', hu', mul_le_mul_of_nonneg_left (by rw [e']; exact b) (win_nonneg zi hI.le)⟩
      · exact absurd e' si
    · exact ⟨1, ⟨by linarith, le_rfl⟩, 1, ⟨by linarith, le_rfl⟩, by rw [z0 hi]; simp⟩
  have low2 : ∃ u ∈ Icc C 1, ∃ u' ∈ Icc Bm 1, win (tullock γ) (stk a k) ε1 * (low γ C Bm u + low γ Bm C u') ≤ win (tullock γ) (stk a k) ε1 * (1 - w2) := by
    by_cases hi : k ∈ a.targets
    · rcases q2 hi with ⟨-, v, hv', e'⟩ | ⟨e', -⟩
      · obtain ⟨u, hu, u', hu', b⟩ := mid_low h0 h1 H F hM hf ((R2 hi).cong (X' := Bk) (Y' := C) (Z' := Bm) (by linarith) (by linarith) (by linarith)) (by linarith) (tt (singleton_subset_iff.2 hi)) hv'
        exact ⟨u, hu, u', hu', mul_le_mul_of_nonneg_left (by rw [e']; exact b) (win_nonneg zk hε1'.le)⟩
      · exact absurd e' sk
    · exact ⟨1, ⟨by linarith, le_rfl⟩, 1, ⟨by linarith, le_rfl⟩, by rw [z0 hi]; simp⟩
  have low3 : ∃ u ∈ Icc C 1, ∃ u' ∈ Icc Bk 1, win (tullock γ) (stk a m) ε2 * (low γ C Bk u + low γ Bk C u') ≤ win (tullock γ) (stk a m) ε2 * (1 - w3) := by
    by_cases hi : m ∈ a.targets
    · rcases q3 hi with ⟨-, v, hv', e'⟩ | ⟨e', -⟩
      · obtain ⟨u, hu, u', hu', b⟩ := mid_low h0 h1 H F hM hf ((R3 hi).cong (X' := Bm) (Y' := C) (Z' := Bk) (by linarith) (by linarith) (by linarith)) (by linarith) (tt (singleton_subset_iff.2 hi)) hv'
        exact ⟨u, hu, u', hu', mul_le_mul_of_nonneg_left (by rw [e']; exact b) (win_nonneg zm hε2'.le)⟩
      · exact absurd e' sm
    · exact ⟨1, ⟨by linarith, le_rfl⟩, 1, ⟨by linarith, le_rfl⟩, by rw [z0 hi]; simp⟩
  obtain ⟨u0, hu0, u2, hu2, l1⟩ := low1
  obtain ⟨u5, hu5, u3, hu3, l2⟩ := low2
  obtain ⟨u4, hu4, u1, hu1, l3⟩ := low3
  have pk : win (tullock γ) (stk a k) ε1 = 1 - ph γ (ε1 / Bk) := by
    rw [← lose_ph h0 h1 hε1' (by linarith : ε1 ≤ Bk), show Bk - ε1 = stk a k by linarith]; ring
  have pm : win (tullock γ) (stk a m) ε2 = 1 - ph γ (ε2 / Bm) := by
    rw [← lose_ph h0 h1 hε2' (by linarith : ε2 ≤ Bm), show Bm - ε2 = stk a m by linarith]; ring
  have pi : win (tullock γ) (stk a i) I = 1 - ph γ (I / C) := by
    rw [← lose_ph h0 h1 hI (by linarith : I ≤ C), show C - I = stk a i by linarith]; ring
  have md : ∀ {r B : ℝ}, 0 < r → r ≤ B → r / B ∈ Icc (0:ℝ) 1 := fun {r B} hr h => ⟨by have := hr.trans_le h; positivity, by rw [div_le_one (hr.trans_le h)]; exact h⟩
  have mk := md hε1' (by linarith : ε1 ≤ Bk); have mm := md hε2' (by linarith : ε2 ≤ Bm)
  have mk' := md hε (by linarith : ε ≤ Bk); have mm' := md hε (by linarith : ε ≤ Bm)
  have nk := ph_mem h0 h1 mk; have nm := ph_mem h0 h1 mm; have ni := ph_mem h0 h1 (md hI (by linarith : I ≤ C))
  have nk' := ph_mem h0 h1 mk'; have nm' := ph_mem h0 h1 mm'
  have cl1 : ∀ {t B : ℝ}, ε ≤ t → t ≤ B → t - ε < ξ1 * ε' / 4 → |ε / B - t / B| < ξ1 := fun {t B} a1 a2 a3 => by
    have B0 : 0 < B := by linarith
    rw [← sub_div, abs_div, abs_of_pos B0, div_lt_iff₀ B0, abs_sub_comm, abs_of_nonneg (by linarith)]
    have : ξ1 * (ε' / 2) ≤ ξ1 * B := mul_le_mul_of_nonneg_left (by linarith) hξ1.le
    have : 0 < ξ1 * ε' := by positivity
    linarith
  have dk1 := U _ mk' _ mk (cl1 hh1 (by linarith) hh4)
  have dm1 := U _ mm' _ mm (cl1 hh2 (by linarith) hh5)
  refine H1 ε I Bk Bm C u0 u1 u2 u3 u4 u5 hε (by linarith) hI (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hu0 hu1 hu2 hu3 hu4 hu5 ?_
  have B1' : Bk < 1 := by linarith
  have B2' : Bm < 1 := by linarith
  have B3' : C < 1 := by linarith
  rw [duel_ph h0 h1 C0 B3', duel_ph h0 h1 Bk0 B1', duel_ph h0 h1 Bm0 B2'] at e
  rw [pk] at l2; rw [pm] at l3; rw [pi] at l1; rw [pk, pm, pi] at e
  set a0 := ph γ (ε1 / Bk); set a1 := ph γ (ε2 / Bm); set a2 := ph γ (I / C)
  set a0' := ph γ (ε / Bk); set a1' := ph γ (ε / Bm)
  have f1 := mul_le_mul_of_nonneg_left l1 (mul_nonneg nk.1 nm.1)
  have f2 := mul_le_mul_of_nonneg_left l2 (mul_nonneg nm.1 ni.1)
  have f3 := mul_le_mul_of_nonneg_left l3 (mul_nonneg nk.1 ni.1)
  have key : loss3 γ a0 a1 a2 Bk Bm C u0 u1 u2 u3 u4 u5 ≤ 1 - A j := by
    rw [e]; unfold loss3 G3; rw [T1]; linarith
  have lp := loss3_lip h0 h1 (q0 := a0) (q1 := a1) (q0' := a0') (q1' := a1') (q2 := a2) ⟨nk.1, nk.2.1⟩ ⟨nm.1, nm.2.1⟩ ⟨nk'.1, nk'.2.1⟩ ⟨nm'.1, nm'.2.1⟩ ⟨ni.1, ni.2.1⟩ Bk0 Bm0 C0 T1 hu0 hu1 hu2 hu3 hu4 hu5
  have : (2 * kk γ + η) * ε ^ γ ≤ (2 * kk γ + η1) * ε ^ γ := mul_le_mul_of_nonneg_right (by linarith) e0.le
  linarith

end

end SR06
