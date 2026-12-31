/- SR06RV: **five rulers in a fork, the richest attacked ruler inherits: no equilibrium payoffs on an open set of armies.** -/
import SR06V
import SR06RQ
import SR06RU

open Filter Topology

set_option linter.unusedSectionVars false

namespace SR06

open Real SR03 SR04 SR05
open SR01 hiding stk
open Set (Icc)

variable {γ : ℝ}

/-- What is known about the payoff of `o` after beating `u` only. -/
def Q1' (γ L U Q R z v : ℝ) : Prop :=
  (R < U + z → |v - WH γ (R, R, Q, 0) / 4| ≤ L * |U + z - R|) ∧ (U + z ≤ R → |v - WN γ (R, R, Q, 0) / 4| ≤ L * |U + z - R|)

section
variable (h0 : 0 < γ) (h1 : γ < 1)
include h0 h1

set_option maxHeartbeats 1000000 in
/-- The conditions of `fork_none` from those of `Win`. -/
theorem rich_T {L P Q0 F μ δ U S Q R A' C' V : ℝ} (hL : 0 < L) (v0 : 0 ≤ V) (hF : ∀ t ∈ Icc (0:ℝ) 1, P * t ^ γ + Q0 * (1 - t) ^ γ + μ ≤ F)
    (W : Win γ false L P Q0 F μ δ U S (R - U) (WH γ (R, R, Q, 0) / 4) (WM γ (R, R, Q, 0) / 4) A' C' V) (hA : WN γ (R, R, Q, 0) / 4 + L * δ ≤ A') (hC : WM γ (R, R, Q, 0) / 4 + L * δ ≤ C') :
    let T := vl γ U S (R - U) (δ - (R - U)) (WH γ (R, R, Q, 0) / 4) (WM γ (R, R, Q, 0) / 4) V
    δ < T ∧ win (tullock γ) δ S < T ∧ win (tullock γ) δ U * win (tullock γ) (U + δ) S < T ∧
    (∀ z v1 v2 v3, 0 ≤ z → z ≤ δ → v3 ≤ V → Q1' γ L U Q R z v1 → Q2 γ L U Q R z v2 → vl γ U S z (δ - z) v1 v2 v3 < T) ∧ (∀ v1, Q1' γ L U Q R δ v1 → win (tullock γ) δ U * v1 < T) ∧
    (∀ t < T, ∃ z, 0 < z ∧ z < δ ∧ ∀ v1 v2, Q1' γ L U Q R z v1 → Q2 γ L U Q R z v2 → t ≤ vl γ U S z (δ - z) v1 v2 V) := by
  intro T
  have N := Win.none h0 h1 hL.le v0 hF W
  obtain ⟨d0, U0, S0, x0, x1, a0, c0, a1, c1, -, -, o1, o2, o3⟩ := W
  have k4 : ∀ z v1 v2 v3, 0 ≤ z → z ≤ δ → v3 ≤ V → Q1' γ L U Q R z v1 → (Q2 γ L U Q R z v2 ∨ v2 = 0) → vl γ U S z (δ - z) v1 v2 v3 < T := by
    intro z v1 v2 v3 z0 z1 e3 q1 q2
    refine N z v1 v2 v3 z0 z1 e3 (fun h => ?_) (fun h => ?_)
    · have hz : U + z ≤ R := by linarith
      have e := q1.2 hz
      have b : L * |U + z - R| ≤ L * δ := mul_le_mul_of_nonneg_left (by rw [abs_of_nonpos (by linarith)]; linarith) hL.le
      refine ⟨by have := (abs_le.1 e).2; linarith, ?_⟩
      rcases q2 with q2 | rfl
      · have := (abs_le.1 q2).2; linarith
      · exact c1.le
    · have hz : R < U + z := by linarith
      have e := q1.1 hz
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
    have q1 := q1.1 (by linarith)
    have q2 : |v2 - WM γ (R, R, Q, 0) / 4| ≤ L * |U + (R - U + e) - R| := q2
    have b : L * |U + (R - U + e) - R| ≤ ζ := by
      rw [show U + (R - U + e) - R = e by ring, abs_of_pos e0]; linarith
    exact (b2 v1 v2 V (by have := (abs_le.1 q1).1; linarith) (by have := (abs_le.1 q2).1; linarith) le_rfl).le

/-- Everything needed holds near the base point. -/
def NearR (γ L P Q0 F μ A' C' ζ J0 ε r : ℝ) (x : P5) : Prop :=
  Win γ false L P Q0 F μ x.1 x.2.1 x.2.2.1 (x.2.2.2.2 - x.2.1) (WH γ (x.2.2.2.2, x.2.2.2.2, x.2.2.2.1, 0) / 4) (WM γ (x.2.2.2.2, x.2.2.2.2, x.2.2.2.1, 0) / 4) A' C' (EmV γ x.2.2.2.1 x.2.2.2.2) ∧
  (0 < x.2.2.2.1 ∧ 0 < x.2.2.2.2 ∧ x.2.2.2.1 < r ∧ x.2.2.2.2 < r) ∧
  (b0 γ / 4 * (x.2.2.2.1 ^ γ + x.2.2.2.2 ^ γ) < x.2.2.2.1 ^ γ ∧ b0 γ / 4 * (x.2.2.2.1 ^ γ + x.2.2.2.2 ^ γ) < x.2.2.2.2 ^ γ) ∧
  (|x.2.2.2.1 - J0| < ζ ∧ |x.2.2.2.2 - ε| < ζ ∧ |x.2.1 - ε| + x.1 < ζ) ∧
  (WN γ (x.2.2.2.2, x.2.2.2.2, x.2.2.2.1, 0) / 4 + L * x.1 < A' ∧ WM γ (x.2.2.2.2, x.2.2.2.2, x.2.2.2.1, 0) / 4 + L * x.1 < C')

set_option maxHeartbeats 1000000 in
theorem rich_open : ∃ r > 0, ∀ r' ε J0 δ U S L P Q0 F μ A' C' ζ : ℝ, 0 < ε → ε < r → 0 < J0 → J0 < r → |J0 ^ γ / ε ^ γ - b0 γ| < r → ε < r' → J0 < r' → 0 < ζ → |U - ε| + δ < ζ →
    Win γ false L P Q0 F μ δ U S (ε - U) (WH γ (ε, ε, J0, 0) / 4) (WM γ (ε, ε, J0, 0) / 4) A' C' (EmV γ J0 ε) → WN γ (ε, ε, J0, 0) / 4 + L * δ < A' → WM γ (ε, ε, J0, 0) / 4 + L * δ < C' →
    ∀ᶠ x in 𝓝 ((δ, U, S, J0, ε) : P5), NearR γ L P Q0 F μ A' C' ζ J0 ε r' x := by
  have bp := b0_pos h0 h1
  have b1 : b0 γ ≤ 1 := by
    have q := sq_nonneg (Ph γ cc); have := kk_lt h1; unfold b0; linarith
  obtain ⟨r1, hr1, VC⟩ := val_cont h0 h1
  refine ⟨min r1 (b0 γ / 4), by positivity, fun r' ε J0 δ U S L P Q0 F μ A' C' ζ e0 e1 j0 j1 jb e2 j2 z0 hU W hA hC => ?_⟩
  have m1 := min_le_left r1 (b0 γ / 4); have m2 := min_le_right r1 (b0 γ / 4)
  obtain ⟨wh, wn, wm, em⟩ := VC ε J0 δ U S e0 (by linarith) j0 (by linarith) (by linarith)
  obtain ⟨c1, c2, c3, c4, c5, -⟩ := p5_cont (δ, U, S, J0, ε)
  have k := fun a : ℝ => @continuousAt_const P5 ℝ _ _ (δ, U, S, J0, ε) a
  have cG := (c1.prodMk (c2.prodMk (c3.prodMk (c5.sub c2)))).prodMk (wh.prodMk (wm.prodMk ((k A').prodMk ((k C').prodMk em))))
  have eW := cG.eventually (Win.open h0 h1 W)
  have pg4 : ContinuousAt (fun x : P5 => x.2.2.2.1 ^ γ) (δ, U, S, J0, ε) := c4.rpow_const (Or.inr h0.le)
  have pg5 : ContinuousAt (fun x : P5 => x.2.2.2.2 ^ γ) (δ, U, S, J0, ε) := c5.rpow_const (Or.inr h0.le)
  obtain ⟨w1, w2⟩ := ratio_dust bp b1 (rpow_pos_of_pos e0 γ) jb m2
  have ev1 := ((k 0).eventually_lt c4 j0).and (((k 0).eventually_lt c5 e0).and ((c4.eventually_lt (k r') j2).and (c5.eventually_lt (k r') e2)))
  have ev2 := (((k (b0 γ / 4)).mul (pg4.add pg5)).eventually_lt pg4 w1).and (((k (b0 γ / 4)).mul (pg4.add pg5)).eventually_lt pg5 w2)
  have ev3 := (((c4.sub (k J0)).abs).eventually_lt (k ζ) (by change |J0 - J0| < ζ; rw [sub_self, abs_zero]; exact z0)).and
    ((((c5.sub (k ε)).abs).eventually_lt (k ζ) (by change |ε - ε| < ζ; rw [sub_self, abs_zero]; exact z0)).and ((((c2.sub (k ε)).abs).add c1).eventually_lt (k ζ) hU))
  have ev4 := ((wn.add ((k L).mul c1)).eventually_lt (k A') hA).and ((wm.add ((k L).mul c1)).eventually_lt (k C') hC)
  exact eW.and (ev1.and (ev2.and (ev3.and ev4)))

set_option maxHeartbeats 2000000 in
/-- **No equilibrium payoffs on an open set.** -/
theorem rich_none : ∃ x0 : P5, (0 < x0.1 ∧ 0 < x0.2.1 ∧ 0 < x0.2.2.1 ∧ 0 < x0.2.2.2.1 ∧ 0 < x0.2.2.2.2) ∧ x0.1 + x0.2.1 + x0.2.2.1 + x0.2.2.2.1 + x0.2.2.2.2 = 1 ∧
    ∀ᶠ x in 𝓝 x0, x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2 = 1 → ∀ {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c : Config V} {o u s k m : V} {K : Config V → Finset V → Set (V → ℝ)},
      Sys M K → Full K → Nice M → M.f = tullock γ → (∀ c', RichR M c' k s o m ∧ RichR M c' k o u m) → Five M c o u s k m x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 → K c {u, s, k, m} = ∅ := by
  have bp := b0_pos h0 h1
  obtain ⟨r1, hr1, SB⟩ := star_rich h0 h1
  obtain ⟨r2, hr2, NO⟩ := rich_open h0 h1
  obtain ⟨r3, hr3, AL⟩ := dust_Al h0 h1 (β := b0 γ / 4) (by positivity)
  obtain ⟨r4, hr4, DS⟩ := dust_small h0 h1 (d := 1 / 4) (by norm_num)
  set r' := min r3 (min r4 (1 / 4)) with hr'
  have r'0 : 0 < r' := by positivity
  have m3 : r' ≤ r3 := min_le_left _ _
  have m4 : r' ≤ r4 := (min_le_right _ _).trans (min_le_left _ _)
  have m5 : r' ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  set r := min (min r1 r2) r' with hr
  have r0 : 0 < r := by positivity
  have m1 : r ≤ r1 := (min_le_left _ _).trans (min_le_left _ _)
  have m2 : r ≤ r2 := (min_le_left _ _).trans (min_le_right _ _)
  have m6 : r ≤ r' := min_le_right _ _
  obtain ⟨ε, J0, σ, e0, e1, j0, j1, s0, s1, jb, LT, sm, V0, X⟩ := rich_win h0 h1 r0
  obtain ⟨L, hL, ζ, hζ, SB⟩ := SB ε J0 e0 (by linarith) j0 (by linarith) (by linarith) LT
  obtain ⟨η, hη, X⟩ := X L hL
  obtain ⟨δ, d0, d1, d2, d3, P, Q0, F, μ, hF, W⟩ := X (min (ζ / 2) (η / L)) (by positivity)
  have d4 : δ < ζ / 2 := d1.trans_le (min_le_left _ _)
  have d5 : L * δ < η := by have := d1.trans_le (min_le_right _ _); rwa [lt_div_iff₀ hL, mul_comm] at this
  have σδ : 0 < σ * δ := by positivity
  have ρδ : 0 < (1 - σ) * δ := mul_pos (by linarith) d0
  have ρδ' : (1 - σ) * δ ≤ δ := by linarith
  have ex : ε - (ε - σ * δ) = σ * δ := by ring
  have hN := NO r' ε J0 δ (ε - σ * δ) (1 - J0 - ε - ε - (1 - σ) * δ) L P Q0 F μ (WN γ (ε, ε, J0, 0) / 4 + η) (WM γ (ε, ε, J0, 0) / 4 + η) ζ e0 (by linarith) j0 (by linarith) (by linarith)
    (by linarith) (by linarith) hζ (by rw [show ε - σ * δ - ε = -(σ * δ) by ring, abs_neg, abs_of_pos σδ]; linarith) (by rw [ex]; exact W) (by linarith) (by linarith)
  refine ⟨(δ, ε - σ * δ, 1 - J0 - ε - ε - (1 - σ) * δ, J0, ε), ⟨d0, sub_pos.2 d2, sub_pos.2 d3, j0, e0⟩, by ring, ?_⟩
  refine hN.mono ?_
  rintro ⟨δ, U, S, Q, R⟩ ⟨W, ⟨g1, g2, g3, g4⟩, ⟨g5, g6⟩, ⟨g7, g8, g9⟩, ⟨g10, g11⟩⟩ tot
  intro V _ _ M c o u s k m K H F hM hf hR h
  dsimp only at W g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 tot h
  have v1 : 0 ≤ EmV γ Q R := by
    have := (cut_dust h0 h1 g1 g2 (by linarith)).1
    have := (DS Q g1 (by linarith)).1; have := (DS R g2 (by linarith)).1
    unfold EmV; linarith
  obtain ⟨T1, T2, T3, T4, T5, T6⟩ := rich_T h0 h1 hL v1 hF W g10.le g11.le
  by_cases hw : K c {u, s, k, m} = ∅
  · exact hw
  obtain ⟨w, hw⟩ := Set.ne_empty_iff_nonempty.1 hw
  have hc := H.good _ _ _ hw
  have hT1 : total c = 1 := by
    have : total c = ∑ j ∈ c.active, c.res j := (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => hc.zero x hx).symm
    rw [this, h.act, Finset.sum_insert (by simp [h.ou, h.os, h.ok, h.om]), Finset.sum_insert (by simp [h.us, h.uk, h.um]), Finset.sum_insert (by simp [h.sk, h.sm]), Finset.sum_pair h.km,
      h.ro, h.ru, h.rs, h.rk, h.rm]; linarith
  have near : ∀ z, 0 ≤ z → z ≤ δ → |U + z - ε| < ζ := fun z z0 z1 => by
    have a := abs_lt.1 (lt_of_le_of_lt (le_add_of_nonneg_right (by linarith : 0 ≤ δ)) g9)
    have := (le_abs_self (U - ε)); have := neg_abs_le (U - ε)
    rw [abs_lt]; constructor <;> linarith
  have zb : ∀ a : Attack V, a.Valid M.G c o → 0 ≤ stk a u ∧ stk a u ≤ δ ∧ stk a u + stk a s = δ := fun a hv => by
    have sum := stk_sum hv (h.targets hv)
    rw [Finset.sum_pair h.us, h.ro] at sum
    have := stk_nonneg hv u; have := stk_nonneg hv s
    exact ⟨by assumption, by linarith, sum⟩
  refine fork_none h0 h1 (P1 := Q1' γ L U Q R) (P2 := Q2 γ L U Q R) H F hM hf h hT1 W.pd W.pu W.ps (AL Q R g1 (by linarith) g2 (by linarith) g5.le g6.le) v1 T1 T2 T3 T4 T5 T6 ?_ ?_
  · intro a hv hu v hK
    obtain ⟨z0, z1, sum⟩ := zb a hv
    have su := Finset.singleton_subset_iff.2 hu
    have fu := ((h.one_u hv hu).cong (J' := 1 - (U + stk a u) - Q - R) (I' := U + stk a u) (by linarith) (by ring) rfl rfl).swap
    have := SB Q R (U + stk a u) g7 g8 (near _ z0 z1) H F hM hf (hc.after hM.heir hv su) (by rw [← hT1]; exact total_after hv su) fu (hR _).1 hK
    exact this.2
  · intro a hv hs v hK
    obtain ⟨z0, z1, sum⟩ := zb a hv
    have ss := Finset.singleton_subset_iff.2 hs
    have fs := ((h.one_s hv hs).cong (J' := 1 - (U + stk a u) - Q - R) (I' := U + stk a u) (by linarith) rfl rfl rfl).swap
    have := SB Q R (U + stk a u) g7 g8 (near _ z0 z1) H F hM hf (hc.after hM.heir hv ss) (by rw [← hT1]; exact total_after hv ss) fs (hR _).2 hK
    exact this.1

end

end SR06
