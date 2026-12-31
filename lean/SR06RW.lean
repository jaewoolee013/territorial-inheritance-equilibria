/- SR06RW: **five rulers in a fork, the attacked ruler with the smaller army and the larger stake inherits: no equilibrium payoffs on an open set of armies.** -/
import SR06V
import SR06RP

open Filter Topology

set_option linter.unusedSectionVars false

namespace SR06

open Real SR03 SR04 SR05
open SR01 hiding stk
open Set (Icc)

variable {γ : ℝ}

section
variable (h0 : 0 < γ) (h1 : γ < 1)
include h0 h1

set_option maxHeartbeats 2000000 in
/-- **No equilibrium payoffs on an open set.** -/
theorem poor_none : ∃ x0 : P5, (0 < x0.1 ∧ 0 < x0.2.1 ∧ 0 < x0.2.2.1 ∧ 0 < x0.2.2.2.1 ∧ 0 < x0.2.2.2.2) ∧ x0.1 + x0.2.1 + x0.2.2.1 + x0.2.2.2.1 + x0.2.2.2.2 = 1 ∧
    ∀ᶠ x in 𝓝 x0, x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2 = 1 → ∀ {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c : Config V} {o u s k m : V} {K : Config V → Finset V → Set (V → ℝ)},
      Sys M K → Full K → Nice M → M.f = tullock γ → (∀ c', PoorR M c' k s o m ∧ PoorR M c' k o u m) → Five M c o u s k m x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 → K c {u, s, k, m} = ∅ := by
  have bp := b0_pos h0 h1
  obtain ⟨r1, hr1, SB⟩ := star_poor h0 h1
  obtain ⟨r2, hr2, NO⟩ := near_open h0 h1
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
  obtain ⟨ε, J0, σ, e0, e1, j0, j1, s0, s1, jb, LT, sm, V0, X⟩ := big_win h0 h1 r0
  obtain ⟨L, hL, ζ, hζ, SB⟩ := SB ε J0 e0 (by linarith) j0 (by linarith) (by linarith) LT
  obtain ⟨η, hη, X⟩ := X L hL
  obtain ⟨δ, d0, d1, d2, d3, P, Q0, F, μ, hF, W⟩ := X (min (ζ / 2) (η / L)) (by positivity)
  have d4 : δ < ζ / 2 := d1.trans_le (min_le_left _ _)
  have d5 : L * δ < η := by have := d1.trans_le (min_le_right _ _); rwa [lt_div_iff₀ hL, mul_comm] at this
  have σδ : 0 < σ * δ := by positivity
  have ρδ : 0 < (1 - σ) * δ := mul_pos (by linarith) d0
  have ρδ' : (1 - σ) * δ ≤ δ := by linarith
  have ex : δ - (ε - (ε - (1 - σ) * δ)) = σ * δ := by ring
  have hN := NO r' ε J0 δ (ε - (1 - σ) * δ) (1 - J0 - ε - ε - σ * δ) L P Q0 F μ (WM γ (ε, ε, J0, 0) / 4 + η) (WN γ (ε, ε, J0, 0) / 4 + η) ζ e0 (by linarith) j0 (by linarith) (by linarith)
    (by linarith) (by linarith) hζ (by rw [show ε - (1 - σ) * δ - ε = -((1 - σ) * δ) by ring, abs_neg, abs_of_pos ρδ]; linarith) (by rw [ex]; exact W) (by linarith) (by linarith)
  refine ⟨(δ, ε - (1 - σ) * δ, 1 - J0 - ε - ε - σ * δ, J0, ε), ⟨d0, sub_pos.2 d3, sub_pos.2 d2, j0, e0⟩, by ring, ?_⟩
  refine hN.mono ?_
  rintro ⟨δ, U, S, Q, R⟩ ⟨W, ⟨g1, g2, g3, g4⟩, ⟨g5, g6⟩, ⟨g7, g8, g9⟩, ⟨g10, g11⟩⟩ tot
  intro V _ _ M c o u s k m K H F hM hf hR h
  dsimp only at W g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 tot h
  have v1 : 0 ≤ EmV γ Q R := by
    have := (cut_dust h0 h1 g1 g2 (by linarith)).1
    have := (DS Q g1 (by linarith)).1; have := (DS R g2 (by linarith)).1
    unfold EmV; linarith
  obtain ⟨T1, T2, T3, T4, T5, T6⟩ := win_T h0 h1 hL v1 hF W g10.le g11.le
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
  refine fork_none h0 h1 (P1 := Q1 γ L U Q R) (P2 := Q2 γ L U Q R) H F hM hf h hT1 W.pd W.ps W.pu (AL Q R g1 (by linarith) g2 (by linarith) g5.le g6.le) v1 T1 T2 T3 T4 T5 T6 ?_ ?_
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
