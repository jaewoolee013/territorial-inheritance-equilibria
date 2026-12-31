/- SR06YI: **the jump in a star**: the payoffs of the middle ruler and of the third neighbour on both sides of the switching point. -/
import SR06YH

open Filter Topology

set_option linter.unusedSectionVars false

namespace SR06

open Real SR03 SR04 SR05
open SR01 hiding stk
open Set (Icc)

variable {γ : ℝ}

/-- `vi`, `vj` are the payoffs of the third neighbour (army `J`) and of the middle ruler in some equilibrium of a star with leaves `ε1`, `ε2`. Under `R`, the middle ruler leaves his land to the third
neighbour when he loses against all three others and has sent the smallest army there. -/
def St (γ ε1 ε2 J : ℝ) (R : Prop) (vi vj : ℝ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (M : Model V) (c : Config V) (i j k m : V) (K : Config V → Finset V → Set (V → ℝ)) (X : ℝ) (w : V → ℝ), Sys M K ∧ Full K ∧ Nice M ∧ M.f = tullock γ ∧
    Good c ∧ total c = 1 ∧ Fan M c j i k m X J ε1 ε2 ∧ w ∈ K c ∅ ∧ w i = vi ∧ w j = vj ∧ (R → ∀ a : Attack V, a.Valid M.G c j → a.targets = {i, k, m} → a.stake i < a.stake k → a.stake i < a.stake m → M.heir c j a = i)

/-- The third neighbour below and above the switching point, and the middle ruler. -/
noncomputable def lowI (γ ε J : ℝ) : ℝ := (Hf γ ε ε J 0 (1 / 2 - J / 2) + Oi γ J ε ε) / 4
noncomputable def highI (γ : ℝ) (p : P4) : ℝ := (Gf γ p.1 p.2.1 p.2.2.1 p.2.2.2 + Oi γ p.2.2.1 p.1 p.2.1) / 4

section
variable (h0 : 0 < γ) (h1 : γ < 1)
include h0 h1

set_option maxHeartbeats 2000000 in
theorem star_sw : ∃ r0 > 0, ∀ ε Js : ℝ, 0 < ε → ε < r0 → 0 < Js → Js < r0 → |Js ^ γ / ε ^ γ - b0 γ| < r0 → L0 γ ε Js = L1 γ ε Js →
    ∃ L > 0, ∀ η > 0, ∃ ζ > 0, ∀ ρ > 0, ∃ ξ > 0, ∀ ε1 ε2 : ℝ, |ε1 - ε| < ξ → |ε2 - ε| < ξ → (1 / 2 ≤ γ ∨ ε1 = ε2) → ∃ J' A C : ℝ, |J' - Js| < ρ ∧ |A - highI γ (ε, ε, Js, 0)| < ρ ∧ |C - WM γ (ε, ε, Js, 0) / 4| < ρ ∧
      (∀ R J vi vj, |J - Js| < ζ → St γ ε1 ε2 J R vi vj → (J ≤ J' → vi ≤ lowI γ ε Js + η ∧ vj ≤ WM γ (ε, ε, Js, 0) / 4 + η) ∧ (J' < J → vj ≤ C + L * (J - J') ∧ (R → vi ≤ A + L * (J - J')))) ∧
      ∀ κ > 0, ∃ ω > 0, ∀ R J vi vj, J' < J → J < J' + ω → St γ ε1 ε2 J R vi vj → C - κ ≤ vj ∧ (R → A - κ ≤ vi) := by
  have k1 := kk_lt h1
  have bp := b0_pos h0 h1
  set d := (1 - kk γ) / 40 with hd
  have d0 : 0 < d := by rw [hd]; linarith
  obtain ⟨rS, hrS, SA⟩ := star_all h0 h1 d0 (by linarith)
  obtain ⟨r1, hr1, WS⟩ := war_sw h0 h1 d0 (by linarith) hrS
  obtain ⟨r2, hr2, OL⟩ := Oi_LL h0 h1
  obtain ⟨r3, hr3, SL⟩ := star_LL h0 h1
  set r0 := min (min r1 r2) (min r3 (min rS (1 / 8))) with hr0
  have r00 : 0 < r0 := by positivity
  have n1 : r0 ≤ r1 := (min_le_left _ _).trans (min_le_left _ _)
  have n2 : r0 ≤ r2 := (min_le_left _ _).trans (min_le_right _ _)
  have n3 : r0 ≤ r3 := (min_le_right _ _).trans (min_le_left _ _)
  have n4 : r0 ≤ rS := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have n5 : r0 ≤ 1 / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  clear_value r0
  refine ⟨r0 / 2, by positivity, fun ε Js e0 e1 j0 j1 jb je => ?_⟩
  obtain ⟨Λ, g0, Λ0, g00, WS⟩ := WS ε Js e0 (by linarith) j0 (by linarith) (by linarith) je
  have lO := OL ε Js e0 (by linarith) j0 (by linarith) (by linarith)
  obtain ⟨-, -, lM, lA⟩ := SL ε Js e0 (by linarith) j0 (by linarith) (by linarith)
  obtain ⟨-, -, SG⟩ := ABG_sd h0 h1 e0 (by linarith) j0 (by linarith)
  have lG : LL (fun p : P4 => Gf γ p.1 p.2.1 p.2.2.1 p.2.2.2) (ε, ε, Js, 0) := by
    obtain ⟨m, hm⟩ := SG; obtain ⟨K, s, hs, H⟩ := hm.exists_lipschitzOnWith; exact ⟨K, s, hs, H⟩
  obtain ⟨LO, pO, sO, tO, NO⟩ := lO.num; obtain ⟨LM, pM, sM, tM, NM⟩ := lM.num; obtain ⟨LA, pA, sA, tA, NA⟩ := lA.num; obtain ⟨LG, pG, sG, tG, NG⟩ := lG.num
  set D := (Js / 2) ^ (γ - 1) with hD
  have D0 : 0 < D := rpow_pos_of_pos (by linarith) _
  set Lt := 2 * Λ * (1 + Λ) * D + 6 * D + LO + LM + LA + LG with hLt
  have LP : 0 < 2 * Λ * (1 + Λ) * D := by positivity
  have Lt0 : 0 < Lt := by positivity
  refine ⟨Lt, Lt0, fun η hη => ?_⟩
  obtain ⟨ζ1, hζ1, J1, hJ1, WS⟩ := WS η hη
  set s := min (min sO sM) (min sA sG) with hs
  have s0 : 0 < s := by positivity
  have s1 : s ≤ sO := (min_le_left _ _).trans (min_le_left _ _); have s2 : s ≤ sM := (min_le_left _ _).trans (min_le_right _ _)
  have s3 : s ≤ sA := (min_le_right _ _).trans (min_le_left _ _); have s4 : s ≤ sG := (min_le_right _ _).trans (min_le_right _ _)
  clear_value s
  set ζ := min (min ζ1 (Js / 4)) (min (s / 2) (min (r0 / 4) (η / Lt))) with hζ
  have ζ0 : 0 < ζ := by positivity
  have z1 : ζ ≤ ζ1 := (min_le_left _ _).trans (min_le_left _ _); have z2 : ζ ≤ Js / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have z3 : ζ ≤ s / 2 := (min_le_right _ _).trans (min_le_left _ _); have z4 : ζ ≤ r0 / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have z5 : ζ * Lt ≤ η := (le_div_iff₀ Lt0).1 ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  clear_value ζ
  refine ⟨ζ, ζ0, fun ρ hρ => ?_⟩
  set ρ' := min (ζ / 2) (min (ρ / 2) (ρ / (Lt + 1))) with hρ'
  have ρ0 : 0 < ρ' := by positivity
  have o1 : ρ' ≤ ζ / 2 := min_le_left _ _; have o2 : ρ' ≤ ρ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have o3 : ρ' * (Lt + 1) ≤ ρ := (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _))
  clear_value ρ'
  obtain ⟨ξ, hξ, WS⟩ := WS ρ' ρ0
  refine ⟨min (min ξ ρ') (ε / 2), by positivity, fun ε1 ε2 f1 f2 hs' => ?_⟩
  have x1 := (min_le_left (min ξ ρ') (ε / 2)).trans (min_le_left _ _); have x2 := (min_le_left (min ξ ρ') (ε / 2)).trans (min_le_right _ _); have x3 := min_le_right (min ξ ρ') (ε / 2)
  obtain ⟨J', y', t1, t2, WS⟩ := WS ε1 ε2 (by linarith) (by linarith) hs'
  obtain ⟨g1, g2⟩ := abs_lt.1 f1; obtain ⟨g3, g4⟩ := abs_lt.1 f2; obtain ⟨g5, g6⟩ := abs_lt.1 t1
  have nn : ∀ {a b C y a' b' C' y' : ℝ}, ∀ {t : ℝ}, |a - a'| < t → |b - b'| < t → |C - C'| < t → |y - y'| < t → ‖((a, b, C, y) : P4) - (a', b', C', y')‖ < t := fun {a b C y a' b' C' y' t} h1 h2 h3 h4 => by
    rw [Prod.mk_sub_mk, Prod.mk_sub_mk, Prod.mk_sub_mk, nE4]; exact max_lt h1 (max_lt h2 (max_lt h3 h4))
  have base : ‖((ε1, ε2, J', y') : P4) - (ε, ε, Js, 0)‖ < ρ' := nn (by linarith) (by linarith) t1 (by rw [sub_zero]; exact t2)
  have zs : ‖((ε, ε, Js, 0) : P4) - (ε, ε, Js, 0)‖ < s := by rw [sub_self, norm_zero]; exact s0
  have bG := (NG _ _ (by linarith) (zs.trans_le s4)).trans (mul_le_mul_of_nonneg_left base.le pG.le)
  have bO := (NO _ _ (by linarith) (zs.trans_le s1)).trans (mul_le_mul_of_nonneg_left base.le pO.le)
  have bM := (NM _ _ (by linarith) (zs.trans_le s2)).trans (mul_le_mul_of_nonneg_left base.le pM.le)
  dsimp only at bG bO
  have eL : Lt * ρ' = 2 * Λ * (1 + Λ) * D * ρ' + 6 * D * ρ' + LO * ρ' + LM * ρ' + LA * ρ' + LG * ρ' := by rw [hLt]; ring
  have v1 : 0 ≤ 2 * Λ * (1 + Λ) * D * ρ' := by positivity
  have v2 : 0 ≤ 6 * D * ρ' := by positivity
  have v3 : 0 ≤ LO * ρ' := by positivity
  have v4 : 0 ≤ LM * ρ' := by positivity
  have v5 : 0 ≤ LA * ρ' := by positivity
  have v6 : 0 ≤ LG * ρ' := by positivity
  -- the mean when a ruler other than the middle one is asked
  have Mj : ∀ J y, WM γ (ε1, ε2, J, y) = 1 - Af γ ε1 ε2 J y + (mid γ J ε1 ε2 + mid γ ε1 J ε2 + mid γ ε2 J ε1) := fun J y => rfl
  -- all states
  have key : ∀ R J vi vj, |J - Js| < ζ → St γ ε1 ε2 J R vi vj → (J ≤ J' → 4 * vi ≤ Hf γ ε ε Js 0 (1 / 2 - Js / 2) + η + Oi γ J ε1 ε2) ∧
      |4 * vj - (1 - Af γ ε1 ε2 J' y' + (mid γ J ε1 ε2 + mid γ ε1 J ε2 + mid γ ε2 J ε1))| ≤ 6 * |J ^ γ - J' ^ γ| ∧
      (J' < J → R → 4 * vi ≤ Gf γ ε1 ε2 J' y' + 2 * Λ * (1 + Λ) * (J ^ γ - J' ^ γ) + Oi γ J ε1 ε2 ∧
        Gf γ ε1 ε2 J' y' - (2 * Λ * (1 + Λ) * (J ^ γ - J' ^ γ) + (1 + g0) * ((J ^ γ - J' ^ γ) / J1) ^ γ) + Oi γ J ε1 ε2 ≤ 4 * vi) := by
    rintro R J vi vj hJ ⟨V, _, _, M, c, i, j, k, m, K, X, w, H, F, hM, hf, hc, hT, hF, hw, rfl, rfl, hR⟩
    obtain ⟨j1', j2'⟩ := abs_lt.1 hJ
    obtain ⟨m1, m2, WS⟩ := WS J X (by linarith)
    obtain ⟨CB, WA⟩ := WS H F hM hf hc hT hF
    obtain ⟨D', Fi, wi, wj, -⟩ := SA J ε1 ε2 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) m1 m2 H F hM hf hc hT hF (fun A hA => (WA A hA).1) CB hw
    refine ⟨fun h => ?_, ?_, fun h hr => ⟨?_, ?_⟩⟩
    · have := Fi.le i _ fun A hA => (WA A hA).2.2.1 h
      rw [wi]; unfold Oi; linarith
    · have a1 := Fi.le j (1 - Af γ ε1 ε2 J' y' + 6 * |J ^ γ - J' ^ γ|) fun A hA => by have := (abs_le.1 (WA A hA).2.1).2; linarith
      have a2 := Fi.ge j (1 - Af γ ε1 ε2 J' y' - 6 * |J ^ γ - J' ^ γ|) fun A hA => by have := (abs_le.1 (WA A hA).2.1).1; linarith
      rw [wj, abs_le]; constructor <;> linarith
    · have := Fi.le i _ fun A hA => ((WA A hA).2.2.2 h (hR hr)).1
      rw [wi]; unfold Oi; linarith
    · have := Fi.ge i _ fun A hA => ((WA A hA).2.2.2 h (hR hr)).2
      rw [wi]; unfold Oi; linarith
  have pc : ∀ J, |J - Js| < ζ → |J ^ γ - J' ^ γ| ≤ D * |J - J'| := fun J hJ => by
    obtain ⟨j1', j2'⟩ := abs_lt.1 hJ
    exact pow_close h0 h1 j0 (by linarith) (by linarith)
  have dJ : ∀ J, |J - Js| < ζ → ‖((ε1, ε2, J, y') : P4) - (ε1, ε2, J', y')‖ ≤ |J - J'| ∧ ‖((ε1, ε2, J, y') : P4) - (ε, ε, Js, 0)‖ < s := fun J hJ => by
    constructor
    · rw [Prod.mk_sub_mk, Prod.mk_sub_mk, Prod.mk_sub_mk, nE4, sub_self, sub_self, sub_self, abs_zero]
      have := abs_nonneg (J - J')
      exact max_le this (max_le this (max_le le_rfl this))
    · exact nn (by linarith) (by linarith) (by linarith) (by rw [sub_zero]; linarith)
  have mO : ∀ J, |J - Js| < ζ → |Oi γ J ε1 ε2 - Oi γ J' ε1 ε2| ≤ LO * |J - J'| := fun J hJ => by
    obtain ⟨a1, a2⟩ := dJ J hJ
    exact (NO (ε1, ε2, J, y') (ε1, ε2, J', y') (a2.trans_le s1) (by linarith)).trans (mul_le_mul_of_nonneg_left a1 pO.le)
  have mM : ∀ J, |J - Js| < ζ → |(mid γ J ε1 ε2 + mid γ ε1 J ε2 + mid γ ε2 J ε1) - (mid γ J' ε1 ε2 + mid γ ε1 J' ε2 + mid γ ε2 J' ε1)| ≤ (LM + LA) * |J - J'| := fun J hJ => by
    obtain ⟨a1, a2⟩ := dJ J hJ
    have b1 := (NM (ε1, ε2, J, y') (ε1, ε2, J', y') (a2.trans_le s2) (by linarith)).trans (mul_le_mul_of_nonneg_left a1 pM.le)
    have b2 : |Af γ ε1 ε2 J y' - Af γ ε1 ε2 J' y'| ≤ _ := (NA (ε1, ε2, J, y') (ε1, ε2, J', y') (a2.trans_le s3) (by linarith)).trans (mul_le_mul_of_nonneg_left a1 pA.le)
    rw [Mj, Mj] at b1
    obtain ⟨b3, b4⟩ := abs_le.1 b1; obtain ⟨b5, b6⟩ := abs_le.1 b2
    rw [abs_le]; constructor <;> linarith
  have Lx : ∀ x : ℝ, 0 ≤ x → 2 * Λ * (1 + Λ) * (D * x) + 6 * (D * x) + LO * x + (LM + LA) * x ≤ Lt * x ∧ 0 ≤ 2 * Λ * (1 + Λ) * (D * x) ∧ 0 ≤ 6 * (D * x) ∧ 0 ≤ LO * x ∧ 0 ≤ (LM + LA) * x := fun x hx => by
    have : Lt * x = 2 * Λ * (1 + Λ) * (D * x) + 6 * (D * x) + LO * x + (LM + LA) * x + LG * x := by rw [hLt]; ring
    have : 0 ≤ LG * x := by positivity
    exact ⟨by linarith, by positivity, by positivity, by positivity, by positivity⟩
  obtain ⟨bG1, bG2⟩ := abs_le.1 bG; obtain ⟨bO1, bO2⟩ := abs_le.1 bO; obtain ⟨bM1, bM2⟩ := abs_le.1 bM
  refine ⟨J', highI γ (ε1, ε2, J', y'), WM γ (ε1, ε2, J', y') / 4, by linarith, ?_, ?_, fun R J vi vj hJ hS => ?_, fun κ hκ => ?_⟩
  · unfold highI; dsimp only; rw [abs_lt]; constructor <;> linarith
  · rw [abs_lt]; constructor <;> linarith
  · obtain ⟨q1, q2, q3⟩ := key R J vi vj hJ hS
    obtain ⟨q4, q5⟩ := abs_le.1 q2
    have pJ := pc J hJ
    obtain ⟨u1, u2⟩ := abs_le.1 (mO J hJ); obtain ⟨u3, u4⟩ := abs_le.1 (mM J hJ)
    obtain ⟨y1, y2, y3, y4, y5⟩ := Lx |J - J'| (abs_nonneg _)
    have mj := Mj J' y'
    refine ⟨fun h => ?_, fun h => ⟨?_, fun hr => ?_⟩⟩
    · have a1 : |J - J'| ≤ ζ + ρ' := by
        obtain ⟨j1', j2'⟩ := abs_lt.1 hJ
        rw [abs_le]; constructor <;> linarith
      have a2 := mul_le_mul_of_nonneg_left a1 Lt0.le
      have a3 := mul_le_mul_of_nonneg_left o1 Lt0.le
      have := q1 h
      constructor
      · unfold lowI; linarith
      · linarith
    · rw [abs_of_pos (by linarith : 0 < J - J')] at *
      linarith
    · have a1 := (q3 h hr).1
      have a2 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans pJ) (by positivity : 0 ≤ 2 * Λ * (1 + Λ))
      rw [abs_of_pos (by linarith : 0 < J - J')] at *
      unfold highI; dsimp only; linarith
  · obtain ⟨τ, hτ, DT⟩ := dust_small h0 h1 (d := κ / (1 + g0)) (by positivity)
    set ω := min (min (ζ / 2) (κ / Lt)) (τ * J1 / (2 * D)) with hω
    have ω0 : 0 < ω := by positivity
    have w1 : ω ≤ ζ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have w2 : ω * Lt ≤ κ := (le_div_iff₀ Lt0).1 ((min_le_left _ _).trans (min_le_right _ _))
    have w3 : ω * (2 * D) ≤ τ * J1 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    refine ⟨ω, ω0, fun R J vi vj h h' hS => ?_⟩
    have hJ : |J - Js| < ζ := by rw [abs_lt]; constructor <;> linarith
    obtain ⟨q1, q2, q3⟩ := key R J vi vj hJ hS
    obtain ⟨q4, q5⟩ := abs_le.1 q2
    have pJ := pc J hJ
    obtain ⟨u1, u2⟩ := abs_le.1 (mO J hJ); obtain ⟨u3, u4⟩ := abs_le.1 (mM J hJ)
    obtain ⟨y1, y2, y3, y4, y5⟩ := Lx |J - J'| (abs_nonneg _)
    have mj := Mj J' y'
    have x0 : 0 < J - J' := by linarith
    rw [abs_of_pos x0] at *
    have a0 := mul_lt_mul_of_pos_left (by linarith : J - J' < ω) Lt0
    refine ⟨by linarith, fun hr => ?_⟩
    have a1 := (q3 h hr).2
    have a2 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans pJ) (by positivity : 0 ≤ 2 * Λ * (1 + Λ))
    have Δ0 : 0 < J ^ γ - J' ^ γ := sub_pos.2 (rpow_lt_rpow (by linarith) h h0)
    have a3 : (J ^ γ - J' ^ γ) / J1 < τ := by
      rw [div_lt_iff₀ hJ1]
      have := (le_abs_self _).trans pJ
      have := mul_lt_mul_of_pos_left (by linarith : J - J' < ω) D0
      have : 0 < τ * J1 := by positivity
      linarith
    have a4 := (DT _ (by positivity) a3).1
    rw [lt_div_iff₀ (by positivity)] at a4
    unfold highI; dsimp only; linarith

end

end SR06
