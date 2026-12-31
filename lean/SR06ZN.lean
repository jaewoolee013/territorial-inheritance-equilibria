/- SR06ZN: **the payoffs in a star with two nearly equal leaves, when a lottery of nature chooses between the two** (compare SR06Q): `p` is the probability that the leaf `k` inherits. -/
import SR06ZM
import SR06ZC

open Finset Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SR06

open Real SR03 SR04 SR05
open SR01 hiding stk
open Set (Icc)

variable {γ : ℝ}

section
variable (h0 : 0 < γ) (h1 : γ < 1)
include h0 h1

set_option maxHeartbeats 4000000 in
theorem star_lot : ∃ r0 > 0, ∀ ε J0 : ℝ, 0 < ε → ε < r0 → 0 < J0 → J0 < r0 → |J0 ^ γ / ε ^ γ - b0 γ| < r0 → L0 γ ε J0 < L1 γ ε J0 → ∃ L > 0, ∃ ζ > 0, ∀ J S Q : ℝ, |J - J0| < ζ → |S - ε| < ζ → |Q - ε| < ζ →
      ∀ {V : Type} [Fintype V] [DecidableEq V] {G : LModel V} {c : Config V} {i j k m : V} {X : ℝ} {w : V → ℝ}, Lx γ G → Good c → total c = 1 → (∀ h, Fan (G.at h) c j i k m X J Q S) →
      w ∈ SR06.EqS G c ∅ → |w j - WM γ (S, S, J, 0) / 4| ≤ L * |Q - S| ∧
        ∀ p : ℝ, (∀ b : Act V, b.1.Valid G.G c j → b.1.targets = {k, m} → (Q < S → stk b.1 m < stk b.1 k) → (S < Q → stk b.1 k < stk b.1 m) → (Q = S → stk b.1 k = stk b.1 m) → G.lot c j b k = p) →
          |w k - (p * WH γ (S, S, J, 0) + (1 - p) * WN γ (S, S, J, 0)) / 4| ≤ L * |Q - S| := by
  have k0 := kk_pos (γ := γ); have k1 := kk_lt h1; have k2 := kk_half h0
  have bp := b0_pos h0 h1
  set d := (1 - kk γ) / 40 with hd
  have d0 : 0 < d := by rw [hd]; linarith
  have d1 : d ≤ 1 / 16 := by rw [hd]; linarith
  have kd : kk γ = 1 - 40 * d := by rw [hd]; ring
  obtain ⟨r1, hr1, C2⟩ := centre_twoP h0 h1
  obtain ⟨r2, hr2, SA⟩ := star_allL h0 h1 d0 (by linarith)
  obtain ⟨r3, hr3, CP⟩ := centre_pay h0 h1
  obtain ⟨r4, hr4, LP⟩ := star_LL h0 h1
  obtain ⟨r5, hr5, XU⟩ := xq_ub h0 h1 d0
  obtain ⟨r6, hr6, CB⟩ := centre_baseL h0 h1
  obtain ⟨r7, hr7, DS⟩ := dust_small h0 h1 d0
  set ρ := min (d / 8) (b0 γ / 4) with hρ
  have ρ0 : 0 < ρ := by positivity
  have ρ1 : ρ ≤ d / 8 := min_le_left _ _
  have ρ2 : ρ ≤ b0 γ / 4 := min_le_right _ _
  obtain ⟨M4, hM4, r8, hr8, r9, hr9, TI⟩ := tie h0 h1 ρ0 (by linarith)
  set r := min (min (min r1 r2) (min r3 r4)) (min (min r5 r6) (min r7 (min r8 (min r9 (min ρ (1 / 16)))))) with hr
  have r0 : 0 < r := by positivity
  have n1 : r ≤ r1 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have n2 : r ≤ r2 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have n3 : r ≤ r3 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have n4 : r ≤ r4 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have n5 : r ≤ r5 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have n6 : r ≤ r6 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have n7' : r ≤ min r7 (min r8 (min r9 (min ρ (1 / 16)))) := (min_le_right _ _).trans (min_le_right _ _)
  have n7 : r ≤ r7 := n7'.trans (min_le_left _ _)
  have n8 : r ≤ r8 := n7'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have n9 : r ≤ r9 := n7'.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have n10 : r ≤ ρ := n7'.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have n11 : r ≤ 1 / 16 := n7'.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  clear_value r
  refine ⟨r / 2, by positivity, fun ε J0 hε hεr hJ0 hJ0r hb hlt => ?_⟩
  have e0 := rpow_pos_of_pos hε γ
  obtain ⟨L, hL, C2⟩ := C2 ε hε (by linarith)
  obtain ⟨lH, lN, lM, lo⟩ := LP ε J0 hε (by linarith) hJ0 (by linarith) (by linarith)
  obtain ⟨T1, T2, -⟩ := TI ε hε (by linarith)
  obtain ⟨LH, pLH, sH, psH, NH⟩ := lH.num; obtain ⟨LN, pLN, sN, psN, NN⟩ := lN.num; obtain ⟨LM, pLM, sM, psM, NM⟩ := lM.num; obtain ⟨Lo, pLo, so, pso, No⟩ := lo.num
  set Λ := LH + LN + LM with hΛ
  have Λ0 : 0 < Λ := by positivity
  set s := min (min sH sN) (min sM so) with hs
  have s0 : 0 < s := by positivity
  have q1 : s ≤ sH := (min_le_left _ _).trans (min_le_left _ _)
  have q2 : s ≤ sN := (min_le_left _ _).trans (min_le_right _ _)
  have q3 : s ≤ sM := (min_le_right _ _).trans (min_le_left _ _)
  have q4 : s ≤ so := (min_le_right _ _).trans (min_le_right _ _)
  set g := (L1 γ ε J0 - L0 γ ε J0) / 2 with hg
  have g0 : 0 < g := by rw [hg]; linarith
  obtain ⟨ξ, hξ, hξε, C2⟩ := C2 g g0 (min (min s (J0 / 4)) (r / 4)) (by positivity)
  refine ⟨Λ * (1 + L), by positivity, ?_⟩
  -- the conditions near the base
  have ev : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (J0, ε, ε), (0 < q.1 ∧ q.1 < r / 2 ∧ |q.1 ^ γ / ε ^ γ - b0 γ| < r ∧ |q.1 ^ γ - J0 ^ γ| < g / 6) ∧
      (|q.1 ^ γ / q.2.1 ^ γ - b0 γ| < r ∧ |q.2.2 ^ γ - q.2.1 ^ γ| < r * q.2.1 ^ γ ∧ 0 < q.2.1 ∧ q.2.1 < r / 2) ∧ (0 < q.2.2 ∧ q.2.2 < r / 2 ∧ ε ^ γ * (1 - d / 8) < q.2.1 ^ γ) := by
    have c1 : ContinuousAt (fun q : ℝ × ℝ × ℝ => q.1) (J0, ε, ε) := continuousAt_fst
    have c2 : ContinuousAt (fun q : ℝ × ℝ × ℝ => q.2.1) (J0, ε, ε) := by fun_prop
    have c3 : ContinuousAt (fun q : ℝ × ℝ × ℝ => q.2.2) (J0, ε, ε) := by fun_prop
    have p1 := c1.rpow_const (p := γ) (Or.inr h0.le); have p2 := c2.rpow_const (p := γ) (Or.inr h0.le); have p3 := c3.rpow_const (p := γ) (Or.inr h0.le)
    refine ((continuousAt_const.eventually_lt c1 hJ0).and ((c1.eventually_lt continuousAt_const hJ0r).and
      ((((p1.div_const _).sub continuousAt_const).abs.eventually_lt continuousAt_const (by change |J0 ^ γ / ε ^ γ - b0 γ| < r; linarith)).and
      ((p1.sub continuousAt_const).abs.eventually_lt continuousAt_const (by change |J0 ^ γ - J0 ^ γ| < g / 6; rw [sub_self, abs_zero]; positivity))))).and
      (((((p1.div p2 e0.ne').sub continuousAt_const).abs.eventually_lt continuousAt_const (by change |J0 ^ γ / ε ^ γ - b0 γ| < r; linarith)).and
      (((p3.sub p2).abs.eventually_lt (continuousAt_const.mul p2) (by change |ε ^ γ - ε ^ γ| < r * ε ^ γ; rw [sub_self, abs_zero]; positivity)).and
      ((continuousAt_const.eventually_lt c2 hε).and (c2.eventually_lt continuousAt_const hεr)))).and
      ((continuousAt_const.eventually_lt c3 hε).and ((c3.eventually_lt continuousAt_const hεr).and (continuousAt_const.eventually_lt p2 (by change ε ^ γ * (1 - d / 8) < ε ^ γ; have := mul_pos d0 e0; linarith)))))
  obtain ⟨ζ1, hζ1, EV⟩ := Metric.eventually_nhds_iff.1 ev
  set ζ := min (min ζ1 ξ) (min (s / 2) (min (J0 / 2) (d / 8 * ε ^ γ / (Lo + 1)))) with hζ
  have ζ0 : 0 < ζ := by positivity
  have z1 : ζ ≤ ζ1 := (min_le_left _ _).trans (min_le_left _ _)
  have z2 : ζ ≤ ξ := (min_le_left _ _).trans (min_le_right _ _)
  have z3 : ζ ≤ s / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have z5 : ζ ≤ J0 / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have z6 : ζ ≤ d / 8 * ε ^ γ / (Lo + 1) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have z6' : ζ * (Lo + 1) ≤ d / 8 * ε ^ γ := (le_div_iff₀ (by positivity)).1 z6
  refine ⟨ζ, ζ0, fun J S Q hJ hS hQ => ?_⟩
  have nn : ∀ a b x y a' b' x' y' : ℝ, ∀ t : ℝ, |a - a'| < t → |b - b'| < t → |x - x'| < t → |y - y'| < t → ‖((a, b, x, y) : P4) - (a', b', x', y')‖ < t := fun a b x y a' b' x' y' t h1 h2 h3 h4 => by
    rw [Prod.mk_sub_mk, Prod.mk_sub_mk, Prod.mk_sub_mk, nE4]
    exact max_lt h1 (max_lt h2 (max_lt h3 h4))
  have base : ‖((S, S, J, 0) : P4) - (ε, ε, J0, 0)‖ < ζ := nn _ _ _ _ _ _ _ _ _ hS hS hJ (by rw [sub_self, abs_zero]; exact ζ0)
  have zs : ‖((ε, ε, J0, 0) : P4) - (ε, ε, J0, 0)‖ < s := by rw [sub_self, norm_zero]; exact s0
  intro V _ _ G c i j k m X w hL' hc hT h hw
  have F := hL'.full h0 h1
  have H := fun t => hL'.sys h0 h1 t; have hM := fun t => hL'.nice h0 h1 t
  have hf : ∀ t, (G.at t).f = tullock γ := fun _ => hL'.f
  have card4 : c.active.card ≤ 4 := by rw [(h i).act]; exact Finset.card_le_four
  obtain ⟨⟨b1, b2, b3, b4⟩, ⟨b5, b6, b7, b8⟩, b9, b10, b11⟩ := EV (y := (J, Q, S)) (by
    rw [dist_eq_norm, Prod.mk_sub_mk, Prod.mk_sub_mk, Prod.norm_def, Prod.norm_def]
    exact max_lt (hJ.trans_le z1) (max_lt (hQ.trans_le z1) (hS.trans_le z1)))
  simp only at b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  have qp := rpow_pos_of_pos b7 γ; have sp := rpow_pos_of_pos b9 γ; have jp := rpow_pos_of_pos b1 γ
  obtain ⟨j1, j2⟩ := abs_lt.1 hJ
  -- the tie is far away
  have far : g ≤ L1 γ ε J - L0 γ ε J := by
    have key : ∀ C C' : ℝ, 0 < C → C ≤ C' → C' < r / 2 → |(L1 γ ε C' - L0 γ ε C') - (L1 γ ε C - L0 γ ε C)| ≤ 6 * (C' ^ γ - C ^ γ) := fun C C' hC hCC hC' => by
      obtain ⟨a1, a2, a3, a4⟩ := T1 C C' hC hCC (by linarith)
      have mo := rpow_le_rpow hC.le hCC h0.le
      have a5 := (abs_le.1 (a3.trans (mul_le_mul_of_nonneg_right a4 (by linarith))))
      rw [abs_le]; constructor <;> linarith
    obtain ⟨b4', b4''⟩ := abs_lt.1 b4
    rcases le_total J J0 with hh | hh
    · have := (abs_le.1 (key J J0 b1 hh hJ0r)).2; linarith
    · have := (abs_le.1 (key J0 J hJ0 hh b2)).1; linarith
  have C2 := fun (t : V) (A : V → ℝ) (a : Attack V) (l : List (Attack V)) => @C2 Q S J X (hQ.trans_le z2) (hS.trans_le z2) b1 (by linarith) (by linarith) far V _ _ (G.at t) c i j k m (K3 G) A a l (H t) F (hM t) (hf t) hc hT (h t)
  -- the middle ruler's plans
  have two : ∀ A, WarL G c j A → ∃ (b : Act V) (l : List (Attack V)) (y : ℝ) (Bk Bm : V → ℝ), b.1.Valid G.G c j ∧ b.1.targets = {k, m} ∧ 0 ≤ G.lot c j b k ∧ G.lot c j b k ≤ 1 ∧
      (∀ t, A t = G.lot c j b k * Bk t + (1 - G.lot c j b k) * Bm t) ∧ ValidPlan (G.at k) j c (b.1 :: l) ∧ Bk ∈ SR03.Phi (G.at k) (fun c => K3 G c ∅) j (b.1 :: l) c ∧
      ValidPlan (G.at m) j c (b.1 :: l) ∧ Bm ∈ SR03.Phi (G.at m) (fun c => K3 G c ∅) j (b.1 :: l) c ∧ i ∉ b.1.targets ∧ k ∈ b.1.targets ∧ m ∈ b.1.targets ∧
      Q + stk b.1 k = 1 / 2 - J / 2 + y ∧ S + stk b.1 m = 1 / 2 - J / 2 - y ∧ |y| < min (min s (J0 / 4)) (r / 4) ∧ |y| ≤ L * |Q - S| ∧ (Q < S → 0 < y) ∧ (S < Q → y < 0) ∧ (Q = S → y = 0) ∧
      1 - A j = fC γ J (J ^ γ) + Nt γ Q S J y := by
    intro A hA
    obtain ⟨b, l0, B, hvp, hsum, hB⟩ := hL'.centre h0 h1 hc card4 hA
    obtain ⟨t, ht⟩ := hvp.1.nonempty
    obtain ⟨c0, c2, c3⟩ := hB t ht
    obtain ⟨y, hi, hk, hm, e1, e2, y1, y2, s1, s2, s3, v1, -⟩ := C2 t (B t) b.1 (l0.map Prod.fst) c3 (VP.val (Mt.at G t) _ _ hvp) c2
    have tg : b.1.targets = {k, m} := pair_targets ((h i).targets hvp.1) hi hk hm
    have one := hL'.rule.lott.one _ _ _ _ hvp.1 hvp.2.1
    have nk := hL'.rule.lott.nn _ _ _ _ _ hvp.1 hvp.2.1 hk
    have nm := hL'.rule.lott.nn _ _ _ _ _ hvp.1 hvp.2.1 hm
    rw [tg, sum_pair (h i).km] at one
    have one : G.lot c j b k + G.lot c j b m = 1 := one
    have nk : 0 ≤ G.lot c j b k := nk
    have nm : 0 ≤ G.lot c j b m := nm
    refine ⟨b, l0.map Prod.fst, y, B k, B m, hvp.1, tg, nk, by linarith, fun t' => ?_, VP.val (Mt.at G k) _ _ hvp, (hB k hk).2.1, VP.val (Mt.at G m) _ _ hvp, (hB m hm).2.1, hi, hk, hm, e1, e2, y1, y2, s1, s2, s3, by rw [← c0]; exact v1⟩
    rw [hsum t', tg, sum_pair (h i).km, show G.lot c j b m = 1 - G.lot c j b k by linarith]
  have pay : ∀ (t : V) {B : V → ℝ} {a : Attack V} {l : List (Attack V)} {y : ℝ}, ValidPlan (G.at t) j c (a :: l) → B ∈ SR03.Phi (G.at t) (fun c => K3 G c ∅) j (a :: l) c → i ∉ a.targets → k ∈ a.targets → m ∈ a.targets →
      Q + stk a k = 1 / 2 - J / 2 + y → S + stk a m = 1 / 2 - J / 2 - y → |y| < min (min s (J0 / 4)) (r / 4) → B k ≤ ((kk γ + 2) / 3 + d) * Q ^ γ ∧ B m ≤ ((kk γ + 2) / 3 + d) * S ^ γ ∧ B i ≤ (1 + d) * J ^ γ := by
    intro t A a l y hl hA' hi hk hm e1 e2 y1
    have y2 := y1.trans_le ((min_le_left _ _).trans (min_le_right _ _)); have y3 := y1.trans_le (min_le_right _ _)
    obtain ⟨y4, y5⟩ := abs_lt.1 y2; obtain ⟨y6, y7⟩ := abs_lt.1 y3
    have dB : |1 / 2 - J / 2 + y - 1 / 2| < r := by rw [abs_lt]; constructor <;> linarith
    have dB' : |1 / 2 - J / 2 - y - 1 / 2| < r := by rw [abs_lt]; constructor <;> linarith
    obtain ⟨-, -, g1, g2⟩ := CP Q S J X b7 (by linarith) b9 (by linarith) b1 (by linarith) (H t) F (hM t) (hf t) hc hT (h t) hl hA' hi hk hm _ _ e1.symm e2.symm (by linarith) (by linarith)
    obtain ⟨-, -, -, g3⟩ := CP S Q J X b9 (by linarith) b7 (by linarith) b1 (by linarith) (H t) F (hM t) (hf t) hc hT (h t).swap' hl hA' hi hm hk _ _ e2.symm e1.symm (by linarith) (by linarith)
    obtain ⟨u1, u2⟩ := XU _ Q (dB.trans_le n5) b7 (by linarith)
    obtain ⟨u3, u4⟩ := XU _ S (dB'.trans_le n5) b9 (by linarith)
    have dQ := (DS Q b7 (by linarith)).1; have dS := (DS S b9 (by linarith)).1
    have num : ∀ {x x' q s : ℝ}, 0 < q → 0 < s → s < d → x ≤ (2 * kk γ + d) * q → 0 < x → x' ≤ (2 * kk γ + d) * s → 0 < x' → x * (1 / 2 + x') ≤ ((kk γ + 2) / 3 + d) * q := by
      intro x x' q s hq hs hs' hx hx0 hx' hx0'
      have a0 : x' ≤ 3 * d := hx'.trans (mul_le_mul (by linarith) hs'.le hs.le (by norm_num))
      have a1 : x * (1 / 2 + x') ≤ (2 * kk γ + d) * q * (1 / 2 + 3 * d) := mul_le_mul hx (by linarith) (by linarith) (by positivity)
      have a2 : (2 * kk γ + d) * (1 / 2 + 3 * d) ≤ (kk γ + 2) / 3 + d := by rw [kd]; nlinarith
      have := mul_le_mul_of_nonneg_right a2 hq.le
      linarith
    refine ⟨(g2 (by linarith)).trans (num qp sp dS u2 u1 u4 u3), (g3 (by linarith)).trans (num sp qp dQ u4 u3 u2 u1), g1.trans ?_⟩
    have := ph_le_pow h0 h1 b1 (by linarith : J < 1)
    have := mul_pos d0 jp
    linarith
  have mix : ∀ {p x x' b : ℝ}, 0 ≤ p → p ≤ 1 → x ≤ b → x' ≤ b → p * x + (1 - p) * x' ≤ b := fun {p x x' b} p0 p1 hx hx' => by
    have := mul_le_mul_of_nonneg_left hx p0
    have := mul_le_mul_of_nonneg_left hx' (by linarith : 0 ≤ 1 - p)
    linarith
  have cen : ∀ A, WarL G c j A → A k ≤ ((kk γ + 2) / 3 + d) * Q ^ γ ∧ A m ≤ ((kk γ + 2) / 3 + d) * S ^ γ ∧ A i ≤ (1 + d) * J ^ γ := by
    intro A hA
    obtain ⟨b, l, y, Bk, Bm, -, -, p0, p1, sm, vk, fk, vm, fm, hi, hk, hm, e1, e2, y1, -⟩ := two A hA
    obtain ⟨a1, a2, a3⟩ := pay k vk fk hi hk hm e1 e2 y1
    obtain ⟨a4, a5, a6⟩ := pay m vm fm hi hk hm e1 e2 y1
    rw [sm, sm, sm]
    exact ⟨mix p0 p1 a1 a4, mix p0 p1 a2 a5, mix p0 p1 a3 a6⟩
  have cb : ∃ b l, VP G j c (b :: l) ∧ ∀ A ∈ SR06.Phi G (fun c => SR06.EqS G c ∅) j (b :: l) c, 1 - A j ≤ (2 * kk γ + d) * Q ^ γ := by
    obtain ⟨a, l, hl, hb'⟩ := CB Q S J X b7 (by linarith) b9 (by linarith) b1 (by linarith) hL' hc hT h
    refine ⟨a, l, hl, fun A hA => (hb' A hA).trans ?_⟩
    have a1 := No (Q, S, J, 0) (ε, ε, J0, 0) (by have := nn Q S J 0 ε ε J0 0 ζ hQ hS hJ (by rw [sub_self, abs_zero]; exact ζ0); linarith) (by linarith)
    have a2 := (nn Q S J 0 ε ε J0 0 ζ hQ hS hJ (by rw [sub_self, abs_zero]; exact ζ0)).le
    simp only [Nt_L0] at a1
    have a3 := (le_abs_self _).trans (a1.trans (mul_le_mul_of_nonneg_left a2 pLo.le))
    have a4 := T2 J0 hJ0 (by linarith) (by linarith)
    have a5 : (2 * kk γ + 4 * ρ) * ε ^ γ ≤ (2 * kk γ + d / 2) * ε ^ γ := mul_le_mul_of_nonneg_right (by linarith) e0.le
    have a6 : (2 * kk γ + d) * (ε ^ γ * (1 - d / 8)) ≤ (2 * kk γ + d) * Q ^ γ := mul_le_mul_of_nonneg_left b11.le (by linarith)
    have a7 : (2 * kk γ + d) * (d / 8) ≤ 3 * (d / 8) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have a8 := mul_le_mul_of_nonneg_right a7 e0.le
    linarith
  obtain ⟨D, Fi, -, wj, wk⟩ := SA J Q S b1 (by linarith) b7 (by linarith) b9 (by linarith) (by linarith) (b6.le.trans (mul_le_mul_of_nonneg_right n2 qp.le)) hL' hc hT (h i) cen cb hw
  -- the distance to the symmetric star
  have dist : ∀ y : ℝ, |y| < min (min s (J0 / 4)) (r / 4) → |y| ≤ L * |Q - S| → ∀ {G : P4 → ℝ} {l t : ℝ}, 0 < l → l ≤ Λ → s ≤ t →
      (∀ x y : P4, ‖x - (ε, ε, J0, 0)‖ < t → ‖y - (ε, ε, J0, 0)‖ < t → |G x - G y| ≤ l * ‖x - y‖) → |G (Q, S, J, y) - G (S, S, J, 0)| ≤ 4 * (Λ * (1 + L) * |Q - S|) := by
    intro y hy hy' G l t l0 l1 ht HG
    have y1 := hy.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have a1 := HG (Q, S, J, y) (S, S, J, 0) ((nn _ _ _ _ _ _ _ _ s (by linarith) (by linarith) (by linarith) (by rw [sub_zero]; exact y1)).trans_le ht) (by linarith)
    have a2 : ‖((Q, S, J, y) : P4) - (S, S, J, 0)‖ ≤ (1 + L) * |Q - S| := by
      rw [Prod.mk_sub_mk, Prod.mk_sub_mk, Prod.mk_sub_mk, nE4, sub_self, sub_self, abs_zero, sub_zero]
      have := abs_nonneg (Q - S); have : 0 ≤ L * |Q - S| := by positivity
      exact max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (by linarith)))
    have a3 := mul_le_mul l1 a2 (norm_nonneg _) Λ0.le
    have : 0 ≤ Λ * (1 + L) * |Q - S| := by positivity
    linarith
  obtain ⟨b, l, y, Bk, Bm, hv, tg, p0, p1, sm, vk, fk, vm, fm, hi, hk, hm, e1, e2, y1, y2, s1, s2, s3, v1⟩ := two D Fi
  have y3 := y1.trans_le (min_le_right _ _)
  obtain ⟨y6, y7⟩ := abs_lt.1 y3
  refine ⟨?_, fun p hp => ?_⟩
  · have a1 := dist y y1 y2 pLM (by linarith) q3 NM
    have a2 : WM γ (Q, S, J, y) = 1 - (fC γ J (J ^ γ) + Nt γ Q S J y) + (mid γ J Q S + mid γ Q J S + mid γ S J Q) := rfl
    obtain ⟨a3, a4⟩ := abs_le.1 a1
    rw [abs_le]; constructor <;> linarith
  · have ep : G.lot c j b k = p := hp b hv tg (fun e => by have := s1 e; linarith) (fun e => by have := s2 e; linarith) (fun e => by have := s3 e; linarith)
    rw [ep] at p0 p1 sm
    have g1 := (CP Q S J X b7 (by linarith) b9 (by linarith) b1 (by linarith) (H k) F (hM k) (hf k) hc hT (h k) vk fk hi hk hm _ _ e1.symm e2.symm (by rw [abs_lt]; constructor <;> linarith)
      (by rw [abs_lt]; constructor <;> linarith)).1 (ite_eq_left hk)
    have g2 := (CP Q S J X b7 (by linarith) b9 (by linarith) b1 (by linarith) (H m) F (hM m) (hf m) hc hT (h m) vm fm hi hk hm _ _ e1.symm e2.symm (by rw [abs_lt]; constructor <;> linarith)
      (by rw [abs_lt]; constructor <;> linarith)).2.1 (ite_eq_left hm)
    have a1 := dist y y1 y2 pLH (by linarith) q1 NH
    have a2 := dist y y1 y2 pLN (by linarith) q2 NN
    have w1 : WH γ (Q, S, J, y) = Bk k + (oth γ J Q S + own γ Q J S + oth γ S Q J) := by rw [g1]; rfl
    have w2 : WN γ (Q, S, J, y) = Bm k + (oth γ J Q S + own γ Q J S + oth γ S Q J) := by rw [g2]; rfl
    obtain ⟨a3, a4⟩ := abs_le.1 a1; obtain ⟨a5, a6⟩ := abs_le.1 a2
    have a7 := mix p0 p1 a4 a6
    have a8 := mix p0 p1 (by linarith : -(WH γ (Q, S, J, y) - WH γ (S, S, J, 0)) ≤ 4 * (Λ * (1 + L) * |Q - S|)) (by linarith : -(WN γ (Q, S, J, y) - WN γ (S, S, J, 0)) ≤ 4 * (Λ * (1 + L) * |Q - S|))
    have a9 := sm k
    rw [w1, w2] at a7 a8
    rw [abs_le]; constructor <;> linarith

end

end SR06
