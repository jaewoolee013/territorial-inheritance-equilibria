/- SR06ZE: **the switch of the middle ruler under a lottery of nature** (compare SR06YH): `Gq` is the payoff of the third neighbour when he, the first leaf and the second leaf inherit with
probabilities `p0`, `pk`, `pm`. -/
import SR06ZC
import SR06ZD
import SR06YH

open Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SR06

open Real SR03 SR04 SR05
open SR01 hiding stk
open Set (Icc)
open Finset (insert_subset singleton_subset_iff mem_insert mem_singleton empty_subset sum_insert sum_pair)

variable {γ : ℝ}

/-- The third neighbour's payoff after an attack on all three, averaged over the heir. -/
noncomputable def Gq (γ p0 pk pm ε1 ε2 C y : ℝ) : ℝ :=
  p0 * Gf γ ε1 ε2 C y + pk * Hf γ ε1 ε2 C y (1 / 2 - C / 2 - y) + pm * Hf γ ε1 ε2 C y (1 / 2 - C / 2 + y)

theorem Fan.at' {V : Type} [Fintype V] [DecidableEq V] {L : LModel V} {c : Config V} {i j k m h : V} {X I Q S : ℝ} (h' : V) (F : Fan (L.at h) c j i k m X I Q S) : Fan (L.at h') c j i k m X I Q S :=
  ⟨F.ji, F.jk, F.jm, F.ik, F.im, F.km, F.act, F.ni, F.nk, F.nm, F.oik, F.oim, F.okm, F.rj, F.ri, F.rk, F.rm⟩

section
variable (h0 : 0 < γ) (h1 : γ < 1)
include h0 h1

theorem Gq_LL {p0 pk pm ε C : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4) (hC : 0 < C) (hC' : C < 1 / 4) :
    LL (fun p : P4 => Gq γ p0 pk pm p.1 p.2.1 p.2.2.1 p.2.2.2) (ε, ε, C, 0) := by
  have c1 : SD (fun p : P4 => p.1) (ε, ε, C, 0) := .of_cd (by fun_prop)
  have c2 : SD (fun p : P4 => p.2.1) (ε, ε, C, 0) := .of_cd (by fun_prop)
  have cC : SD (fun p : P4 => p.2.2.1) (ε, ε, C, 0) := .of_cd (by fun_prop)
  have cA : SD (fun p : P4 => 1 / 2 - p.2.2.1 / 2 + p.2.2.2) (ε, ε, C, 0) := .of_cd (by fun_prop)
  have cB : SD (fun p : P4 => 1 / 2 - p.2.2.1 / 2 - p.2.2.2) (ε, ε, C, 0) := .of_cd (by fun_prop)
  obtain ⟨-, -, G⟩ := ABG_sd h0 h1 hε hε' hC hC'
  have x1 := SD.xq h0 h1 cA c1 hε (by simp only; linarith)
  have x2 := SD.xq h0 h1 cB c2 hε (by simp only; linarith)
  have em := SD.EmV h0 h1 cA cB (by simp only; linarith) (by simp only; linarith) (by simp only; linarith)
  have i1 := SD.iv h0 h1 cA cC (by simp only; linarith) hC (by simp only; linarith)
  have i2 := SD.iv h0 h1 cB cC (by simp only; linarith) hC (by simp only; linarith)
  have sd : SD (fun p : P4 => Gq γ p0 pk pm p.1 p.2.1 p.2.2.1 p.2.2.2) (ε, ε, C, 0) :=
    (((SD.const p0).mul G).add ((SD.const pk).mul (G.sub ((x1.mul x2).mul (em.sub i2))))).add ((SD.const pm).mul (G.sub ((x1.mul x2).mul (em.sub i1))))
  obtain ⟨m, hm⟩ := sd; obtain ⟨K, s, hs, H⟩ := hm.exists_lipschitzOnWith; exact ⟨K, s, hs, H⟩

set_option maxHeartbeats 4000000 in
theorem war_swL {p0 pk pm : ℝ} (hp0 : 0 < p0) (hpk : 0 ≤ pk) (hpm : 0 ≤ pm) (hp : p0 + pk + pm = 1) {d : ℝ} (d0 : 0 < d) (hd : 40 * d ≤ 1 - kk γ) {rS : ℝ} (hrS : 0 < rS) : ∃ r0 > 0, ∀ ε Js : ℝ, 0 < ε → ε < r0 → 0 < Js → Js < r0 → |Js ^ γ / ε ^ γ - b0 γ| < r0 → L0 γ ε Js = L1 γ ε Js →
    ∃ Λ g0 : ℝ, 0 < Λ ∧ 0 < g0 ∧ ∀ η > 0, ∃ ζ > 0, ∃ J1 > 0, ∀ ρ > 0, ∃ ξ > 0, ∀ ε1 ε2 : ℝ, |ε1 - ε| < ξ → |ε2 - ε| < ξ → (1 / 2 ≤ γ ∨ ε1 = ε2) → ∃ J' y' : ℝ, |J' - Js| < ρ ∧ |y'| < ρ ∧
      ∀ J X : ℝ, |J - Js| < ζ → |J ^ γ / ε1 ^ γ - b0 γ| < rS ∧ |ε2 ^ γ - ε1 ^ γ| ≤ rS * ε1 ^ γ ∧
        ∀ {V : Type} [Fintype V] [DecidableEq V] {L : LModel V} {c : Config V} {i j k m : V},
          Lx γ L → Good c → total c = 1 → Fan (L.at i) c j i k m X J ε1 ε2 →
          (∃ b l, VP L j c (b :: l) ∧ ∀ A ∈ SR06.Phi L (fun c => SR06.EqS L c ∅) j (b :: l) c, 1 - A j ≤ (2 * kk γ + d) * ε1 ^ γ) ∧
          ∀ A, WarL L c j A → (A k ≤ ((kk γ + 2) / 3 + d) * ε1 ^ γ ∧ A m ≤ ((kk γ + 2) / 3 + d) * ε2 ^ γ ∧ A i ≤ (1 + d) * J ^ γ) ∧
            |A j - (1 - Af γ ε1 ε2 J' y')| ≤ 6 * |J ^ γ - J' ^ γ| ∧ (J ≤ J' → A i ≤ Hf γ ε ε Js 0 (1 / 2 - Js / 2) + η) ∧
            (J' < J → (∀ b : Act V, b.1.Valid L.G c j → b.1.targets = {i, k, m} → b.1.stake i < b.1.stake k → b.1.stake i < b.1.stake m → L.lot c j b i = p0 ∧ L.lot c j b k = pk ∧ L.lot c j b m = pm) →
              A i ≤ Gq γ p0 pk pm ε1 ε2 J' y' + 2 * Λ * (1 + Λ) * (J ^ γ - J' ^ γ) ∧
              Gq γ p0 pk pm ε1 ε2 J' y' - (2 * Λ * (1 + Λ) * (J ^ γ - J' ^ γ) + (1 + g0) * ((J ^ γ - J' ^ γ) / J1) ^ γ) ≤ A i) := by
  have k0 := kk_pos (γ := γ); have k1 := kk_lt h1; have k2 := kk_half h0
  have d1 : d ≤ 1 / 16 := by linarith
  obtain ⟨r1, hr1, CL⟩ := centre_loc' h0 h1
  obtain ⟨r2, hr2, LE⟩ := loc_exF h0 h1
  obtain ⟨r3, hr3, VA⟩ := val_all h0 h1
  obtain ⟨r4, hr4, MS⟩ := min_small h0 h1
  obtain ⟨r5, hr5, CI⟩ := centre_i4 h0 h1
  obtain ⟨r6, hr6, XU⟩ := xq_ub h0 h1 d0
  obtain ⟨r7, hr7, BN⟩ := base_nums h0 h1 (ρ := 1) one_pos
  obtain ⟨r8, hr8, DS⟩ := dust_small h0 h1 d0
  have bp := b0_pos h0 h1
  obtain ⟨M4, hM4, r9, hr9, r10, hr10, TI⟩ := tie h0 h1 (ρ := min (d / 8) (b0 γ / 4)) (by positivity) (by have := min_le_right (d / 8) (b0 γ / 4); linarith)
  have w1 := min_le_left (d / 8) (b0 γ / 4)
  set r0 := min (min (min r1 r2) (min r3 r4)) (min (min r5 r6) (min (min r7 r8) (min (min r9 r10) (min (min (d / 8) (b0 γ / 4)) (min rS (1 / 16)))))) with hr0
  have r00 : 0 < r0 := by positivity
  have n1 : r0 ≤ r1 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have n2 : r0 ≤ r2 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have n3 : r0 ≤ r3 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have n4 : r0 ≤ r4 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have n5 : r0 ≤ r5 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have n6 : r0 ≤ r6 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have nn : r0 ≤ min (min r7 r8) (min (min r9 r10) (min (min (d / 8) (b0 γ / 4)) (min rS (1 / 16)))) := (min_le_right _ _).trans (min_le_right _ _)
  have n7 : r0 ≤ r7 := nn.trans ((min_le_left _ _).trans (min_le_left _ _))
  have n8 : r0 ≤ r8 := nn.trans ((min_le_left _ _).trans (min_le_right _ _))
  have n9 : r0 ≤ r9 := nn.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have n10 : r0 ≤ r10 := nn.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have n11 : r0 ≤ min (d / 8) (b0 γ / 4) := nn.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have n12 : r0 ≤ rS := nn.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have n13 : r0 ≤ 1 / 16 := nn.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  clear_value r0
  refine ⟨r0 / 2, by positivity, fun ε Js e0 e1 j0 j1 jb je => ?_⟩
  have eg := rpow_pos_of_pos e0 γ
  have jg := rpow_pos_of_pos j0 γ
  obtain ⟨-, T2, -⟩ := TI ε e0 (by linarith)
  have LT := T2 Js j0 (by linarith) (by linarith)
  have LT' : L0 γ ε Js < (2 * kk γ + d) * ε ^ γ := by
    have := mul_le_mul_of_nonneg_right (by linarith : 2 * kk γ + 4 * min (d / 8) (b0 γ / 4) ≤ 2 * kk γ + d) eg.le
    linarith
  obtain ⟨b1, b2, b3, b4, b5⟩ := BN ε Js e0 (by linarith) j0 (by linarith) (by
    have := (DS ε e0 (by linarith)).1
    have := mul_le_mul_of_nonneg_right (by linarith : 2 * kk γ + d ≤ 3) eg.le
    linarith)
  have g1' : 0 < Gq γ p0 pk pm ε ε Js 0 ∧ Gq γ p0 pk pm ε ε Js 0 < 1 := by
    have lt1 : Js ^ γ < 1 := rpow_lt_one j0.le (by linarith) h0
    unfold Gq; rw [sub_zero, add_zero]
    have a1 := mul_nonneg hpk b1; have a2 := mul_nonneg hpm b1; have a3 := mul_pos hp0 (by linarith : 0 < Gf γ ε ε Js 0)
    have a4 := mul_le_mul_of_nonneg_left b2.le hpk; have a5 := mul_le_mul_of_nonneg_left b2.le hpm
    have a6 : p0 * Gf γ ε ε Js 0 + pk * Gf γ ε ε Js 0 + pm * Gf γ ε ε Js 0 = Gf γ ε ε Js 0 := by rw [← add_mul, ← add_mul, hp, one_mul]
    constructor <;> linarith
  obtain ⟨Λ, g0, Λ0, g00, LE⟩ := LE ε Js e0 (by linarith) j0 (by linarith) je (Gq γ p0 pk pm) (Gq_LL h0 h1 e0 (by linarith) j0 (by linarith)) g1'.1 g1'.2
  obtain ⟨ξV, hξV, VA⟩ := VA ε Js e0 (by linarith) j0 (by linarith)
  have CL := CL ε Js e0 (by linarith) j0 (by linarith) (by linarith) je
  refine ⟨Λ, g0, Λ0, g00, fun η hη => ?_⟩
  obtain ⟨s, hs, BX⟩ := war_box h0 h1 (η := min η (d / 2 * Js ^ γ)) e0 (by linarith) j0 (by linarith) d0 (by positivity) hrS (by linarith) LT'
  set σ := min (min s ξV) (min (Js / 8) (r0 / 4)) with hσ
  have σ0 : 0 < σ := by positivity
  have s1 : σ ≤ s := (min_le_left _ _).trans (min_le_left _ _)
  have s2 : σ ≤ ξV := (min_le_left _ _).trans (min_le_right _ _)
  have s3 : σ ≤ Js / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have s4 : σ ≤ r0 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  clear_value σ
  obtain ⟨J1, J2, r, ω, c, a1, a2, a3, a4, a5, ξL, hξL, LC⟩ := LE σ σ0
  have rp : 0 < r := (LC ε ε (by simpa using hξL) (by simpa using hξL) (Or.inr rfl)).1.r0
  set r' := min r ((J2 - Js) / 2) with hr'
  have r'0 : 0 < r' := lt_min rp (by linarith)
  have q1 : r' ≤ r := min_le_left _ _
  have q2 : r' ≤ (J2 - Js) / 2 := min_le_right _ _
  clear_value r'
  obtain ⟨ξC, hξC, CL⟩ := CL r' r'0
  set ζ := min (min ξC (Js - J1)) ((J2 - Js) / 2) with hζ
  have ζ0 : 0 < ζ := lt_min (lt_min hξC (by linarith)) (by linarith)
  have z1 : ζ ≤ ξC := (min_le_left _ _).trans (min_le_left _ _)
  have z2 : ζ ≤ Js - J1 := (min_le_left _ _).trans (min_le_right _ _)
  have z3 : ζ ≤ (J2 - Js) / 2 := min_le_right _ _
  clear_value ζ
  refine ⟨ζ, ζ0, J1, by linarith, fun ρ hρ => ?_⟩
  set ρ' := min (min ρ r) (min (Js - J1) (J2 - Js)) with hρ'
  have ρ0 : 0 < ρ' := lt_min (lt_min hρ rp) (lt_min (by linarith) (by linarith))
  have o1 : ρ' ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
  have o2 : ρ' ≤ r := (min_le_left _ _).trans (min_le_right _ _)
  have o3 : ρ' ≤ Js - J1 := (min_le_right _ _).trans (min_le_left _ _)
  have o4 : ρ' ≤ J2 - Js := (min_le_right _ _).trans (min_le_right _ _)
  clear_value ρ'
  obtain ⟨J1', J2', rr, ω', c', a1', a2', a3', a4', a5', ξL', hξL', LC'⟩ := LE ρ' ρ0
  have rrp : 0 < rr := (LC' ε ε (by simpa using hξL') (by simpa using hξL') (Or.inr rfl)).1.r0
  obtain ⟨ξM, hξM, MS⟩ := MS ε e0 (by linarith) rr rrp
  set ξ := min (min (min ξL ξL') (min ξM ξC)) (min σ (ε / 2)) with hξ
  have ξ0 : 0 < ξ := by positivity
  have x1 : ξ ≤ ξL := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have x2 : ξ ≤ ξL' := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have x3 : ξ ≤ ξM := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have x4 : ξ ≤ ξC := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have x5 : ξ ≤ σ := (min_le_right _ _).trans (min_le_left _ _)
  have x6 : ξ ≤ ε / 2 := (min_le_right _ _).trans (min_le_right _ _)
  clear_value ξ
  refine ⟨ξ, ξ0, fun ε1 ε2 f1 f2 hs' => ?_⟩
  obtain ⟨LO, S1, S2⟩ := LC ε1 ε2 (f1.trans_le x1) (f2.trans_le x1) hs'
  obtain ⟨LO', S1', S2'⟩ := LC' ε1 ε2 (f1.trans_le x2) (f2.trans_le x2) hs'
  obtain ⟨J', y', t1, t2, t3, t4, SW⟩ := LO.switch h0 h1 S1 S2
  have z0 : |(0:ℝ)| ≤ r := by rw [abs_zero]; exact rp.le
  have ms : ∀ C y, J1 ≤ C → C ≤ J2 → Mn (Af γ ε1 ε2) r C y → |y| < rr := fun C y a b h =>
    MS ε1 ε2 C y (f1.trans_le x3) (f2.trans_le x3) (by linarith) (by linarith) (by have := h.1; linarith) (h.2 0 z0)
  have rest : ∀ C y, |y| < rr → Mn (Af γ ε1 ε2) r C y → Mn (Af γ ε1 ε2) rr C y := fun C y hy h => ⟨hy.le, fun s hs => h.2 s (by linarith)⟩
  have p1 : J1' < J' := by
    obtain ⟨y, hy⟩ := LO.ex h0 h1 (C := J1') (by linarith) (by linarith)
    exact (t4 J1' y (by linarith) (by linarith) hy).1 (S1' y (rest _ _ (ms _ _ (by linarith) (by linarith) hy) hy))
  have p2 : J' < J2' := by
    obtain ⟨y, hy⟩ := LO.ex h0 h1 (C := J2') (by linarith) (by linarith)
    exact (t4 J2' y (by linarith) (by linarith) hy).2 (S2' y (rest _ _ (ms _ _ (by linarith) (by linarith) hy) hy))
  have yr := ms J' y' t1.le t2.le t3
  refine ⟨J', y', by rw [abs_lt]; constructor <;> linarith, by linarith, fun J X hJ => ?_⟩
  obtain ⟨g1, g2⟩ := abs_lt.1 hJ; obtain ⟨g3, g4⟩ := abs_lt.1 f1; obtain ⟨g5, g6⟩ := abs_lt.1 f2
  have J0 : 0 < J := by linarith
  have e10 : 0 < ε1 := by linarith
  have e20 : 0 < ε2 := by linarith
  have e1g := rpow_pos_of_pos e10 γ; have e2g := rpow_pos_of_pos e20 γ
  have Bx := fun C y (hC : |C - Js| < σ) (hy : |y| < σ) => BX ε1 ε2 C y (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨-, -, -, m4, m5, m6, m7⟩ := Bx J 0 (by linarith) (by rw [abs_zero]; exact σ0)
  refine ⟨m5, m6.le, fun {V} _ _ {L c i j k m} hL hc hT hF => ?_⟩
  have F := hL.full h0 h1
  have H := fun h => hL.sys h0 h1 h; have hM := fun h => hL.nice h0 h1 h
  have hf : ∀ h, (L.at h).f = tullock γ := fun _ => hL.f
  have hF' : ∀ h, Fan (L.at h) c j i k m X J ε1 ε2 := fun h => Fan.at' h hF
  have card4 : c.active.card ≤ 4 := by rw [hF.act]; exact Finset.card_le_four
  have tot : X + J + ε1 + ε2 = 1 := by rw [← hT]; exact (hF.sumR hc).symm
  -- plans near two halves
  have plan : ∀ t y, 0 ≤ t → J + t ≤ J2 → |y| ≤ r → ∃ b, VP L j c [b] ∧ ∀ B ∈ SR06.Phi L (fun c => SR06.EqS L c ∅) j [b] c, B j = 1 - Fl γ (Af γ ε1 ε2) (Bf γ ε1 ε2) J t y := by
    intro t y t0 tJ hy
    obtain ⟨y1, y2⟩ := abs_le.1 hy
    obtain ⟨a, ha, e1, e2, e3, -⟩ := hF.plan (hM i) (zi := t) (zk := 1 / 2 - (J + t) / 2 + y - ε1) (zm := 1 / 2 - (J + t) / 2 - y - ε2) t0 (by linarith) (by linarith) (by linarith) (by linarith)
    obtain ⟨tg, htg⟩ := hL.rule.tag c j a ha.1
    have hv : VP L j c [(a, tg)] := ⟨ha.1, htg, trivial⟩
    refine ⟨(a, tg), hv, fun B hB => ?_⟩
    obtain ⟨B', -, h3⟩ := hL.split h0 h1 hc card4 hv hB
    obtain ⟨h, hh⟩ := ha.1.nonempty
    obtain ⟨h3, h4⟩ := h3 h hh
    have := (VA ε1 ε2 J X y (by linarith) (by linarith) J0 (H h) (hM h) (hf h) hc hT (hF' h) (VP.val (Mt.at L h) _ _ hv) h4 (by rw [e1, abs_lt]; constructor <;> linarith) (by linarith) (by rw [e1, e2]; ring) (by rw [e1, e3]; ring)).1
    rw [← h3, this]
    show 1 - Fl _ _ _ _ (stk a i) _ = _
    rw [e1]
  constructor
  · obtain ⟨b, ha, hB⟩ := plan 0 0 le_rfl (by linarith) z0
    refine ⟨b, [], ha, fun A hA => ?_⟩
    rw [hB A hA]
    unfold Fl
    rw [win_zero_left h0, sub_zero, one_mul, zero_mul, add_zero, add_zero]
    linarith
  intro A hA
  obtain ⟨⟨a, tg⟩, l0, B, hvp, hsum, hB⟩ := hL.centre h0 h1 hc card4 hA
  set l := l0.map Prod.fst with hl0
  have hv : a.Valid (L.at i).G c j := hvp.1
  have hl : ∀ h, ValidPlan (L.at h) j c (a :: l) := fun h => VP.val (Mt.at L h) _ _ hvp
  obtain ⟨hs, hhs⟩ := hv.nonempty
  have hB' : ∀ h ∈ a.targets, B h j = A j ∧ B h ∈ SR03.Phi (L.at h) (fun c => K3 L c ∅) j (a :: l) c ∧ War (L.at h) (K3 L) c j (B h) := hB
  obtain ⟨y, W, hk, hm, u1, u2, u3, u4, -, -⟩ := CL ε1 ε2 J X (f1.trans_le x4) (f2.trans_le x4) (hJ.trans_le z1) (H hs) F (hM hs) (hf hs) hc hT (hF' hs) (hB' hs hhs).2.2 a l (hl hs) (hB' hs hhs).2.1
  -- averages
  have lone := hL.rule.lott.one _ _ _ _ hvp.1 hvp.2.1
  have lnn : ∀ h ∈ a.targets, 0 ≤ L.lot c j (a, tg) h := fun h hh => hL.rule.lott.nn _ _ _ _ _ hvp.1 hvp.2.1 hh
  have up : ∀ t T, (∀ h ∈ a.targets, B h t ≤ T) → A t ≤ T := fun t T hh => by
    rw [hsum t]
    calc _ ≤ ∑ h ∈ a.targets, L.lot c j (a, tg) h * T := Finset.sum_le_sum fun h h' => mul_le_mul_of_nonneg_left (hh h h') (lnn h h')
      _ = T := by rw [← Finset.sum_mul, lone, one_mul]
  have ti := stk_nonneg hv i
  have Cn : |J + stk a i - Js| < σ := by rw [abs_lt]; constructor <;> linarith
  have yn : |y| < σ := by linarith
  obtain ⟨y1, y2⟩ := abs_lt.1 yn
  obtain ⟨v1, -, -, R⟩ := VA ε1 ε2 J X y (by linarith) (by linarith) J0 (H hs) (hM hs) (hf hs) hc hT (hF' hs) (hl hs) (hB' hs hhs).2.1 (by linarith) (by linarith) u3 u4
  rw [(hB' hs hhs).1] at v1
  have opt : ∀ t' y', 0 ≤ t' → J + t' ≤ J2 → |y'| ≤ r → Fl γ (Af γ ε1 ε2) (Bf γ ε1 ε2) J (stk a i) y ≤ Fl γ (Af γ ε1 ε2) (Bf γ ε1 ε2) J t' y' := by
    intro t' y' a b c
    obtain ⟨a', ha, hB⟩ := plan t' y' a b c
    have := hA.ge (T := 1 - Fl γ (Af γ ε1 ε2) (Bf γ ε1 ε2) J t' y') ⟨a', [], ha, fun B hB' => (hB B hB').ge⟩
    linarith
  obtain ⟨w1, w2, w3⟩ := SW J (stk a i) y (by linarith) (by linarith) ti (by linarith) (by linarith) opt
  have CI := fun h (hh : h ∈ a.targets) => CI ε1 ε2 J X e10 (by linarith) e20 (by linarith) J0 (H h) (hM h) (hf h) hc hT (hF' h) (hl h) (hB' h hh).2.1 (J + stk a i) y rfl u3 u4 (by linarith) (by linarith) R
  have here : ∀ h ∈ a.targets, (L.at h).heir c j a = h := fun h hh => ite_eq_left hh
  obtain ⟨h₁, h₂, h₃, -, -, -, -⟩ := Bx (J + stk a i) y Cn yn
  have mη := min_le_left η (d / 2 * Js ^ γ); have mη' := min_le_right η (d / 2 * Js ^ γ)
  have Jd : (1 + d / 2) * Js ^ γ ≤ (1 + d) * J ^ γ := by
    have a := mul_le_mul_of_nonneg_left m7.le (by linarith : 0 ≤ 1 + d)
    have b : (1 + d / 2) * Js ^ γ ≤ (1 + d) * ((1 - d / 8) * Js ^ γ) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by nlinarith) jg.le
    linarith
  have T0 : 0 ≤ win (tullock γ) (stk a i) J := win_nonneg ti J0.le
  have T1 : win (tullock γ) (stk a i) J ≤ 1 := win_le_one ti J0
  have top : 0 ≤ (1 + d) * J ^ γ := by have := rpow_pos_of_pos J0 γ; positivity
  have fin : ∀ {x}, x < (1 + d / 2) * Js ^ γ → (1 - win (tullock γ) (stk a i) J) * x ≤ (1 + d) * J ^ γ := fun {x} hx => by
    rcases le_total 0 x with h | h
    · have := mul_le_of_le_one_left h (by linarith : 1 - win (tullock γ) (stk a i) J ≤ 1); linarith
    · have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1 - win (tullock γ) (stk a i) J) h; linarith
  refine ⟨⟨?_, ?_, ?_⟩, ?_, fun hJ' => ?_, fun hJ' hR => ?_⟩
  · -- the first leaf
    refine up k _ fun h hh => ?_
    have g := centre_k2 h0 h1 e10 e20 J0 (H h) (hM h) (hf h) hc hT (hF' h) (hl h) (hB' h hh).2.1 hk hm (by linarith)
    have dB : |1 / 2 - (J + stk a i) / 2 + y - 1 / 2| < r6 := by rw [abs_lt]; constructor <;> linarith
    have dB' : |1 / 2 - (J + stk a i) / 2 - y - 1 / 2| < r6 := by rw [abs_lt]; constructor <;> linarith
    obtain ⟨u1', u2'⟩ := XU _ ε1 dB e10 (by linarith)
    obtain ⟨u3', u4'⟩ := XU _ ε2 dB' e20 (by linarith)
    have l1 := lose_xq h0 h1 e10 (by linarith : ε1 ≤ 1 / 2 - (J + stk a i) / 2 + y)
    have l2 := lose_xq h0 h1 e20 (by linarith : ε2 ≤ 1 / 2 - (J + stk a i) / 2 - y)
    rw [← u3, add_sub_cancel_left, u3] at l1; rw [← u4, add_sub_cancel_left, u4] at l2
    rw [l1, l2] at g
    have ph1 := (ph_mem h0 h1 (y := ε1 + stk a k) ⟨by linarith, by linarith⟩)
    have dS := (DS ε2 e20 (by linarith)).1
    have hp : ph γ (ε1 + stk a k) ≤ 1 / 2 := ph_half h0 h1 (by linarith) (by linarith)
    refine g.trans ?_
    have a0 : xq γ (1 / 2 - (J + stk a i) / 2 - y) ε2 (ε2 ^ γ) ≤ 3 * d := u4'.trans (mul_le_mul (by linarith) dS.le e2g.le (by norm_num))
    have a1 := mul_le_mul u2' (by linarith : ph γ (ε1 + stk a k) + xq γ (1 / 2 - (J + stk a i) / 2 - y) ε2 (ε2 ^ γ) ≤ 1 / 2 + 3 * d) (by linarith [ph1.1]) (by positivity)
    have a2 : (2 * kk γ + d) * (1 / 2 + 3 * d) ≤ (kk γ + 2) / 3 + d := by nlinarith
    have := mul_le_mul_of_nonneg_right a2 e1g.le
    linarith
  · refine up m _ fun h hh => ?_
    have g := centre_k2 h0 h1 e20 e10 J0 (H h) (hM h) (hf h) hc hT (hF' h).swap' (hl h) (hB' h hh).2.1 hm hk (by linarith)
    have dB : |1 / 2 - (J + stk a i) / 2 + y - 1 / 2| < r6 := by rw [abs_lt]; constructor <;> linarith
    have dB' : |1 / 2 - (J + stk a i) / 2 - y - 1 / 2| < r6 := by rw [abs_lt]; constructor <;> linarith
    obtain ⟨u1', u2'⟩ := XU _ ε1 dB e10 (by linarith)
    obtain ⟨u3', u4'⟩ := XU _ ε2 dB' e20 (by linarith)
    have l1 := lose_xq h0 h1 e10 (by linarith : ε1 ≤ 1 / 2 - (J + stk a i) / 2 + y)
    have l2 := lose_xq h0 h1 e20 (by linarith : ε2 ≤ 1 / 2 - (J + stk a i) / 2 - y)
    rw [← u3, add_sub_cancel_left, u3] at l1; rw [← u4, add_sub_cancel_left, u4] at l2
    rw [l1, l2] at g
    have ph1 := (ph_mem h0 h1 (y := ε2 + stk a m) ⟨by linarith, by linarith⟩)
    have dS := (DS ε1 e10 (by linarith)).1
    have hp : ph γ (ε2 + stk a m) ≤ 1 / 2 := ph_half h0 h1 (by linarith) (by linarith)
    refine g.trans ?_
    have a0 : xq γ (1 / 2 - (J + stk a i) / 2 + y) ε1 (ε1 ^ γ) ≤ 3 * d := u2'.trans (mul_le_mul (by linarith) dS.le e1g.le (by norm_num))
    have a1 := mul_le_mul u4' (by linarith : ph γ (ε2 + stk a m) + xq γ (1 / 2 - (J + stk a i) / 2 + y) ε1 (ε1 ^ γ) ≤ 1 / 2 + 3 * d) (by linarith [ph1.1]) (by positivity)
    have a2 : (2 * kk γ + d) * (1 / 2 + 3 * d) ≤ (kk γ + 2) / 3 + d := by nlinarith
    have := mul_le_mul_of_nonneg_right a2 e2g.le
    linarith
  · refine up i _ fun h hh => ?_
    obtain ⟨c1, c2⟩ := CI h hh
    by_cases hi : i ∈ a.targets
    · obtain ⟨c2, c3, c4⟩ := c2 hi
      have mem := hF.targets hv hh
      simp only [mem_insert, mem_singleton] at mem
      rcases mem with e | e | e
      · rw [c2 (by rw [here h hh, e])]; exact fin (by linarith)
      · rw [c3 (by rw [here h hh, e])]; exact fin (by linarith)
      · rw [c4 (by rw [here h hh, e])]; exact fin (by linarith)
    · rcases c1 hi with e | e <;> rw [e] <;> linarith
  · rw [v1, show 1 - Fl γ (Af γ ε1 ε2) (Bf γ ε1 ε2) J (stk a i) y - (1 - Af γ ε1 ε2 J' y') = -(Fl γ (Af γ ε1 ε2) (Bf γ ε1 ε2) J (stk a i) y - Af γ ε1 ε2 J' y') by ring, abs_neg]
    exact w1
  · have t0 := w2 hJ'
    have hi : i ∉ a.targets := fun hi => by
      have := hv.pos i hi
      rw [stk, ite_eq_left hi] at t0; linarith
    refine up i _ fun h hh => ?_
    rcases (CI h hh).1 hi with e | e <;> rw [e] <;> linarith
  · obtain ⟨t0, w4, w5⟩ := w3 hJ'
    have hi : i ∈ a.targets := by
      by_contra hn; rw [stk, ite_eq_right hn] at t0; exact lt_irrefl _ t0
    have ht : a.targets = {i, k, m} := subset_antisymm (hF.targets hv) (insert_subset hi (insert_subset hk (singleton_subset_iff.2 hm)))
    have ei : a.stake i = stk a i := by rw [stk, ite_eq_left hi]
    have ek : a.stake k = stk a k := by rw [stk, ite_eq_left hk]
    have em : a.stake m = stk a m := by rw [stk, ite_eq_left hm]
    obtain ⟨l1, l2, l3⟩ := hR (a, tg) hvp.1 ht (by show a.stake i < a.stake k; rw [ei, ek]; linarith) (by show a.stake i < a.stake m; rw [ei, em]; linarith)
    have ci := ((CI i hi).2 hi).1 (here i hi); have ck := ((CI k hk).2 hi).2.1 (here k hk); have cm := ((CI m hm).2 hi).2.2 (here m hm)
    have e : A i = (1 - win (tullock γ) (stk a i) J) * Gq γ p0 pk pm ε1 ε2 (J + stk a i) y := by
      rw [hsum i, ht, sum_insert (by simp [hF.ik, hF.im]), sum_pair hF.km, l1, l2, l3, ci, ck, cm]; unfold Gq; ring
    rw [e]
    exact ⟨w4, w5⟩

end

end SR06
