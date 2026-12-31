/- SR06ZF: **the last ruler to be asked in a fork has no best plan**, under a lottery of nature for the heir (compare SR06T). -/
import SR06ZB
import SR06T

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SR06

open Real SR03 SR04 SR05
open SR01 hiding stk
open Set (Icc)

variable {γ : ℝ}

section
variable {V : Type} [Fintype V] [DecidableEq V] {L : LModel V} {M : Model V} {c : Config V} {o u s k m : V} {b : Act V} {l : List (Act V)} {A : V → ℝ} {δ U S Q R T Em Ep Eq : ℝ}

variable (h0 : 0 < γ) (h1 : γ < 1)
include h0 h1

/-- The three outcomes of an attack by `o`; when all is lost he gets nothing, whoever inherits. -/
theorem five_outL (hL : Lx γ L) (mt : Mt L M) (hc : Good c) (h : Five M c o u s k m δ U S Q R) (hv : VP L o c (b :: l))
    (hA : A ∈ SR06.Phi L (fun c => SR06.EqS L c ∅) o (b :: l) c) :
    ∃ v : Finset V → V → ℝ, (∀ W ⊆ b.1.targets, W ≠ ∅ → W ≠ b.1.targets → v W ∈ SR06.EqS L (after M c o b.1 W) ∅) ∧
      v b.1.targets ∈ SR06.Phi L (fun c => SR06.EqS L c ∅) o l (after M c o b.1 b.1.targets) ∧
      A o = win M.f (stk b.1 u) U * (1 - win M.f (stk b.1 s) S) * v {u} o + (1 - win M.f (stk b.1 u) U) * win M.f (stk b.1 s) S * v {s} o +
        win M.f (stk b.1 u) U * win M.f (stk b.1 s) S * v {u, s} o := by
  obtain ⟨v, h1', h2, h3⟩ := hA
  have ne := hv.1.nonempty
  have hz : M.f 0 = 0 := by rw [mt.f]; exact (hL.reg h0 h1).zero
  have hva : b.1.Valid M.G c o := by rw [mt.G]; exact hv.1
  set F := after M c o b.1 b.1.targets with hF
  have eF : F = aft c o b.1 (full o b.1) := after_full ne
  let KS : Config V → Set (V → ℝ) := fun c' => {w | (o ∉ c'.active → w o = 0) ∧ (o ∈ c'.active → c' ≠ F → w ∈ SR06.EqS L c' ∅) ∧ (c' = F → w ∈ SR06.Phi L (fun c => SR06.EqS L c ∅) o l F)}
  let v' : Finset V → V → ℝ := fun W => if W = ∅ then 0 else v (W, o)
  have actF : F.active = c.active \ b.1.targets := active_win hva subset_rfl ne
  have nF : ∀ W ⊆ b.1.targets, W ≠ b.1.targets → after M c o b.1 W ≠ F := by
    intro W hW e e'
    by_cases e0 : W = ∅
    · have := congrArg Config.active e'
      rw [e0, active_lose mt.heir hva, actF] at this
      have oF : o ∈ c.active \ b.1.targets := mem_sdiff.2 ⟨hva.active, fun h => (hva.nbr o h).1 rfl⟩
      rw [← this] at oF; simp at oF
    · have := congrArg Config.active e'
      rw [active_win hva hW (nonempty_of_ne_empty e0), actF] at this
      refine e (subset_antisymm hW fun t ht => ?_)
      by_contra hn
      have : t ∈ c.active \ b.1.targets := this ▸ mem_sdiff.2 ⟨(nbr_act (hva.nbr t ht)).2, hn⟩
      exact (mem_sdiff.1 this).2 ht
  have hP : (fun j => ∑ W ∈ b.1.targets.powerset, prob M c b.1 W * v' W j) ∈ SR03.Phi M KS o [b.1] c := by
    refine ⟨v', fun W hW e => ?_, ?_, fun j => rfl⟩
    · by_cases e0 : W = ∅
      · subst e0
        refine ⟨fun _ => by simp [v'], fun h => ?_, fun h => absurd h (nF _ hW e)⟩
        rw [active_lose mt.heir hva] at h; simp at h
      · refine ⟨fun h => ?_, fun _ _ => ?_, fun h => absurd h (nF _ hW e)⟩
        · rw [active_win hva hW (nonempty_of_ne_empty e0)] at h
          exact absurd (mem_sdiff.2 ⟨hva.active, fun h' => (hva.nbr o (hW h')).1 rfl⟩) h
        · simp only [v', e0, ite_false]
          have := h1' (W, o) (outs_win hW e0) fun h => e (congrArg Prod.fst h)
          rw [after_aft, ite_eq_right e0]; exact this
    · refine ⟨fun h => ?_, fun _ h => absurd rfl h, fun _ => ?_⟩
      · have oF : o ∈ F.active := by rw [actF]; exact mem_sdiff.2 ⟨hva.active, fun h => (hva.nbr o h).1 rfl⟩
        exact absurd oF h
      · simp only [v', ne.ne_empty, ite_false]; rw [eF]; exact h2
  have eA : A o = ∑ W ∈ b.1.targets.powerset, prob M c b.1 W * v' W o := by
    have dead : ∀ h ∈ b.1.targets, v (∅, h) o = 0 := fun h hh => by
      have o1 := outs_lose (i := o) hh
      exact eqS_dead hL.rule.lott _ _ (good_aft hc hv.1 o1) _ (h1' _ o1 fun e => ne.ne_empty (congrArg Prod.fst e).symm) _ (by rw [act_aft hv.1 o1]; simp)
    rw [h3 o, split_sum hv.1, ← add_sum_erase _ _ (empty_mem_powerset b.1.targets), sum_eq_zero fun h' hh' => by rw [dead h' hh', mul_zero]]
    congr 1
    · simp [v']
    · exact sum_congr rfl fun W hW => by rw [mt.pr (i := o)]; simp [v', (mem_erase.1 hW).1]
  obtain ⟨w, w1, w2, w3, w4⟩ := phi_ext (l := []) hz (h.targets hva) hP
  refine ⟨w, fun W hW e0 e => ?_, (w2 : w b.1.targets ∈ KS F).2.2 rfl, ?_⟩
  · refine (w1 W hW e).2.1 ?_ (nF W hW e)
    rw [active_win hva hW (nonempty_of_ne_empty e0)]
    exact mem_sdiff.2 ⟨hva.active, fun h' => (hva.nbr o (hW h')).1 rfl⟩
  · have z0 : w ∅ o = 0 := (w1 ∅ (empty_subset _) ne.ne_empty.symm).1 (by rw [active_lose mt.heir hva]; simp)
    rw [eA, w4 o, pz_two _ _ h.us, z0]
    simp only [pw, h.ru, h.rs]
    ring

set_option maxHeartbeats 1000000 in
/-- `P1 z v`: what is known about the payoff `v` of `o` when `z` has beaten `u` and the rest has lost against `s`; `P2 z v`: the other way round. -/
theorem fork_noneL {P1 P2 : ℝ → ℝ → Prop} (hL : Lx γ L) (hc : Good c) (h : Five (L.at o) c o u s k m δ U S Q R) (hT1 : total c = 1)
    (δ0 : 0 < δ) (U0 : 0 < U) (S0 : 0 < S) (RR : Al (tullock γ) (1 - Q - R) Q R Em Ep Eq) (V0 : 0 ≤ Em)
    (T1 : δ < T) (T2 : win (tullock γ) δ S < T) (T3 : win (tullock γ) δ U * win (tullock γ) (U + δ) S < T)
    (T4 : ∀ z v1 v2 v3, 0 ≤ z → z ≤ δ → v3 ≤ Em → P1 z v1 → P2 z v2 → vl γ U S z (δ - z) v1 v2 v3 < T) (T5 : ∀ v1, P1 δ v1 → win (tullock γ) δ U * v1 < T)
    (T6 : ∀ t < T, ∃ z, 0 < z ∧ z < δ ∧ ∀ v1 v2, P1 z v1 → P2 z v2 → t ≤ vl γ U S z (δ - z) v1 v2 Em)
    (Hu : ∀ a : Attack V, a.Valid L.G c o → u ∈ a.targets → ∀ v ∈ SR06.EqS L (after (L.at o) c o a {u}) ∅, P1 (stk a u) (v o))
    (Hs : ∀ a : Attack V, a.Valid L.G c o → s ∈ a.targets → ∀ v ∈ SR06.EqS L (after (L.at o) c o a {s}) ∅, P2 (stk a u) (v o)) : SR06.EqS L c {u, s, k, m} = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro w hw
  obtain ⟨M, eM⟩ : ∃ M, M = L.at o := ⟨_, rfl⟩
  have H : Sys M (K3 L) := eM ▸ hL.sys h0 h1 o
  have hM : Nice M := eM ▸ hL.nice h0 h1 o
  have mt : Mt L M := eM ▸ Mt.at L o
  have hf : M.f = tullock γ := by rw [mt.f]; exact hL.f
  have c5 : c.active.card ≤ 5 := by rw [h.act]; exact Finset.card_le_five
  rw [← eM] at h Hu Hs
  rw [← mt.G] at Hu Hs
  have tot : δ + U + S + Q + R = 1 := by
    have : total c = ∑ j ∈ c.active, c.res j := (sum_subset (subset_univ _) fun x _ hx => hc.zero x hx).symm
    rw [hT1, h.act, sum_insert (by simp [h.ou, h.os, h.ok, h.om]), sum_insert (by simp [h.us, h.uk, h.um]), sum_insert (by simp [h.sk, h.sm]), sum_pair h.km,
      h.ro, h.ru, h.rs, h.rk, h.rm] at this; linarith
  have totA : ∀ {a : Attack V} {W}, a.Valid M.G c o → W ⊆ a.targets → total (after M c o a W) = 1 := fun hv hW => by
    rw [← hT1]; exact total_after hv hW
  have gd : ∀ {a : Attack V} {W}, a.Valid M.G c o → W ⊆ a.targets → Good (after M c o a W) := fun hv hW => hc.after hM.heir hv hW
  have RA := RR
  rw [← hf] at RA
  -- every plan stays below `T`
  have card : ∀ {a : Attack V} {W}, a.Valid M.G c o → W ⊆ a.targets → W.Nonempty → (after M c o a W).active.card + W.card ≤ 5 := fun hv hW hn => by
    rw [active_win hv hW hn]
    have := card_sdiff_add_card_eq_card (hW.trans fun t ht => (nbr_act (hv.nbr t ht)).2)
    omega
  have bad : ∀ b l, VP L o c (b :: l) → ∀ A ∈ SR06.Phi L (fun c => SR06.EqS L c ∅) o (b :: l) c, A o < T := by
    rintro ⟨a, tg⟩ l hvp A hA
    have hv : a.Valid M.G c o := by rw [mt.G]; exact hvp.1
    obtain ⟨v, b1', b2', E⟩ := five_outL h0 h1 hL mt hc h hvp hA
    have sum := stk_sum hv (h.targets hv)
    rw [sum_pair h.us, h.ro] at sum
    have z0 := stk_nonneg hv u
    have y0 := stk_nonneg hv s
    have es : stk a s = δ - stk a u := by linarith
    rw [hf] at E
    have wz : ∀ y : ℝ, win (tullock γ) 0 y = 0 := fun y => by rw [twin, zero_rpow h0.ne', zero_div]
    by_cases hu : u ∈ a.targets
    · have su := singleton_subset_iff.2 hu
      have fu := (h.one_u hv hu).cong (J' := 1 - (U + stk a u) - Q - R) (I' := U + stk a u) (by linarith) (by ring) rfl rfl
      by_cases hs : s ∈ a.targets
      · have ss := singleton_subset_iff.2 hs
        have cu : ({u} : Finset V) ≠ a.targets := fun e => by rw [← e, mem_singleton] at hs; exact h.us hs.symm
        have cs : ({s} : Finset V) ≠ a.targets := fun e => by rw [← e, mem_singleton] at hu; exact h.us hu
        have ta : a.targets = {u, s} := subset_antisymm (h.targets hv) (insert_subset hu ss)
        have v3 : v {u, s} o ≤ Em := by
          have hv2 : VP L o (after M c o a a.targets) l := by rw [after_full hv.nonempty]; exact hvp.2.2
          have g2 := gd hv subset_rfl
          have c2 : (after M c o a a.targets).active.card ≤ 3 := by
            have := card hv subset_rfl hv.nonempty; rw [ta, card_pair h.us] at this; rw [ta]; omega
          have := row_exact H hM g2 (by rw [ta]; exact (h.both hv hu hs).cong (X' := 1 - Q - R) (by linarith) rfl rfl) RA (VP.val mt _ _ hv2)
            (phi_low hL.rule (hL.reg h0 h1) (hL.poor h0 h1) hL.conn mt l _ g2 c2 hv2 _ b2')
          rw [ta] at this; exact this.1
        rw [E, es]
        exact T4 (stk a u) (v {u} o) (v {s} o) (v {u, s} o) z0 (by linarith) v3 (Hu a hv hu _ (b1' _ su (singleton_nonempty u).ne_empty cu)) (Hs a hv hs _ (b1' _ ss (singleton_nonempty s).ne_empty cs))
      · have sz : stk a s = 0 := by rw [stk, ite_eq_right hs]
        have xu : stk a u = δ := by linarith
        have ta : a.targets = {u} := by
          refine subset_antisymm (fun t ht => ?_) su
          have := h.targets hv ht
          simp only [mem_insert, mem_singleton] at this ⊢
          exact this.resolve_right fun e => hs (e ▸ ht)
        rw [E, sz, wz, xu]
        rw [xu] at fu
        rcases l with _ | ⟨a', l⟩
        · have hK : v {u} ∈ SR06.EqS L (after M c o a {u}) ∅ := by have := b2'; rw [ta] at this; exact this
          have := T5 (v {u} o) (by have := Hu a hv hu _ hK; rwa [xu] at this)
          linarith
        · have hv2 : VP L o (after M c o a {u}) (a' :: l) := by
            have : VP L o (after M c o a a.targets) (a' :: l) := by rw [after_full hv.nonempty]; exact hvp.2.2
            rwa [ta] at this
          have b3 : v {u} ∈ SR06.Phi L (fun c => SR06.EqS L c ∅) o (a' :: l) (after M c o a {u}) := by have := b2'; rw [ta] at this; exact this
          have hl' : ValidPlan M o (after M c o a {u}) (a'.1 :: l.map Prod.fst) := VP.val mt _ _ hv2
          have c2 : (after M c o a {u}).active.card ≤ 4 := by have := card hv su (singleton_nonempty u); rw [card_singleton] at this; omega
          have b2'' : v {u} ∈ SR03.Phi M (fun c' => K3 L c' ∅) o (a'.1 :: l.map Prod.fst) (after M c o a {u}) := by
            rw [eM] at b3 hv2 c2 ⊢
            exact hL.one h0 h1 (eM ▸ gd hv su) c2 hv2 b3 (by have := (fu.leaf_targets (by rw [mt.G]; rw [← eM] at hv2; exact hv2.1)).1; exact this) o
          obtain ⟨v1, v0, w1, w0, e⟩ := fu.leaf_phi hl'.1 b2''
          have gu := gd hv su
          have lv := fu.leaf_targets hl'.1
          have z : v0 o = 0 := by
            refine H.zero hM.heir _ ∅ _ w0 ?_
            rw [active_lose hM.heir hl'.1]; simp
          have w2 : v1 o ≤ 1 := by
            have := (H.phi_box hM (gu.after hM.heir hl'.1 subset_rfl) hl'.2.2 (by rw [lv.1]; exact w1) o).2
            refine this.trans (le_of_eq ?_)
            have := total_after hl'.1 (subset_rfl : a'.1.targets ⊆ a'.1.targets)
            exact this.trans (totA hv su)
          have w3 : v {u} o ≤ win (tullock γ) (U + δ) S := by
            rw [e o, z, hf, show 1 - (U + δ) - Q - R = S by linarith]
            have := mul_le_mul_of_nonneg_left w2 (win_nonneg (γ := γ) (by linarith : 0 ≤ U + δ) S0.le)
            linarith
          have := mul_le_mul_of_nonneg_left w3 (win_nonneg (γ := γ) δ0.le U0.le)
          linarith
    · have xu : stk a u = 0 := by rw [stk, ite_eq_right hu]
      have hs : s ∈ a.targets := by
        obtain ⟨t, ht⟩ := hv.nonempty
        have := h.targets hv ht
        simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl
        · exact absurd ht hu
        · exact ht
      have ta : a.targets = {s} := by
        refine subset_antisymm (fun t ht => ?_) (singleton_subset_iff.2 hs)
        have := h.targets hv ht
        simp only [mem_insert, mem_singleton] at this ⊢
        exact this.resolve_left fun e => hu (e ▸ ht)
      have v1 : v {s} o ≤ 1 := by
        have hv2 : VP L o (after M c o a a.targets) l := by rw [after_full hv.nonempty]; exact hvp.2.2
        have bx := fun c' g' (_ : c'.active.card < (after M c o a a.targets).active.card) => SR06.eqS_box hL.rule.lott (hL.reg h0 h1) c' ∅ g'
        have := (SR06.phi_box hL.rule.lott (hL.reg h0 h1) l _ bx (fun _ => SR06.eqS_box hL.rule.lott (hL.reg h0 h1) _ ∅ (gd hv subset_rfl)) (gd hv subset_rfl) hv2 _ b2' o).2
        rw [ta] at this
        exact this.trans (le_of_eq (totA hv (singleton_subset_iff.2 hs)))
      rw [E, xu, wz, es, xu, sub_zero]
      have := mul_le_mul_of_nonneg_left v1 (win_nonneg (γ := γ) δ0.le S0.le)
      linarith
  -- some plan comes as close to `T` as one likes
  have good : ∀ t < T, ∃ b l, VP L o c (b :: l) ∧ ∀ A ∈ SR06.Phi L (fun c => SR06.EqS L c ∅) o (b :: l) c, t ≤ A o := by
    intro t ht
    obtain ⟨x, x0, xd, Z⟩ := T6 t ht
    obtain ⟨a, hl, eu, es, hu, hs⟩ := h.plan hM (z := x) (x := δ - x) (by linarith) (by linarith) (by ring)
    have hv := hl.1
    have su := singleton_subset_iff.2 hu
    have ss := singleton_subset_iff.2 hs
    have ta : a.targets = {u, s} := subset_antisymm (h.targets hv) (insert_subset hu ss)
    have rw3 : Row M (after M c o a a.targets) o k m (1 - Q - R) Q R := by
      rw [ta]; exact (h.both hv hu hs).cong (X' := 1 - Q - R) (by linarith) rfl rfl
    obtain ⟨b, hb', hB⟩ := row_best H hM (gd hv subset_rfl) rw3 RA
    have hl2 : ValidPlan M o c [a, b] := ⟨hv, hl.2.1, hb'⟩
    obtain ⟨l2, e2, hvp⟩ := val_VP hL.rule mt _ _ hl2
    obtain ⟨⟨a', tg⟩, l3, rfl⟩ : ∃ b l3, l2 = b :: l3 := by cases l2 with
      | nil => simp at e2
      | cons b l3 => exact ⟨b, l3, rfl⟩
    simp only [List.map_cons, List.cons.injEq] at e2
    obtain ⟨rfl, e3⟩ := e2
    refine ⟨(a', tg), l3, hvp, fun A hA => ?_⟩
    rename' a' => a
    obtain ⟨v, b1', b2', E⟩ := five_outL h0 h1 hL mt hc h hvp hA
    have hv2 : VP L o (after M c o a a.targets) l3 := by rw [after_full hv.nonempty]; exact hvp.2.2
    have c2 : (after M c o a a.targets).active.card ≤ 3 := by
      have := card hv subset_rfl hv.nonempty; rw [ta, card_pair h.us] at this; rw [ta]; omega
    replace b2' := phi_low hL.rule (hL.reg h0 h1) (hL.poor h0 h1) hL.conn mt l3 _ (gd hv subset_rfl) c2 hv2 _ b2'
    rw [e3] at b2'
    have cu : ({u} : Finset V) ≠ a.targets := fun e => by rw [← e, mem_singleton] at hs; exact h.us hs.symm
    have cs : ({s} : Finset V) ≠ a.targets := fun e => by rw [← e, mem_singleton] at hu; exact h.us hu
    have k1 := Hu a hv hu _ (b1' _ su (singleton_nonempty u).ne_empty cu)
    have k2 := Hs a hv hs _ (b1' _ ss (singleton_nonempty s).ne_empty cs)
    rw [eu] at k1 k2
    have k3 : v {u, s} o = Em := by have := hB _ b2'; rw [ta] at this; exact this
    have := Z _ _ k1 k2
    rw [E, hf, eu, es, k3]; exact this
  -- the last ruler to be asked
  have e : c.active \ {u, s, k, m} = {o} := by
    rw [h.act]; ext t; simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; tauto
    · rintro rfl; exact ⟨Or.inl rfl, by simp [h.ou, h.os, h.ok, h.om]⟩
  obtain ⟨D, -, d2⟩ := step_L hw (by rw [e]; simp)
  have hD := d2 o (by rw [e]; simp)
  have fin : c.active \ insert o {u, s, k, m} = ∅ := by rw [h.act]; exact Finset.sdiff_self _
  have W := opt_war (T := (δ + T) / 2) hD (fun w hw => by rw [(SR06.EqS_done fin).1 hw, h.ro]; linarith) (good _ (by linarith))
  obtain ⟨⟨a, l, hl, hA'⟩, -⟩ := id W
  have lt := bad a l hl _ hA'
  have := W.ge (good ((D o o + T) / 2) (by linarith))
  linarith

end

end SR06
