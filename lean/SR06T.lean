/- SR06T: **the last ruler to be asked in a fork has no best plan**, whichever of his two fronts carries the jump, and for leaves of any size. -/
import SR05W
import SR05Y
import SR04AN

open Finset

set_option linter.unusedSectionVars false

namespace SR06

open Real SR03 SR04 SR05
open SR01 hiding stk
open Set (Icc)

variable {γ : ℝ}

section
variable {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c : Config V} {o u s k m : V} {K : Config V → Finset V → Set (V → ℝ)} {a : Attack V}
  {l : List (Attack V)} {A : V → ℝ} {δ U S Q R T Em Ep Eq : ℝ}

/-- The three outcomes of an attack by `o`. -/
theorem five_out2 (H : Sys M K) (hM : Nice M) (hc : Good c) (h : Five M c o u s k m δ U S Q R) (hl : ValidPlan M o c (a :: l))
    (hA : A ∈ Phi M (fun c' => K c' ∅) o (a :: l) c) :
    ∃ v : Finset V → V → ℝ, (∀ W ⊆ a.targets, W ≠ a.targets → v W ∈ K (after M c o a W) ∅) ∧ v a.targets ∈ Phi M (fun c' => K c' ∅) o l (after M c o a a.targets) ∧
      A o = win M.f (stk a u) U * (1 - win M.f (stk a s) S) * v {u} o + (1 - win M.f (stk a u) U) * win M.f (stk a s) S * v {s} o +
        win M.f (stk a u) U * win M.f (stk a s) S * v {u, s} o := by
  obtain ⟨v, h1, h2, h3, h4⟩ := phi_ext (l := l) hM.zero (h.targets hl.1) hA
  refine ⟨v, h1, h2, ?_⟩
  have v0 : v ∅ o = 0 := by
    refine H.zero hM.heir _ ∅ _ (h1 ∅ (empty_subset _) hl.1.nonempty.ne_empty.symm) ?_
    rw [active_lose hM.heir hl.1]; simp
  rw [h4 o, pz_two _ _ h.us, v0]
  simp only [pw, h.ru, h.rs]
  ring

variable (h0 : 0 < γ) (h1 : γ < 1)
include h0 h1

set_option maxHeartbeats 1000000 in
/-- `P1 z v`: what is known about the payoff `v` of `o` when `z` has beaten `u` and the rest has lost against `s`; `P2 z v`: the other way round. -/
theorem fork_none {P1 P2 : ℝ → ℝ → Prop} (H : Sys M K) (F : Full K) (hM : Nice M) (hf : M.f = tullock γ) (h : Five M c o u s k m δ U S Q R) (hT1 : total c = 1)
    (δ0 : 0 < δ) (U0 : 0 < U) (S0 : 0 < S) (RR : Al (tullock γ) (1 - Q - R) Q R Em Ep Eq) (V0 : 0 ≤ Em)
    (T1 : δ < T) (T2 : win (tullock γ) δ S < T) (T3 : win (tullock γ) δ U * win (tullock γ) (U + δ) S < T)
    (T4 : ∀ z v1 v2 v3, 0 ≤ z → z ≤ δ → v3 ≤ Em → P1 z v1 → P2 z v2 → vl γ U S z (δ - z) v1 v2 v3 < T) (T5 : ∀ v1, P1 δ v1 → win (tullock γ) δ U * v1 < T)
    (T6 : ∀ t < T, ∃ z, 0 < z ∧ z < δ ∧ ∀ v1 v2, P1 z v1 → P2 z v2 → t ≤ vl γ U S z (δ - z) v1 v2 Em)
    (Hu : ∀ a, a.Valid M.G c o → u ∈ a.targets → ∀ v ∈ K (after M c o a {u}) ∅, P1 (stk a u) (v o))
    (Hs : ∀ a, a.Valid M.G c o → s ∈ a.targets → ∀ v ∈ K (after M c o a {s}) ∅, P2 (stk a u) (v o)) : K c {u, s, k, m} = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro w hw
  have hc := H.good _ _ _ hw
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
  have bad : ∀ a l, ValidPlan M o c (a :: l) → ∀ A ∈ Phi M (fun c' => K c' ∅) o (a :: l) c, A o < T := by
    intro a l hl A hA
    have hv := hl.1
    obtain ⟨v, b1', b2', E⟩ := five_out2 H hM hc h hl hA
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
          have := row_exact H hM (gd hv subset_rfl) (by rw [ta]; exact (h.both hv hu hs).cong (X' := 1 - Q - R) (by linarith) rfl rfl) RA hl.2.2 b2'
          rw [ta] at this; exact this.1
        rw [E, es]
        exact T4 (stk a u) (v {u} o) (v {s} o) (v {u, s} o) z0 (by linarith) v3 (Hu a hv hu _ (b1' _ su cu)) (Hs a hv hs _ (b1' _ ss cs))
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
        · have hK : v {u} ∈ K (after M c o a {u}) ∅ := by have := b2'; rw [ta] at this; exact this
          have := T5 (v {u} o) (by have := Hu a hv hu _ hK; rwa [xu] at this)
          linarith
        · have hl' : ValidPlan M o (after M c o a {u}) (a' :: l) := by have := hl.2.2; rw [ta] at this; exact this
          have b2'' : v {u} ∈ Phi M (fun c' => K c' ∅) o (a' :: l) (after M c o a {u}) := by have := b2'; rw [ta] at this; exact this
          obtain ⟨v1, v0, w1, w0, e⟩ := fu.leaf_phi hl'.1 b2''
          have gu := gd hv su
          have lv := fu.leaf_targets hl'.1
          have z : v0 o = 0 := by
            refine H.zero hM.heir _ ∅ _ w0 ?_
            rw [active_lose hM.heir hl'.1]; simp
          have w2 : v1 o ≤ 1 := by
            have := (H.phi_box hM (gu.after hM.heir hl'.1 subset_rfl) hl'.2.2 (by rw [lv.1]; exact w1) o).2
            refine this.trans (le_of_eq ?_)
            have := total_after hl'.1 (subset_rfl : a'.targets ⊆ a'.targets)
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
        have := (H.phi_box hM (gd hv subset_rfl) hl.2.2 b2' o).2
        rw [ta] at this
        exact this.trans (le_of_eq (totA hv (singleton_subset_iff.2 hs)))
      rw [E, xu, wz, es, xu, sub_zero]
      have := mul_le_mul_of_nonneg_left v1 (win_nonneg (γ := γ) δ0.le S0.le)
      linarith
  -- some plan comes as close to `T` as one likes
  have good : ∀ t < T, ∃ a l, ValidPlan M o c (a :: l) ∧ ∀ A ∈ Phi M (fun c' => K c' ∅) o (a :: l) c, t ≤ A o := by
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
    refine ⟨a, [b], hl2, fun A hA => ?_⟩
    obtain ⟨v, b1', b2', E⟩ := five_out2 H hM hc h hl2 hA
    have cu : ({u} : Finset V) ≠ a.targets := fun e => by rw [← e, mem_singleton] at hs; exact h.us hs.symm
    have cs : ({s} : Finset V) ≠ a.targets := fun e => by rw [← e, mem_singleton] at hu; exact h.us hu
    have k1 := Hu a hv hu _ (b1' _ su cu)
    have k2 := Hs a hv hs _ (b1' _ ss cs)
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
  obtain ⟨D, -, d2⟩ := H.step c _ w hw (by rw [e]; simp)
  have hD := d2 o (by rw [e]; simp)
  have fin : c.active \ insert o {u, s, k, m} = ∅ := by rw [h.act]; exact Finset.sdiff_self _
  obtain ⟨-, -, A, hA, -⟩ := Ask.war hD (T := (δ + T) / 2) (fun w hw => by rw [H.done _ _ _ hw fin, h.ro]; linarith) (good _ (by linarith))
  obtain ⟨⟨a, l, hl, hA'⟩, -⟩ := id hA
  have lt := bad a l hl A hA'
  obtain ⟨a', l', hl', g⟩ := good ((A o + T) / 2) (by linarith)
  have := hA.ge hl' g
  linarith

end

end SR06
