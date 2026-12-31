/- SR06ZC: **everybody attacks at once in the star**, for every lottery of nature that chooses the heir of a totally defeated ruler (compare SR06M). -/
import SR06ZB

open Finset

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

set_option maxHeartbeats 1000000 in
theorem star_allL {d : ℝ} (d0 : 0 < d) (hd : 40 * d ≤ 1 - kk γ) : ∃ ρ > 0, ∀ I Q S : ℝ, 0 < I → I < ρ → 0 < Q → Q < ρ → 0 < S → S < ρ → |I ^ γ / Q ^ γ - b0 γ| < ρ → |S ^ γ - Q ^ γ| ≤ ρ * Q ^ γ →
    ∀ {V : Type} [Fintype V] [DecidableEq V] {L : LModel V} {c : Config V} {i j k m : V} {X : ℝ} {w : V → ℝ}, Lx γ L → Good c → total c = 1 → Fan (L.at i) c j i k m X I Q S →
      (∀ A, WarL L c j A → A k ≤ ((kk γ + 2) / 3 + d) * Q ^ γ ∧ A m ≤ ((kk γ + 2) / 3 + d) * S ^ γ ∧ A i ≤ (1 + d) * I ^ γ) →
      (∃ b l, VP L j c (b :: l) ∧ ∀ A ∈ SR06.Phi L (fun c => SR06.EqS L c ∅) j (b :: l) c, 1 - A j ≤ (2 * kk γ + d) * Q ^ γ) → w ∈ SR06.EqS L c ∅ →
      ∃ D, WarL L c j D ∧ 4 * w i = D i + (own γ I Q S + oth γ Q I S + oth γ S I Q) ∧ 4 * w j = D j + (mid γ I Q S + mid γ Q I S + mid γ S I Q) ∧
        4 * w k = D k + (oth γ I Q S + own γ Q I S + oth γ S Q I) := by
  have k0 := kk_pos (γ := γ); have k1 := kk_lt h1; have k2 := kk_half h0
  have bp := b0_pos h0 h1
  have b1 : b0 γ ≤ 1 := by have q := sq_nonneg (Ph γ cc); unfold b0; linarith
  have d1 : d ≤ 1 / 16 := by linarith
  obtain ⟨r1, hr1, N⟩ := leaf_num h0 h1 (β := b0 γ / 4) (by positivity) d0 d1
  obtain ⟨r4, hr4, D⟩ := dust_small h0 h1 d0
  refine ⟨min (min r1 r4) (d * b0 γ / 4), by positivity, fun I Q S hI hIr hQ hQr hS hSr hw hs V _ _ L c i j k m X w hL hc hT h cen CB hK => ?_⟩
  have H := hL.sys h0 h1 i; have F := hL.full h0 h1; have hM := hL.nice h0 h1 i
  have hf : (L.at i).f = tullock γ := hL.f
  have card4 : c.active.card ≤ 4 := by rw [h.act]; exact card_le_four
  have m1 := (min_le_left (min r1 r4) (d * b0 γ / 4)).trans (min_le_left _ _); have m2 := (min_le_left (min r1 r4) (d * b0 γ / 4)).trans (min_le_right _ _)
  have m3 := min_le_right (min r1 r4) (d * b0 γ / 4)
  have db : d * b0 γ ≤ d := mul_le_of_le_one_right d0.le b1
  have t1 : X + I + Q + S = 1 := by rw [← hT]; exact (h.sumR hc).symm
  have pp := rpow_pos_of_pos hQ γ
  have xp := rpow_pos_of_pos hI γ
  have sp := rpow_pos_of_pos hS γ
  obtain ⟨w1, w2⟩ := abs_lt.1 hw
  have τ1 : b0 γ * (1 - d / 4) * Q ^ γ < I ^ γ := (lt_div_iff₀ pp).1 (by linarith)
  have τ2 : I ^ γ < b0 γ * (1 + d / 4) * Q ^ γ := (div_lt_iff₀ pp).1 (by linarith)
  obtain ⟨u1, u2⟩ := abs_le.1 (hs.trans (mul_le_mul_of_nonneg_right (m3.trans (by linarith : d * b0 γ / 4 ≤ d / 4)) pp.le))
  have de := mul_pos d0 pp
  have dt := mul_pos d0 xp
  have ds := mul_pos d0 sp
  have dq : d * Q ^ γ ≤ 1 / 16 * Q ^ γ := mul_le_mul_of_nonneg_right d1 pp.le
  have bq : b0 γ * Q ^ γ ≤ 1 * Q ^ γ := mul_le_mul_of_nonneg_right b1 pp.le
  have bx : b0 γ * I ^ γ ≤ 1 * I ^ γ := mul_le_mul_of_nonneg_right b1 xp.le
  have bs : b0 γ * S ^ γ ≤ 1 * S ^ γ := mul_le_mul_of_nonneg_right b1 sp.le
  have bdq : 0 < b0 γ * Q ^ γ := mul_pos bp pp
  have bdq' : b0 γ * Q ^ γ * d ≤ b0 γ * Q ^ γ * (1 / 16) := mul_le_mul_of_nonneg_left d1 bdq.le
  have sb : b0 γ * S ^ γ ≤ b0 γ * (Q ^ γ * 2) := mul_le_mul_of_nonneg_left (by linarith) bp.le
  -- the three attacks from outside
  obtain ⟨Ci, Wi⟩ := N I Q S hI (by linarith) hQ (by linarith) hS (by linarith) (by linarith) (by linarith) H hM hf hc hT h
  obtain ⟨Ck, Wk⟩ := N Q I S hQ (by linarith) hI (by linarith) hS (by linarith) (by linarith) (by linarith) H hM hf hc hT h.swap
  obtain ⟨Cm, Wm⟩ := N S I Q hS (by linarith) hI (by linarith) hQ (by linarith) (by linarith) (by linarith) H hM hf hc hT h.swap'.swap
  obtain ⟨-, Wm2⟩ := N S Q I hS (by linarith) hQ (by linarith) hI (by linarith) (by linarith) (by linarith) H hM hf hc hT h.swap'.swap.swap'
  have ti : ∀ a : Attack V, a.Valid L.G c i → a.targets = {j} := fun a ha => (h.leaf_targets ha).1
  have tk : ∀ a : Attack V, a.Valid L.G c k → a.targets = {j} := fun a ha => (h.swap.leaf_targets ha).1
  have tm : ∀ a : Attack V, a.Valid L.G c m → a.targets = {j} := fun a ha => (h.swap'.swap.leaf_targets ha).1
  replace Ci := hL.can_leaf h0 h1 hc card4 ti i Ci; replace Ck := hL.can_leaf h0 h1 hc card4 tk i Ck; replace Cm := hL.can_leaf h0 h1 hc card4 tm i Cm
  replace Wi := fun A hA => Wi A (hL.leaf h0 h1 hc card4 ti i hA); replace Wk := fun A hA => Wk A (hL.leaf h0 h1 hc card4 tk i hA)
  replace Wm := fun A hA => Wm A (hL.leaf h0 h1 hc card4 tm i hA); replace Wm2 := fun A hA => Wm2 A (hL.leaf h0 h1 hc card4 tm i hA)
  set κ' := (kk γ + 2) / 3 with hκ'
  have κe : κ' ≤ 1 - 40 / 3 * d := by rw [hκ']; linarith
  have κl : 1 / 2 < κ' - 4 * d := by rw [hκ']; linarith
  have κ0 : 0 < κ' + d := by linarith
  have mull : ∀ {a b x : ℝ}, 0 < x → a ≤ b → a * x ≤ b * x := fun hx h => mul_le_mul_of_nonneg_right h hx.le
  -- a small ruler never waits
  have bk : ∀ P, {k} ⊆ P → ∀ w ∈ SR06.EqS L c P, w k ≤ (κ' + d) * Q ^ γ := by
    refine bound_L (by rw [h.rk]; have := mull pp (by linarith : d ≤ κ' + d); have := (D Q hQ (by linarith)).2; linarith) fun s hs hsk A hA => ?_
    rw [h.act] at hs; simp only [mem_insert, mem_singleton] at hs hsk
    rcases hs with rfl | rfl | rfl | rfl
    · exact (cen A hA).1
    · exact (Wi A hA).2.1
    · exact absurd rfl hsk
    · exact (Wm A hA).2.2.1
  have bm : ∀ P, {m} ⊆ P → ∀ w ∈ SR06.EqS L c P, w m ≤ (κ' + d) * S ^ γ := by
    refine bound_L (by rw [h.rm]; have := mull sp (by linarith : d ≤ κ' + d); have := (D S hS (by linarith)).2; linarith) fun s hs hsk A hA => ?_
    rw [h.act] at hs; simp only [mem_insert, mem_singleton] at hs hsk
    rcases hs with rfl | rfl | rfl | rfl
    · exact (cen A hA).2.1
    · exact (Wi A hA).2.2.1
    · exact (Wk A hA).2.2.1
    · exact absurd rfl hsk
  have gap : ∀ {x : ℝ}, 0 < x → (κ' + d) * x < x * (1 - 4 * d) := fun {x} hx => by
    have := mul_lt_mul_of_pos_right (by linarith : κ' + d < 1 - 4 * d) hx; linarith
  have fk : ∀ P D, D ∈ SR06.Opt L (fun c => SR06.EqS L c ∅) (SR06.EqS L c (insert k P)) k c → WarL L c k D := fun P D hD =>
    opt_war hD (fun w hw => (bk _ (singleton_subset_iff.2 (mem_insert_self _ _)) w hw).trans_lt (gap pp)) Ck
  have fm : ∀ P D, D ∈ SR06.Opt L (fun c => SR06.EqS L c ∅) (SR06.EqS L c (insert m P)) m c → WarL L c m D := fun P D hD =>
    opt_war hD (fun w hw => (bm _ (singleton_subset_iff.2 (mem_insert_self _ _)) w hw).trans_lt (gap sp)) Cm
  -- the third neighbour does not wait either
  have bi : ∀ P, ∅ ⊆ P → i ∈ P → ∀ w ∈ SR06.EqS L c P, w i ≤ (1 + d) * I ^ γ := by
    intro P _ hi
    refine bound_L (R := {i}) (by rw [h.ri]; have := mull xp (by linarith : d ≤ 1 + d); have := (D I hI (by linarith)).2; linarith) (fun s hs hsk A hA => ?_) P (singleton_subset_iff.2 hi)
    have wide : (κ' + d) * I ^ γ ≤ (1 + d) * I ^ γ := mull xp (by linarith)
    rw [h.act] at hs; simp only [mem_insert, mem_singleton] at hs hsk
    rcases hs with rfl | rfl | rfl | rfl
    · exact (cen A hA).2.2
    · exact absurd rfl hsk
    · exact (Wk A hA).2.1.trans wide
    · exact (Wm A hA).2.1.trans wide
  have ki : ∀ D, WarL L c k D → D i ≤ (κ' + d) * I ^ γ := fun D hD => (Wk D hD).2.1
  have mi : ∀ D, WarL L c m D → D i ≤ (κ' + d) * I ^ γ := fun D hD => (Wm D hD).2.1
  have wi1 : ∀ w ∈ SR06.EqS L c {i}, w i < I ^ γ * (1 - 4 * d) := by
    intro w hw
    obtain ⟨n, cd, sm⟩ := h.swap.sum3 fun _ => (0:ℝ)
    obtain ⟨D', s1, s2⟩ := step_L hw n
    have s3 := s1 i
    rw [cd, (h.swap.sum3 fun r => D' r i).2.2] at s3
    have aj : D' j i ≤ (1 + d) * I ^ γ :=
      opt_hull (s2 j (by rw [h.act]; simp [h.ji])) (bi _ (empty_subset _) (by simp)) fun A hA => (cen A hA).2.2
    have a1 := ki _ (fk _ _ (s2 k (by rw [h.act]; simp [h.ik.symm])))
    have a2 := mi _ (fm _ _ (s2 m (by rw [h.act]; simp [h.im.symm])))
    have a3 := mull xp (by linarith : κ' + d ≤ 1 - 37 / 3 * d)
    linarith
  have wi2 : ∀ w ∈ SR06.EqS L c {i, j}, w i < I ^ γ * (1 - 4 * d) := by
    intro w hw
    have n : c.active \ {i, j} ≠ ∅ := ne_empty_iff_nonempty.2 ⟨k, by rw [h.act]; simp [h.ik.symm, h.jk.symm]⟩
    obtain ⟨D', s1, s2⟩ := step_L hw n
    refine lt_of_le_of_lt (avg_le (ne_empty_iff_nonempty.1 n) (s1 i) fun s hs => ?_) (gap xp)
    have q := s2 s hs
    rw [h.act] at hs
    simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hs
    obtain ⟨rfl | rfl | rfl | rfl, h3, h4⟩ := hs
    · exact absurd rfl h4
    · exact absurd rfl h3
    · exact ki _ (fk _ _ q)
    · exact mi _ (fm _ _ q)
  have fi : ∀ P D, (∀ w ∈ SR06.EqS L c (insert i P), w i < I ^ γ * (1 - 4 * d)) → D ∈ SR06.Opt L (fun c => SR06.EqS L c ∅) (SR06.EqS L c (insert i P)) i c → WarL L c i D := fun P D hP hD => opt_war hD hP Ci
  -- the middle ruler does not wait
  have wj : ∀ w ∈ SR06.EqS L c {j}, w j < 1 - (2 * kk γ + d) * Q ^ γ := by
    intro w hw
    obtain ⟨n, cd, sm⟩ := sum_mid h fun _ => (0:ℝ)
    obtain ⟨D', s1, s2⟩ := step_L hw n
    have s3 := s1 j
    rw [cd, (sum_mid h fun r => D' r j).2.2] at s3
    have a0 := (Wi _ (fi _ _ wi2 (s2 i (by rw [h.act]; simp [h.ji.symm])))).1
    have a1 := (Wk _ (fk _ _ (s2 k (by rw [h.act]; simp [h.jk.symm])))).1
    have a2 := (Wm _ (fm _ _ (s2 m (by rw [h.act]; simp [h.jm.symm])))).1
    have p1 : 0 < (κ' - 4 * d) * I ^ γ := mul_pos (by linarith) xp
    have p2 : 0 < I ^ γ * (1 - 2 * d) := mul_pos xp (by linarith)
    have p3 : (κ' - 4 * d) * ((1 - d / 4) * Q ^ γ) ≤ (κ' - 4 * d) * S ^ γ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have p4 : ((1 - d / 4) * Q ^ γ) * (1 - 2 * d) ≤ S ^ γ * (1 - 2 * d) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have p5 : (2 * kk γ + d) * 3 + d ≤ (1 - 2 * d) + (1 - d / 4) * (1 - 2 * d) + 2 * (κ' - 4 * d) + 2 * ((κ' - 4 * d) * (1 - d / 4)) := by
      have e : κ' = (kk γ + 2) / 3 := hκ'
      have : 0 ≤ d * d := by positivity
      have : d * κ' ≤ d * 1 := mul_le_mul_of_nonneg_left (by linarith) d0.le
      nlinarith
    have p6 := mull pp p5
    linarith
  have fj : ∀ D, D ∈ SR06.Opt L (fun c => SR06.EqS L c ∅) (SR06.EqS L c {j}) j c → WarL L c j D := fun D hD => by
    obtain ⟨a, l, hl, g⟩ := CB
    exact opt_war hD wj ⟨a, l, hl, fun A hA => by linarith [g A hA]⟩
  -- the payoffs
  obtain ⟨n, cd, -⟩ := h.sum4 fun _ => (0:ℝ)
  obtain ⟨D', s1, s2⟩ := step_L hK n
  have Fj := fj _ (s2 j (by rw [h.act]; simp))
  have Fi := fi _ _ wi1 (s2 i (by rw [h.act]; simp))
  have Fk := fk _ _ (s2 k (by rw [h.act]; simp))
  have Fm := fm _ _ (s2 m (by rw [h.act]; simp))
  have i1 : D' i i = own γ I Q S := (Wi _ Fi).2.2.2.1
  have i2 : D' i j = mid γ I Q S := (Wi _ Fi).2.2.2.2.1
  have i3 : D' i k = oth γ I Q S := (Wi _ Fi).2.2.2.2.2.1
  have k1' : D' k i = oth γ Q I S := (Wk _ Fk).2.2.2.2.2.1
  have k2' : D' k j = mid γ Q I S := (Wk _ Fk).2.2.2.2.1
  have k3' : D' k k = own γ Q I S := (Wk _ Fk).2.2.2.1
  have m1' : D' m i = oth γ S I Q := (Wm _ Fm).2.2.2.2.2.1
  have m2' : D' m j = mid γ S I Q := (Wm _ Fm).2.2.2.2.1
  have m3' : D' m k = oth γ S Q I := (Wm2 _ Fm).2.2.2.2.2.1
  have si := s1 i
  have sj := s1 j
  have sk := s1 k
  rw [cd, (h.sum4 fun r => D' r i).2.2, i1, k1', m1'] at si
  rw [cd, (h.sum4 fun r => D' r j).2.2, i2, k2', m2'] at sj
  rw [cd, (h.sum4 fun r => D' r k).2.2, i3, k3', m3'] at sk
  exact ⟨D' j, Fj, by linarith, by linarith, by linarith⟩

end

end SR06
