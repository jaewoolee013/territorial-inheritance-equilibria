/- SR06M: **everybody attacks at once** in a star whose third neighbour has about `b0` of the strength of the two nearly equal leaves. The payoffs after the four possible first attacks. -/
import SR05V

open Finset

set_option linter.unusedSectionVars false

namespace SR06

open Real SR03 SR04 SR05
open SR01 hiding stk
open Set (Icc)

variable {γ : ℝ}

/-- An outer ruler with `I` attacks the middle; the two others hold `Q`, `S`. Chance to win. -/
noncomputable def Lw (γ I Q S : ℝ) : ℝ := win (tullock γ) I (1 - I - Q - S)
/-- What the owner of the middle gets when he attacks both others at once. -/
noncomputable def Ev (γ Q S : ℝ) : ℝ := 1 - cut γ Q S (us γ Q S)
/-- The attacker's own payoff. -/
noncomputable def own (γ I Q S : ℝ) : ℝ := Lw γ I Q S * Ev γ Q S
/-- The payoff of the middle ruler. -/
noncomputable def mid (γ I Q S : ℝ) : ℝ := (1 - Lw γ I Q S) * ((Ev γ Q S + am (tullock γ) (1 - Q - S) Q S + am (tullock γ) (1 - Q - S) S Q) / 3)
/-- The payoff of the other outer ruler with `Q`. -/
noncomputable def oth (γ I Q S : ℝ) : ℝ := Lw γ I Q S * lo γ Q (us γ Q S) + (1 - Lw γ I Q S) * ((lo γ Q (us γ Q S) + ae (tullock γ) (1 - Q - S) Q S + ah (tullock γ) (1 - Q - S) S Q) / 3)

section
variable (h0 : 0 < γ) (h1 : γ < 1)
include h0 h1

set_option maxHeartbeats 1000000 in
theorem star_all {d : ℝ} (d0 : 0 < d) (hd : 40 * d ≤ 1 - kk γ) : ∃ ρ > 0, ∀ I Q S : ℝ, 0 < I → I < ρ → 0 < Q → Q < ρ → 0 < S → S < ρ → |I ^ γ / Q ^ γ - b0 γ| < ρ → |S ^ γ - Q ^ γ| ≤ ρ * Q ^ γ →
    ∀ {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c : Config V} {i j k m : V} {K : Config V → Finset V → Set (V → ℝ)} {X : ℝ} {w : V → ℝ}, Sys M K → Full K → Nice M →
      M.f = tullock γ → Good c → total c = 1 → Fan M c j i k m X I Q S →
      (∀ A, War M K c j A → A k ≤ ((kk γ + 2) / 3 + d) * Q ^ γ ∧ A m ≤ ((kk γ + 2) / 3 + d) * S ^ γ ∧ A i ≤ (1 + d) * I ^ γ) →
      (∃ a l, ValidPlan M j c (a :: l) ∧ ∀ A ∈ Phi M (fun c' => K c' ∅) j (a :: l) c, 1 - A j ≤ (2 * kk γ + d) * Q ^ γ) → w ∈ K c ∅ →
      ∃ D, Fights M K c j D ∧ 4 * w i = D i + (own γ I Q S + oth γ Q I S + oth γ S I Q) ∧ 4 * w j = D j + (mid γ I Q S + mid γ Q I S + mid γ S I Q) ∧
        4 * w k = D k + (oth γ I Q S + own γ Q I S + oth γ S Q I) := by
  have k0 := kk_pos (γ := γ); have k1 := kk_lt h1; have k2 := kk_half h0
  have bp := b0_pos h0 h1
  have b1 : b0 γ ≤ 1 := by have q := sq_nonneg (Ph γ cc); unfold b0; linarith
  have d1 : d ≤ 1 / 16 := by linarith
  obtain ⟨r1, hr1, N⟩ := leaf_num h0 h1 (β := b0 γ / 4) (by positivity) d0 d1
  obtain ⟨r4, hr4, D⟩ := dust_small h0 h1 d0
  refine ⟨min (min r1 r4) (d * b0 γ / 4), by positivity, fun I Q S hI hIr hQ hQr hS hSr hw hs V _ _ M c i j k m K X w H F hM hf hc hT h cen CB hK => ?_⟩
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
  obtain ⟨⟨ai, li, vi, Ai⟩, Wi⟩ := N I Q S hI (by linarith) hQ (by linarith) hS (by linarith) (by linarith) (by linarith) H hM hf hc hT h
  obtain ⟨⟨ak, lk, vk, Ak⟩, Wk⟩ := N Q I S hQ (by linarith) hI (by linarith) hS (by linarith) (by linarith) (by linarith) H hM hf hc hT h.swap
  obtain ⟨⟨am', lm, vm, Am⟩, Wm⟩ := N S I Q hS (by linarith) hI (by linarith) hQ (by linarith) (by linarith) (by linarith) H hM hf hc hT h.swap'.swap
  obtain ⟨⟨am2, lm2, vm2, Am2⟩, Wm2⟩ := N S Q I hS (by linarith) hQ (by linarith) hI (by linarith) (by linarith) (by linarith) H hM hf hc hT h.swap'.swap.swap'
  set κ' := (kk γ + 2) / 3 with hκ'
  have κe : κ' ≤ 1 - 40 / 3 * d := by rw [hκ']; linarith
  have κl : 1 / 2 < κ' - 4 * d := by rw [hκ']; linarith
  have κ0 : 0 < κ' + d := by linarith
  have mull : ∀ {a b x : ℝ}, 0 < x → a ≤ b → a * x ≤ b * x := fun hx h => mul_le_mul_of_nonneg_right h hx.le
  -- a small ruler never waits
  have bk : ∀ P, {k} ⊆ P → ∀ w ∈ K c P, w k ≤ (κ' + d) * Q ^ γ := by
    refine H.bound (by rw [h.rk]; have := mull pp (by linarith : d ≤ κ' + d); have := (D Q hQ (by linarith)).2; linarith) fun s hs hsk A hA => ?_
    rw [h.act] at hs; simp only [mem_insert, mem_singleton] at hs hsk
    rcases hs with rfl | rfl | rfl | rfl
    · exact (cen A hA).1
    · exact (Wi A hA).2.1
    · exact absurd rfl hsk
    · exact (Wm A hA).2.2.1
  have bm : ∀ P, {m} ⊆ P → ∀ w ∈ K c P, w m ≤ (κ' + d) * S ^ γ := by
    refine H.bound (by rw [h.rm]; have := mull sp (by linarith : d ≤ κ' + d); have := (D S hS (by linarith)).2; linarith) fun s hs hsk A hA => ?_
    rw [h.act] at hs; simp only [mem_insert, mem_singleton] at hs hsk
    rcases hs with rfl | rfl | rfl | rfl
    · exact (cen A hA).2.1
    · exact (Wi A hA).2.2.1
    · exact (Wk A hA).2.2.1
    · exact absurd rfl hsk
  have gap : ∀ {x : ℝ}, 0 < x → (κ' + d) * x < x * (1 - 4 * d) := fun {x} hx => by
    have := mul_lt_mul_of_pos_right (by linarith : κ' + d < 1 - 4 * d) hx; linarith
  have fk : ∀ P D, Ask M (fun c' => K c' ∅) (K c (insert k P)) k c D → Fights M K c k D := fun P D hD => by
    obtain ⟨q1, q2, q3⟩ := Ask.war hD (fun w hw => (bk _ (singleton_subset_iff.2 (mem_insert_self _ _)) w hw).trans_lt (gap pp)) ⟨ak, lk, vk, Ak⟩
    exact ⟨q1, q2, q3⟩
  have fm : ∀ P D, Ask M (fun c' => K c' ∅) (K c (insert m P)) m c D → Fights M K c m D := fun P D hD => by
    obtain ⟨q1, q2, q3⟩ := Ask.war hD (fun w hw => (bm _ (singleton_subset_iff.2 (mem_insert_self _ _)) w hw).trans_lt (gap sp)) ⟨am', lm, vm, Am⟩
    exact ⟨q1, q2, q3⟩
  -- the third neighbour does not wait either
  have bi : ∀ P, ∅ ⊆ P → i ∈ P → ∀ w ∈ K c P, w i ≤ (1 + d) * I ^ γ := by
    intro P _ hi
    refine H.bound (R := {i}) (by rw [h.ri]; have := mull xp (by linarith : d ≤ 1 + d); have := (D I hI (by linarith)).2; linarith) (fun s hs hsk A hA => ?_) P (singleton_subset_iff.2 hi)
    have wide : (κ' + d) * I ^ γ ≤ (1 + d) * I ^ γ := mull xp (by linarith)
    rw [h.act] at hs; simp only [mem_insert, mem_singleton] at hs hsk
    rcases hs with rfl | rfl | rfl | rfl
    · exact (cen A hA).2.2
    · exact absurd rfl hsk
    · exact (Wk A hA).2.1.trans wide
    · exact (Wm A hA).2.1.trans wide
  have ki : ∀ D, Fights M K c k D → D i ≤ (κ' + d) * I ^ γ := fun D hD => hD.le _ _ fun A hA => (Wk A hA).2.1
  have mi : ∀ D, Fights M K c m D → D i ≤ (κ' + d) * I ^ γ := fun D hD => hD.le _ _ fun A hA => (Wm A hA).2.1
  have wi1 : ∀ w ∈ K c {i}, w i < I ^ γ * (1 - 4 * d) := by
    intro w hw
    obtain ⟨n, cd, sm⟩ := h.swap.sum3 fun _ => (0:ℝ)
    obtain ⟨D', s1, s2⟩ := H.step c {i} w hw n
    have s3 := s1 i
    rw [cd, (h.swap.sum3 fun r => D' r i).2.2] at s3
    have aj : D' j i ≤ (1 + d) * I ^ γ :=
      Ask.hull (s2 j (by rw [h.act]; simp [h.ji])) (bi _ (empty_subset _) (by simp)) fun A hA => (cen A hA).2.2
    have a1 := ki _ (fk _ _ (s2 k (by rw [h.act]; simp [h.ik.symm])))
    have a2 := mi _ (fm _ _ (s2 m (by rw [h.act]; simp [h.im.symm])))
    have a3 := mull xp (by linarith : κ' + d ≤ 1 - 37 / 3 * d)
    linarith
  have wi2 : ∀ w ∈ K c {i, j}, w i < I ^ γ * (1 - 4 * d) := by
    intro w hw
    have n : c.active \ {i, j} ≠ ∅ := ne_empty_iff_nonempty.2 ⟨k, by rw [h.act]; simp [h.ik.symm, h.jk.symm]⟩
    obtain ⟨D', s1, s2⟩ := H.step c {i, j} w hw n
    refine lt_of_le_of_lt (avg_le (ne_empty_iff_nonempty.1 n) (s1 i) fun s hs => ?_) (gap xp)
    have q := s2 s hs
    rw [h.act] at hs
    simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hs
    obtain ⟨rfl | rfl | rfl | rfl, h3, h4⟩ := hs
    · exact absurd rfl h4
    · exact absurd rfl h3
    · exact ki _ (fk _ _ q)
    · exact mi _ (fm _ _ q)
  have fi : ∀ P D, (∀ w ∈ K c (insert i P), w i < I ^ γ * (1 - 4 * d)) → Ask M (fun c' => K c' ∅) (K c (insert i P)) i c D → Fights M K c i D := fun P D hP hD => by
    obtain ⟨q1, q2, q3⟩ := Ask.war hD hP ⟨ai, li, vi, Ai⟩
    exact ⟨q1, q2, q3⟩
  -- the middle ruler does not wait
  have wj : ∀ w ∈ K c {j}, w j < 1 - (2 * kk γ + d) * Q ^ γ := by
    intro w hw
    obtain ⟨n, cd, sm⟩ := sum_mid h fun _ => (0:ℝ)
    obtain ⟨D', s1, s2⟩ := H.step c {j} w hw n
    have s3 := s1 j
    rw [cd, (sum_mid h fun r => D' r j).2.2] at s3
    have a0 := (fi _ _ wi2 (s2 i (by rw [h.act]; simp [h.ji.symm]))).le j _ fun A hA => (Wi A hA).1
    have a1 := (fk _ _ (s2 k (by rw [h.act]; simp [h.jk.symm]))).le j _ fun A hA => (Wk A hA).1
    have a2 := (fm _ _ (s2 m (by rw [h.act]; simp [h.jm.symm]))).le j _ fun A hA => (Wm A hA).1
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
  have fj : ∀ D, Ask M (fun c' => K c' ∅) (K c {j}) j c D → Fights M K c j D := fun D hD => by
    obtain ⟨a, l, hl, g⟩ := CB
    obtain ⟨q1, q2, q3⟩ := Ask.war hD wj ⟨a, l, hl, fun A hA => by linarith [g A hA]⟩
    exact ⟨q1, q2, q3⟩
  -- the payoffs
  obtain ⟨n, cd, -⟩ := h.sum4 fun _ => (0:ℝ)
  obtain ⟨D', s1, s2⟩ := H.step c ∅ w hK n
  have Fj := fj _ (s2 j (by rw [h.act]; simp))
  have Fi := fi _ _ wi1 (s2 i (by rw [h.act]; simp))
  have Fk := fk _ _ (s2 k (by rw [h.act]; simp))
  have Fm := fm _ _ (s2 m (by rw [h.act]; simp))
  have i1 : D' i i = own γ I Q S := Fi.eq fun A hA => (Wi A hA).2.2.2.1
  have i2 : D' i j = mid γ I Q S := Fi.eq fun A hA => (Wi A hA).2.2.2.2.1
  have i3 : D' i k = oth γ I Q S := Fi.eq fun A hA => (Wi A hA).2.2.2.2.2.1
  have k1' : D' k i = oth γ Q I S := Fk.eq fun A hA => (Wk A hA).2.2.2.2.2.1
  have k2' : D' k j = mid γ Q I S := Fk.eq fun A hA => (Wk A hA).2.2.2.2.1
  have k3' : D' k k = own γ Q I S := Fk.eq fun A hA => (Wk A hA).2.2.2.1
  have m1' : D' m i = oth γ S I Q := Fm.eq fun A hA => (Wm A hA).2.2.2.2.2.1
  have m2' : D' m j = mid γ S I Q := Fm.eq fun A hA => (Wm A hA).2.2.2.2.1
  have m3' : D' m k = oth γ S Q I := Fm.eq fun A hA => (Wm2 A hA).2.2.2.2.2.1
  have si := s1 i
  have sj := s1 j
  have sk := s1 k
  rw [cd, (h.sum4 fun r => D' r i).2.2, i1, k1', m1'] at si
  rw [cd, (h.sum4 fun r => D' r j).2.2, i2, k2', m2'] at sj
  rw [cd, (h.sum4 fun r => D' r k).2.2, i3, k3', m3'] at sk
  exact ⟨D' j, Fj, by linarith, by linarith, by linarith⟩

end

end SR06
