/- SR02Four: equilibria exist with four rulers and a completely divisible army. -/
import SR02Conf

open Finset

namespace SR01

variable {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c c₀ : Config V} {i j k z : V}
  {a : Attack V} {W : Finset V} {s : Profile V} {m : ℝ}

/-- Probability, as a function of the shares, that exactly the rulers in `W` are beaten. -/
noncomputable def wgt (f : ℝ → ℝ) (δ : ℝ) (B : Finset V) (r : V → ℝ) (i : V) (x : V → ℝ)
    (W : Finset V) : ℝ :=
  (∏ j ∈ W, wd f δ (r i * x j) (r j)) * ∏ j ∈ B \ W, wd f δ (r j) (r i * x j)

/-- Value of an attack when the state after beating `W` is worth `h W`. -/
noncomputable def val (f : ℝ → ℝ) (δ : ℝ) (B : Finset V) (r : V → ℝ) (i : V) (x : V → ℝ)
    (h : Finset V → ℝ) : ℝ :=
  ∑ W ∈ B.powerset.erase ∅, wgt f δ B r i x W * h W

theorem wgt_continuous {f : ℝ → ℝ} (hc : ContinuousOn f (Set.Ici 0)) {δ : ℝ} (hδ : 0 < δ)
    (B : Finset V) (r : V → ℝ) (i : V) (W : Finset V) :
    Continuous fun x : V → ℝ => wgt f δ B r i x W := by
  have h := wd_continuous hc hδ
  unfold wgt
  refine (continuous_finsetProd _ fun j _ => ?_).mul (continuous_finsetProd _ fun j _ => ?_)
  · exact h.comp (f := fun x : V → ℝ => (r i * x j, r j)) (by fun_prop)
  · exact h.comp (f := fun x : V → ℝ => (r j, r i * x j)) (by fun_prop)

theorem wd_nonneg {f : ℝ → ℝ} (hf : ∀ x, 0 < x → 0 < f x) (h0 : f 0 = 0) {δ : ℝ} (hδ : 0 < δ)
    (a b : ℝ) : 0 ≤ wd f δ a b := by
  have nn : ∀ t, 0 ≤ ext0 f t := fun t => by
    unfold ext0
    rcases (le_max_right t 0).eq_or_lt with h | h
    · rw [← h, h0]
    · exact (hf _ h).le
  exact div_nonneg (nn a) (hδ.le.trans (le_max_left _ _))

theorem wgt_nonneg {f : ℝ → ℝ} (hf : ∀ x, 0 < x → 0 < f x) (h0 : f 0 = 0) {δ : ℝ} (hδ : 0 < δ)
    (B : Finset V) (r : V → ℝ) (i : V) (x : V → ℝ) (W : Finset V) : 0 ≤ wgt f δ B r i x W :=
  mul_nonneg (prod_nonneg fun _ _ => wd_nonneg hf h0 hδ _ _)
    (prod_nonneg fun _ _ => wd_nonneg hf h0 hδ _ _)

/-- Standing facts at a state with four rulers. -/
structure Four (M : Model V) (m T : ℝ) (c : Config V) : Prop where
  good : Good c
  card : c.active.card = 4
  pos : 0 < m
  low : ∀ z ∈ c.active, m ≤ c.res z
  tot : total c = T

theorem nbr_self (G : SimpleGraph V) (c : Config V) (i : V) : ¬ Nbr G c i i := fun h => h.1 rfl

/-- Probabilities of an attack in terms of shares. -/
theorem prob_eq (N : Nice M) {T : ℝ} (F : Four M m T c) (hv : a.Valid M.G c i)
    (hW : W ⊆ a.targets) :
    prob M c a W = wgt M.f (M.f m) (c.active.erase i) c.res i (sh c i a) W := by
  have hi := hv.active
  have hsub : a.targets ⊆ c.active.erase i := fun z hz =>
    mem_erase.2 ⟨fun e => hv.not_mem (e ▸ hz), hv.targets_active hz⟩
  have hs := sh_mem F.good hv
  have st0 : ∀ z, 0 ≤ stk a z := fun z => by
    rw [← res_mul_sh (a := a) F.good hi z]
    exact mul_nonneg (F.good.pos i hi).le (hs.1 z)
  unfold prob wgt
  congr 1
  · refine prod_congr rfl fun j hj => ?_
    have hj' := hW hj
    have hja := hv.targets_active hj'
    rw [res_mul_sh F.good hi, wd_eq N.poor N.zero F.pos (st0 j) (F.good.res_nonneg j)
      (Or.inr (F.low j hja))]
    simp [stk, hj']
  · refine prod_subset_one_on_sdiff (sdiff_subset_sdiff hsub (Subset.refl _)) ?_ ?_
    · intro j hj
      simp only [mem_sdiff, not_and, not_not] at hj
      have hjt : j ∉ a.targets := fun h => hj.1.2 (hj.2 h)
      have hja := (mem_erase.1 hj.1.1).2
      rw [res_mul_sh F.good hi, wd_eq N.poor N.zero F.pos (F.good.res_nonneg j) (st0 j)
        (Or.inl (F.low j hja))]
      simp only [stk, hjt, ite_false]
      exact win_zero_right N.poor.pos N.zero (F.good.pos j hja)
    · intro j hj
      have hjt := (mem_sdiff.1 hj).1
      have hja := hv.targets_active hjt
      rw [res_mul_sh F.good hi, wd_eq N.poor N.zero F.pos (F.good.res_nonneg j) (st0 j)
        (Or.inl (F.low j hja))]
      simp only [stk, hjt, ite_true]
      exact one_sub_win N.poor.pos (hv.pos j hjt) (F.good.pos j hja)

/-- Value of one attack for the attacker. -/
theorem attack_eq (N : Nice M) {T : ℝ} (F : Four M m T c) (h0 : Good c₀) (hs : Feasible M c₀ s)
    (hr : Reach M c₀ c) (hv : a.Valid M.G c i) {h : Finset V → ℝ}
    (hh : ∀ W ⊆ a.targets, W.Nonempty → payoff M s i (conf c i (sh c i a) W) ∅ = h W) :
    attackValue M s c i [a] = val M.f (M.f m) (c.active.erase i) c.res i (sh c i a) h := by
  have hi := hv.active
  have hsub : a.targets ⊆ c.active.erase i := fun z hz =>
    mem_erase.2 ⟨fun e => hv.not_mem (e ▸ hz), hv.targets_active hz⟩
  have e1 : attackValue M s c i [a] = ∑ W ∈ a.targets.powerset, prob M c a W *
      payoff M s i (after M c i a W) ∅ := by
    unfold attackValue
    simp only [exec]
    exact sum_congr rfl fun W _ => by split_ifs <;> rfl
  have e0 : payoff M s i (after M c i a ∅) ∅ = 0 := by
    refine E_inactive N.heir h0 hs _ _ (Reach.step hr hv (N.all _ _ _) (empty_subset _)) ?_
    rw [active_lose N.heir hv]; simp
  rw [e1, ← add_sum_erase _ _ (empty_mem_powerset a.targets), e0, mul_zero, zero_add]
  unfold val
  refine sum_subset_zero_on_sdiff (erase_subset_erase _ (powerset_mono.2 hsub)) ?_ ?_
  · intro W hW
    simp only [mem_sdiff, mem_erase, mem_powerset, not_and] at hW
    have hnot := hW.2 hW.1.1
    obtain ⟨j, hj, hjt⟩ := not_subset.1 hnot
    have hz : wgt M.f (M.f m) (c.active.erase i) c.res i (sh c i a) W = 0 := by
      unfold wgt
      rw [prod_eq_zero hj, zero_mul]
      rw [res_mul_sh F.good hi, wd_eq N.poor N.zero F.pos (by simp [stk, hjt])
        (F.good.res_nonneg j) (Or.inr (F.low j (mem_erase.1 (hW.1.2 hj)).2))]
      simp only [stk, hjt, ite_false]
      exact win_zero_left N.zero _
    rw [hz, zero_mul]
  · intro W hW
    simp only [mem_erase, mem_powerset] at hW
    rw [prob_eq N F hv hW.2, conf_after F.good hv hW.2 (ne_empty_iff_nonempty.1 hW.1),
      hh W hW.2 (ne_empty_iff_nonempty.1 hW.1)]

/-- Value for the attacker of a state with at most two rulers. -/
noncomputable def fight (f : ℝ → ℝ) (δ T : ℝ) (r : V → ℝ) (i : V) (x : V → ℝ) (W : Finset V) : ℝ :=
  T * wd f δ (rhoB r i x W i) (T - rhoB r i x W i)

theorem small_value (N : Nice M) {T : ℝ} (F : Four M m T c) (h0 : Good c₀)
    (hr : Reach M c₀ c)
    (hlow : ∀ c', Reach M c₀ c' → c'.active.card < c.active.card → IsMPE M c' s)
    (hv : a.Valid M.G c i) (hW : W ⊆ a.targets) (h2 : 2 ≤ W.card) {l : List (Attack V)}
    (hl : ValidPlan M i (conf c i (sh c i a) W) l) :
    exec M (fun c' => payoff M s i c' ∅) i l (conf c i (sh c i a) W)
      = fight M.f (M.f m) T c.res i (sh c i a) W := by
  have hi := hv.active
  have hne : W.Nonempty := card_pos.1 (by omega)
  have hsub : W ⊆ c.active.erase i := fun z hz =>
    mem_erase.2 ⟨fun e => hv.not_mem (e ▸ hW hz), hv.targets_active (hW hz)⟩
  have hs := sh_mem F.good hv
  have e := conf_after F.good hv hW hne
  have hr' : Reach M c₀ (conf c i (sh c i a) W) := e ▸ Reach.step hr hv (N.all _ _ _) hW
  have hcard : (conf c i (sh c i a) W).active.card < c.active.card := e ▸ card_after_lt N.heir hv hW
  have hmpe := hlow _ hr' hcard
  have hg := hr'.good N.heir h0
  have hact := conf_active hi hsub (sh c i a)
  have hi' : i ∈ (conf c i (sh c i a) W).active := by
    rw [hact, mem_sdiff]; exact ⟨hi, fun h => hv.not_mem (hW h)⟩
  have htot : total (conf c i (sh c i a) W) = T := by
    rw [← F.tot]; exact rho_total (nbr_self _ _ _) hs fun h => hv.not_mem (hW h)
  have hlo : m ≤ rhoB c.res i (sh c i a) W i := by
    refine rhoB_low F.good hi F.low hs hsub hne ?_
    rw [← hact]; exact hi'
  have hle : rhoB c.res i (sh c i a) W i ≤ T := by
    have := hg.res_le_total i
    rwa [htot] at this
  have m0 := F.pos
  unfold fight
  rw [wd_eq N.poor N.zero F.pos (by linarith) (by linarith) (Or.inl hlo)]
  have c3 : W.card ≤ 3 := by
    have := card_le_card hsub
    rwa [card_erase_of_mem hi, F.card] at this
  have hcd : (conf c i (sh c i a) W).active.card = 4 - W.card := by
    rw [hact, card_sdiff_of_subset (hsub.trans (erase_subset _ _)), F.card]
  rcases (by omega : W.card = 2 ∨ W.card = 3) with h | h
  · rw [h] at hcd
    obtain ⟨k, hk, hki⟩ : ∃ k ∈ (conf c i (sh c i a) W).active, k ≠ i :=
      exists_mem_ne (by rw [hcd]; norm_num) i
    have hA : (conf c i (sh c i a) W).active = {i, k} := by
      symm
      refine eq_of_subset_of_card_le ?_ (by rw [hcd, card_pair hki.symm])
      intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    have ht : (conf c i (sh c i a) W).res i + (conf c i (sh c i a) W).res k = T := by
      rw [← htot]; unfold total
      rw [← sum_subset (subset_univ (conf c i (sh c i a) W).active)
        (fun j _ hj => hg.zero j hj), hA, sum_pair hki.symm]
    have hk2 : (conf c i (sh c i a) W).res k = T - rhoB c.res i (sh c i a) W i :=
      eq_sub_of_add_eq' ht
    have hvt := value_two N.heir N.conn N.poor N.singlesB hg hmpe Reach.refl hki.symm hA
    rw [ht, hk2] at hvt
    by_cases hnil : l = []
    · subst hnil; exact hvt
    · have := pick_two (P := ∅) N.heir N.poor.pos hmpe.feasible Reach.refl hg hki.symm hA hnil hi' hl
      rw [ht, hk2] at this
      simp only [pick, hnil, ite_false] at this
      exact this
  · rw [h] at hcd
    have hA : (conf c i (sh c i a) W).active = {i} := by
      obtain ⟨w, hw⟩ := card_eq_one.1 hcd
      rw [hw] at hi' ⊢; rw [mem_singleton.1 hi']
    have hT : rhoB c.res i (sh c i a) W i = T := by
      rw [← htot]; unfold total
      rw [← sum_subset (subset_univ (conf c i (sh c i a) W).active)
        (fun j _ hj => hg.zero j hj), hA, sum_singleton]; rfl
    have hnil : l = [] := by
      cases l with
      | nil => rfl
      | cons b l =>
        exfalso
        obtain ⟨w, hw⟩ := hl.1.nonempty
        have := hl.1.targets_active hw
        rw [hA, mem_singleton] at this
        exact hl.1.not_mem (this ▸ hw)
    subst hnil
    show payoff M s i _ ∅ = _
    unfold payoff
    rw [E_one N.heir hmpe.feasible Reach.refl (by rw [hA, card_singleton]) _ (empty_subset _), hT,
      sub_self, win_zero_right N.poor.pos N.zero (by linarith), mul_one]
    exact hT

end SR01
