/- SR02Exist4: existence of equilibrium with four rulers, every map, every positive resources,
every division of the army. -/
import SR02Four

open Finset

namespace SR01

variable {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c c₀ : Config V} {i j k z : V}
  {a : Attack V} {W : Finset V} {s : Profile V} {m T : ℝ}

theorem Four.rich (F : Four M m T c) (hi : i ∈ c.active) {x : V → ℝ}
    (hx : x ∈ Shares (Nbr M.G c) i) (hW : W ⊆ c.active.erase i) (h1 : W.card = 1) :
    Rich3 M m T (conf c i x W) := by
  have hne : W.Nonempty := card_pos.1 (by omega)
  have hiW : i ∉ W := fun h => (mem_erase.1 (hW h)).1 rfl
  refine ⟨conf_good F.good hi F.pos F.low (fun z hz => hz.mem_right) hx hW hne, ?_, ?_, ?_⟩
  · rw [conf_active hi hW, card_sdiff_of_subset (hW.trans (erase_subset _ _)), F.card, h1]
  · intro z hz
    rw [conf_active hi hW] at hz
    exact rhoB_low F.good hi F.low hx hW hne hz
  · rw [← F.tot]; exact rho_total (nbr_self _ _ _) hx hiW

/-- State values used in the value of an attack. -/
noncomputable def stv (M : Model V) (m T : ℝ) (c : Config V) (i : V) (x : V → ℝ)
    (ω : Finset V → Om V) (W : Finset V) : ℝ :=
  if W.card = 1 then (ω W).2.2 ∅ i else fight M.f (M.f m) T c.res i x W

theorem stv_continuous (N : Nice M) (hcont : ContinuousOn M.f (Set.Ici 0)) (hm : 0 < m) (T : ℝ)
    (c : Config V) (i : V) (W : Finset V) :
    Continuous fun p : (V → ℝ) × (Finset V → Om V) => stv M m T c i p.1 p.2 W := by
  unfold stv
  split_ifs
  · fun_prop
  · have h := wd_continuous hcont (N.poor.pos m hm)
    have hρ : Continuous fun p : (V → ℝ) × (Finset V → Om V) => rhoB c.res i p.1 W i :=
      (continuous_apply i).comp ((rho_continuous c.res i W).comp continuous_fst)
    unfold fight
    exact continuous_const.mul (h.comp (hρ.prodMk (continuous_const.sub hρ)))

theorem favOf_box (c : Config V) :
    favOf M m T c₀ c ∈ Set.Icc (bnd V 0) (bnd V (max 1 T)) := by
  classical
  unfold favOf
  split_ifs with h
  · exact h.choose_spec.1.2
  · have : (0:ℝ) ≤ max 1 T := zero_le_one.trans (le_max_left _ _)
    exact ⟨le_rfl, ⟨fun _ _ _ => this, fun _ _ _ => this, fun _ _ => this⟩⟩

/-- The best attack against favourable continuation play exists: a common maximum over the
division of the army and over equilibrium play afterwards. -/
theorem max_exists (N : Nice M) (hcont : ContinuousOn M.f (Set.Ici 0)) (F : Four M m T c)
    (hi : i ∈ c.active) (hne : (Shares (Nbr M.G c) i).Nonempty) :
    ∃ x ∈ Shares (Nbr M.G c) i, ∀ y ∈ Shares (Nbr M.G c) i,
      val M.f (M.f m) (c.active.erase i) c.res i y
        (stv M m T c i y fun W => favOf M m T c (conf c i y W)) ≤
      val M.f (M.f m) (c.active.erase i) c.res i x
        (stv M m T c i x fun W => favOf M m T c (conf c i x W)) := by
  have hδ := N.poor.pos m F.pos
  have favs : ∀ y ∈ Shares (Nbr M.G c) i, ∀ W ⊆ c.active.erase i, W.card = 1 →
      Fav M m T c (conf c i y W) (favOf M m T c (conf c i y W)) := fun y hy W hW h1 =>
    favOf_spec (fav_exists (i := i) N hcont F.pos (F.rich hi hy hW h1) fun z hz => grown_conf hz)
  set D : Set ((V → ℝ) × (Finset V → Om V)) :=
    ({p | p.1 ∈ Shares (Nbr M.G c) i} ∩ {p | ∀ W ⊆ c.active.erase i, W.card = 1 →
      Rel M.f (M.f m) T (c.active \ W) (Nbr M.G (conf c i 0 W)) (rhoB c.res i p.1 W) (p.2 W)}) ∩
    Set.Icc (0, fun _ => bnd V 0) (1, fun _ => bnd V (max 1 T)) with hD
  have Dc : IsCompact D := by
    refine isCompact_Icc.inter_left (((shares_closed _ i).preimage continuous_fst).inter ?_)
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun W => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
    exact (rel_closed hcont hδ T (c.active \ W) (Nbr M.G (conf c i 0 W))).preimage
      (f := fun p : (V → ℝ) × (Finset V → Om V) => (rhoB c.res i p.1 W, p.2 W))
      (((rho_continuous c.res i W).comp continuous_fst).prodMk
        ((continuous_apply W).comp continuous_snd))
  have mem : ∀ y ∈ Shares (Nbr M.G c) i,
      (y, fun W => favOf M m T c (conf c i y W)) ∈ D := by
    intro y hy
    refine ⟨⟨hy, fun W hW h1 => ?_⟩, ⟨fun z => hy.1 z, fun W => (favOf_box _).1⟩,
      ⟨fun z => Shares.le_one hy z, fun W => (favOf_box _).2⟩⟩
    have := (favs y hy W hW h1).1.1
    rw [Set.mem_ofPred_eq, conf_active hi hW] at this
    exact this
  have Jc : Continuous fun p : (V → ℝ) × (Finset V → Om V) =>
      val M.f (M.f m) (c.active.erase i) c.res i p.1 (stv M m T c i p.1 p.2) := by
    unfold val
    exact continuous_finsetSum _ fun W _ =>
      ((wgt_continuous hcont hδ _ _ _ W).comp continuous_fst).mul (stv_continuous N hcont F.pos T c i W)
  obtain ⟨y₀, hy₀⟩ := hne
  obtain ⟨⟨x, ω⟩, hp, hmax⟩ := Dc.exists_isMaxOn ⟨_, mem y₀ hy₀⟩ Jc.continuousOn
  refine ⟨x, hp.1.1, fun y hy => (hmax (mem y hy)).trans ?_⟩
  unfold val
  refine sum_le_sum fun W hW => mul_le_mul_of_nonneg_left ?_
    (wgt_nonneg N.poor.pos N.zero hδ _ _ _ _ _)
  simp only [mem_erase, mem_powerset] at hW
  unfold stv
  split_ifs with h1
  · refine (favs x hp.1.1 W hW.2 h1).2 i (grown_conf' hW.2 (ne_empty_iff_nonempty.1 hW.1)) _ ⟨?_, ?_⟩
    · have := hp.1.2 W hW.2 h1
      rw [Set.mem_ofPred_eq, conf_active hi hW.2]
      exact this
    · exact ⟨hp.2.1.2 W, hp.2.2.2 W⟩
  · exact le_rfl

theorem sh_one (hc : Good c) (hv : a.Valid M.G c i) (ht : a.targets = {j}) :
    sh c i a = Pi.single j 1 := by
  have hst : a.stake j = c.res i := by have := hv.total; rwa [ht, sum_singleton] at this
  funext z
  unfold sh stk
  rw [ht]
  by_cases h : z = j
  · subst h; simp [hst, (hc.pos i hv.active).ne']
  · simp [h]

/-- Best replies exist at a state with four rulers when three rulers follow the favourable rule. -/
theorem four_best (N : Nice M) (hcont : ContinuousOn M.f (Set.Ici 0)) (F : Four M m T c₀)
    (hs : Feasible M c₀ s)
    (hlow : ∀ c', Reach M c₀ c' → c'.active.card < c₀.active.card → IsMPE M c' s)
    (hsel : ∀ c', Reach M c₀ c' → c'.active.card < c₀.active.card → ∀ Q, ∀ j, j ∈ c'.active →
      j ∉ Q → s c' Q j = favSel M m T c₀ c' Q j (Best M s c' Q j))
    (P : Finset V) (hi : i ∈ c₀.active) : (Best M s c₀ P i).Nonempty := by
  classical
  have h0 := F.good
  have hh := N.heir
  by_cases hex : ∃ a : Attack V, a.Valid M.G c₀ i
  swap
  · refine ⟨[], trivial, fun l' hl' => ?_⟩
    cases l' with
    | nil => exact le_rfl
    | cons a l => exact absurd ⟨a, hl'.1⟩ hex
  obtain ⟨a₀, ha₀⟩ := hex
  -- values of states reached by an attack of `i`
  have stval : ∀ a : Attack V, a.Valid M.G c₀ i → ∀ W ⊆ a.targets, W.Nonempty →
      payoff M s i (conf c₀ i (sh c₀ i a) W) ∅ = stv M m T c₀ i (sh c₀ i a)
        (fun W => favOf M m T c₀ (conf c₀ i (sh c₀ i a) W)) W := by
    intro a hv W hW hne
    have hsub : W ⊆ c₀.active.erase i := fun z hz =>
      mem_erase.2 ⟨fun e => hv.not_mem (e ▸ hW hz), hv.targets_active (hW hz)⟩
    have hx := sh_mem h0 hv
    unfold stv
    split_ifs with h1
    · have R := F.rich hi hx hsub h1
      have e := conf_after h0 hv hW hne
      have hr' : Reach M c₀ (conf c₀ i (sh c₀ i a) W) :=
        e ▸ Reach.step Reach.refl hv (N.all _ _ _) hW
      have hcd : (conf c₀ i (sh c₀ i a) W).active.card < c₀.active.card := e ▸ card_after_lt hh hv hW
      have fv := favOf_spec (fav_exists (c₀ := c₀) (i := i) N hcont F.pos R fun z hz => grown_conf hz)
      refine follow N F.pos R h0 hs hr' (fun c' hr hc => hlow c' hr (hc.trans hcd)) fv.1.1
        (fun Q j hj hjQ hB => ?_) ∅ (empty_subset _) i ?_
      · rw [hsel _ hr' hcd Q j hj hjQ]; exact favSel_eq hB
      · rw [conf_active hi hsub, mem_sdiff]; exact ⟨hi, fun h => hv.not_mem (hW h)⟩
    · have h2 : 2 ≤ W.card := by have := card_pos.2 hne; omega
      exact small_value N F h0 Reach.refl hlow hv hW h2 (l := []) trivial
  have aval : ∀ a : Attack V, a.Valid M.G c₀ i → attackValue M s c₀ i [a] =
      val M.f (M.f m) (c₀.active.erase i) c₀.res i (sh c₀ i a) (stv M m T c₀ i (sh c₀ i a)
        fun W => favOf M m T c₀ (conf c₀ i (sh c₀ i a) W)) := fun a hv =>
    attack_eq N F h0 hs Reach.refl hv (stval a hv)
  obtain ⟨x, hx, hmax⟩ := max_exists N hcont F hi ⟨_, sh_mem h0 ha₀⟩
  have hvx := ofSh_valid h0 hi hx
  -- one attack is never better than `x`
  have one : ∀ a : Attack V, a.Valid M.G c₀ i →
      attackValue M s c₀ i [a] ≤ attackValue M s c₀ i [ofSh c₀ i x] := by
    intro a hv
    rw [aval a hv, aval _ hvx, sh_ofSh h0 hi hx]
    exact hmax _ (sh_mem h0 hv)
  -- after a victory on one front
  set d : V → Config V := fun j => conf c₀ i (Pi.single j 1) {j} with hd
  let B : V → Prop := fun j => Nbr M.G c₀ i j ∧ ∃ l, l ≠ [] ∧ ValidPlan M i (d j) l ∧
    ∀ l', l' ≠ [] → ValidPlan M i (d j) l' → attackValue M s (d j) i l' ≤ attackValue M s (d j) i l
  have aft : ∀ a : Attack V, a.Valid M.G c₀ i → ∀ j, a.targets = {j} →
      after M c₀ i a {j} = d j := by
    intro a hv j ht
    rw [conf_after h0 hv (by rw [ht]) ⟨j, by simp⟩, sh_one h0 hv ht]
  have two : ∀ a : Attack V, a.Valid M.G c₀ i → ∀ j, a.targets = {j} → ∀ l, l ≠ [] →
      attackValue M s c₀ i (a :: l) = win M.f (c₀.res i) (c₀.res j) * attackValue M s (d j) i l := by
    intro a hv j ht l _
    have e0 : payoff M s i (after M c₀ i a ∅) ∅ = 0 := by
      refine E_inactive hh h0 hs _ _ (Reach.step Reach.refl hv (N.all _ _ _) (empty_subset _)) ?_
      rw [active_lose hh hv]; simp
    unfold attackValue
    rw [exec_one N.poor.pos h0 _ l hv ht, e0, mul_zero, add_zero, aft a hv j ht]
  have hB : ∀ j, Nbr M.G c₀ i j → (∃ l, l ≠ [] ∧ ValidPlan M i (d j) l) → B j := by
    intro j hj hl
    have hv := single_valid h0 hi hj
    have ht : (single c₀ i j).targets = {j} := rfl
    have hr' : Reach M c₀ (d j) := aft _ hv j ht ▸ Reach.step Reach.refl hv (N.all _ _ _) (by rw [ht])
    have hcd : (d j).active.card < c₀.active.card := aft _ hv j ht ▸ card_after_lt hh hv (by rw [ht])
    have hia : i ∈ (d j).active := by
      obtain ⟨l, h1, h2⟩ := hl
      cases l with
      | nil => exact absurd rfl h1
      | cons a l => exact h2.1.active
    exact ⟨hj, best_exists_three hh N.conn N.poor N.zero hcont N.all h0 s (d j)
      (by have := F.card; omega) hr' hs (fun c' hr hc => hlow c' hr (hc.trans hcd)) i hia hl⟩
  let cand : Option (Option V) → List (Attack V) := fun o => match o with
    | none => []
    | some none => [ofSh c₀ i x]
    | some (some j) => if h : B j then single c₀ i j :: h.2.choose else []
  have cv : ∀ o, ValidPlan M i c₀ (cand o) := by
    intro o
    match o with
    | none => exact trivial
    | some none => exact ⟨hvx, N.all _ _ _, trivial⟩
    | some (some j) =>
      simp only [cand]
      split_ifs with h
      · have hv := single_valid h0 hi h.1
        refine ⟨hv, N.all _ _ _, ?_⟩
        have e : (single c₀ i j).targets = {j} := rfl
        rw [e, aft _ hv j rfl]; exact h.2.choose_spec.2.1
      · exact trivial
  obtain ⟨o, ho⟩ := Finite.exists_max fun o => pick M s (fun c' => c'.res i) c₀ P i (cand o)
  refine ⟨cand o, cv o, fun l hl => ?_⟩
  cases l with
  | nil => exact ho none
  | cons a l =>
    rw [pick_attack s c₀ P i (List.cons_ne_nil _ _)]
    have hv := hl.1
    have b1 : attackValue M s c₀ i [a] ≤ pick M s (fun c' => c'.res i) c₀ P i (cand o) := by
      refine (one a hv).trans ?_
      have := ho (some none)
      simp only [cand] at this
      rwa [pick_attack s c₀ P i (List.cons_ne_nil _ _)] at this
    by_cases hnil : l = []
    · rw [hnil]; exact b1
    by_cases h2 : 2 ≤ a.targets.card
    · refine le_trans (le_of_eq ?_) b1
      have e := conf_after h0 hv (Subset.refl _) hv.nonempty
      have q1 := small_value N F h0 Reach.refl hlow hv (Subset.refl _) h2 (l := l) (e ▸ hl.2.2)
      have q2 := small_value N F h0 Reach.refl hlow hv (Subset.refl _) h2 (l := []) trivial
      rw [← e] at q1 q2
      unfold attackValue
      simp only [exec]
      refine sum_congr rfl fun W _ => ?_
      split_ifs with hWt
      · rw [hWt, q1, ← q2]; rfl
      · rfl
    · obtain ⟨j, ht⟩ : ∃ j, a.targets = {j} := card_eq_one.1 (by
        have := card_pos.2 hv.nonempty; omega)
      have hj : Nbr M.G c₀ i j := hv.nbr j (by rw [ht]; simp)
      have hl2 : ValidPlan M i (d j) l := by
        have := hl.2.2
        rwa [ht, aft a hv j ht] at this
      have hBj := hB j hj ⟨l, hnil, hl2⟩
      rw [two a hv j ht l hnil]
      have h3 := ho (some (some j))
      simp only [cand, hBj, dite_true] at h3
      have hvj := single_valid h0 hi hj
      rw [pick_attack s c₀ P i (List.cons_ne_nil _ _),
        two _ hvj j rfl _ hBj.2.choose_spec.1] at h3
      refine le_trans (mul_le_mul_of_nonneg_left (hBj.2.choose_spec.2.2 l hnil hl2)
        (win_nonneg N.poor.pos (h0.pos i hi) (h0.pos j hj.mem_right)).le) h3

/-- **Existence with four rulers.**  For every map, every contest function that is poor-rewarding,
continuous and zero at zero, and every division of the army allowed, the game started at a state
with at most four rulers has a pure Markov perfect equilibrium. -/
theorem exists_mpe_four (N : Nice M) (hcont : ContinuousOn M.f (Set.Ici 0)) (h0 : Good c₀)
    (hcard : c₀.active.card ≤ 4) : ∃ s, IsMPE M c₀ s := by
  classical
  have three : ∀ (s : Profile V) (c : Config V), c.active.card ≤ 3 → Reach M c₀ c → Feasible M c₀ s →
      (∀ c', Reach M c₀ c' → c'.active.card < c.active.card → IsMPE M c' s) →
      ∀ P, ∀ i ∈ c.active, (Best M s c P i).Nonempty := by
    intro s c h3 hr hs hlow P i hi
    by_cases hex : ∃ l, l ≠ [] ∧ ValidPlan M i c l
    · obtain ⟨l, h1, h2, h3⟩ := best_exists_three N.heir N.conn N.poor N.zero hcont N.all h0 s c h3
        hr hs hlow i hi hex
      rcases le_total (attackValue M s c i l) (pick M s (fun c' => c'.res i) c P i []) with h | h
      · refine ⟨[], trivial, fun l' hl' => ?_⟩
        by_cases hne : l' = []
        · rw [hne]
        · rw [pick_attack s c P i hne]; exact (h3 l' hne hl').trans h
      · refine ⟨l, h2, fun l' hl' => ?_⟩
        rw [pick_attack s c P i h1]
        by_cases hne : l' = []
        · rw [hne]; exact h
        · rw [pick_attack s c P i hne]; exact h3 l' hne hl'
    · refine ⟨[], trivial, fun l' hl' => ?_⟩
      by_cases hne : l' = []
      · rw [hne]
      · exact absurd ⟨l', hne, hl'⟩ hex
  by_cases h4 : c₀.active.card = 4
  · obtain ⟨w, hw, hmin⟩ := c₀.active.exists_min_image c₀.res (card_pos.1 (by omega))
    have F : Four M (c₀.res w) (total c₀) c₀ := ⟨h0, h4, h0.pos w hw, hmin, rfl⟩
    obtain ⟨s, hs, _⟩ := exists_mpe_follow N.heir N.poor.pos h0
      (favSel M (c₀.res w) (total c₀) c₀)
      (fun s c P hr hs hlow hsel _ i hi _ => by
        rcases hr.eq_or_lt N.heir with rfl | h
        · exact four_best N hcont F hs hlow hsel P hi
        · exact three s c (by omega) hr hs hlow P i hi)
      (fun c P i A hA => favSel_mem hA)
    exact ⟨s, hs⟩
  · obtain ⟨s, hs, _⟩ := exists_mpe_follow N.heir N.poor.pos h0
      (fun _ _ _ A => if h : A.Nonempty then h.choose else [])
      (fun s c P hr hs hlow _ _ i hi _ => three s c (by
        rcases hr.eq_or_lt N.heir with rfl | h <;> omega) hr hs hlow P i hi)
      (fun c P i A hA => by simp only [hA, dite_true]; exact hA.choose_spec)
    exact ⟨s, hs⟩

end SR01
