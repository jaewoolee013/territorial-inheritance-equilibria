/- SR02Conf: states after one attack by `i`, as functions of the shares of his army. -/
import SR02Fav
import SR01Asym

open Finset

namespace SR01

variable {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c c₀ : Config V} {i j k z : V}
  {a : Attack V} {W : Finset V} {s : Profile V} {m : ℝ}

/-- Resources after `i` has beaten exactly the rulers in `W`. -/
def rhoB (r : V → ℝ) (i : V) (x : V → ℝ) (W : Finset V) (j : V) : ℝ :=
  if j = i then ∑ k ∈ W, (r i * x k + r k) else if j ∈ W then 0 else r j + r i * x j

/-- The state after `i` has beaten exactly the rulers in `W ≠ ∅`. -/
def conf (c : Config V) (i : V) (x : V → ℝ) (W : Finset V) : Config V :=
  ⟨fun v => if c.owner v ∈ W then i else c.owner v, rhoB c.res i x W⟩

theorem conf_after (hc : Good c) (hv : a.Valid M.G c i) (hW : W ⊆ a.targets) (hne : W.Nonempty) :
    after M c i a W = conf c i (sh c i a) W := by
  have hr := fun z => res_mul_sh (a := a) hc hv.active z
  ext v
  · simp only [after, conf, hne.ne_empty, false_and, ite_false]
  · simp only [after, conf, rhoB, hr]
    split_ifs with h1 h2 h3
    · exact sum_congr rfl fun k hk => by simp [stk, hW hk]
    · rfl
    · simp [stk, h3]
    · simp [stk, h3]

theorem conf_active (hi : i ∈ c.active) (hW : W ⊆ c.active.erase i) (x : V → ℝ) :
    (conf c i x W).active = c.active \ W := by
  have hiW : i ∉ W := fun h => (mem_erase.1 (hW h)).1 rfl
  ext z
  rw [mem_active, mem_sdiff, mem_active]
  simp only [conf]
  constructor
  · rintro ⟨v, hv⟩
    split_ifs at hv with h
    · subst hv; exact ⟨mem_active.1 hi, hiW⟩
    · subst hv; exact ⟨⟨v, rfl⟩, h⟩
  · rintro ⟨⟨v, hv⟩, h⟩
    exact ⟨v, by rw [ite_eq_right (by rw [hv]; exact h), hv]⟩

theorem rho_total {N : V → V → Prop} {r x : V → ℝ} (hN : ¬ N i i) (hx : x ∈ Shares N i)
    (hiW : i ∉ W) : ∑ j, rhoB r i x W j = ∑ j, r j := by
  have xi : x i = 0 := hx.2.1 i hN
  have e1 : ∑ j, rhoB r i x W j = ∑ k ∈ W, (r i * x k + r k)
      + ∑ j ∈ univ.erase i, (if j ∈ W then 0 else r j + r i * x j) := by
    rw [← add_sum_erase _ _ (mem_univ i)]
    congr 1
    · simp [rhoB]
    · exact sum_congr rfl fun j hj => by simp [rhoB, (mem_erase.1 hj).1]
  have e2 : ∑ k ∈ W, (r i * x k + r k)
      = ∑ j ∈ univ.erase i, (if j ∈ W then r j + r i * x j else 0) := by
    rw [← sum_filter]
    refine sum_congr ?_ fun k _ => add_comm _ _
    ext k; simp only [mem_filter, mem_erase, mem_univ, and_true]
    exact ⟨fun h => ⟨fun e => hiW (e ▸ h), h⟩, fun h => h.2⟩
  rw [e1, e2, ← sum_add_distrib]
  have e3 : ∀ j ∈ univ.erase i, ((if j ∈ W then r j + r i * x j else 0)
      + if j ∈ W then 0 else r j + r i * x j) = r j + r i * x j := fun j _ => by
    split_ifs <;> ring
  rw [sum_congr rfl e3, sum_add_distrib, ← mul_sum]
  have h1 := add_sum_erase univ x (mem_univ i)
  have h2 := add_sum_erase univ r (mem_univ i)
  rw [xi, zero_add, hx.2.2] at h1
  rw [h1]; linarith

theorem rhoB_low {N : V → V → Prop} {x : V → ℝ} (hc : Good c) (hi : i ∈ c.active)
    (hlow : ∀ z ∈ c.active, m ≤ c.res z) (hx : x ∈ Shares N i) (hW : W ⊆ c.active.erase i)
    (hne : W.Nonempty) (hz : z ∈ c.active \ W) : m ≤ rhoB c.res i x W z := by
  have pi := hc.pos i hi
  have hz' := mem_sdiff.1 hz
  unfold rhoB
  split_ifs with h1 h2
  · obtain ⟨k, hk⟩ := hne
    have h3 : ∀ w ∈ W, 0 ≤ c.res i * x w + c.res w := fun w _ =>
      add_nonneg (mul_nonneg pi.le (hx.1 w)) (hc.res_nonneg w)
    refine le_trans ?_ (single_le_sum h3 hk)
    have := hlow k (mem_erase.1 (hW hk)).2
    have := mul_nonneg pi.le (hx.1 k)
    linarith
  · exact absurd h2 hz'.2
  · have := hlow z hz'.1
    have := mul_nonneg pi.le (hx.1 z)
    linarith

theorem conf_good (hc : Good c) (hi : i ∈ c.active) (hm : 0 < m)
    (hlow : ∀ z ∈ c.active, m ≤ c.res z) {N : V → V → Prop} (hN : ∀ z, N i z → z ∈ c.active)
    {x : V → ℝ} (hx : x ∈ Shares N i)
    (hW : W ⊆ c.active.erase i) (hne : W.Nonempty) : Good (conf c i x W) := by
  constructor
  · intro z hz
    rw [conf_active hi hW] at hz
    exact hm.trans_le (rhoB_low hc hi hlow hx hW hne hz)
  · intro z hz
    rw [conf_active hi hW, mem_sdiff, not_and_or, not_not] at hz
    have hiz : z ≠ i := by
      rintro rfl
      rcases hz with h | h
      · exact h hi
      · exact (mem_erase.1 (hW h)).1 rfl
    show rhoB c.res i x W z = 0
    unfold rhoB
    rw [ite_eq_right hiz]
    split_ifs with h
    · rfl
    · have h1 := hz.resolve_right h
      rw [hc.zero z h1, hx.2.1 z (fun h2 => h1 (hN z h2))]; ring

theorem rho_continuous (r : V → ℝ) (i : V) (W : Finset V) : Continuous fun x : V → ℝ => rhoB r i x W := by
  refine continuous_pi fun j => ?_
  unfold rhoB
  split_ifs <;> fun_prop

/-- The ruler whose kingdom is larger in `c` than in `c₀`. -/
def Grown (c₀ c : Config V) (z : V) : Prop := ∃ v, c.owner v = z ∧ c₀.owner v ≠ z

theorem grown_conf {x : V → ℝ} :
    Grown c (conf c i x W) z → z = i := by
  rintro ⟨v, h1, h2⟩
  simp only [conf] at h1
  split_ifs at h1 with h
  · exact h1.symm
  · exact absurd h1 h2

theorem grown_conf' {x : V → ℝ} (hW : W ⊆ c.active.erase i) (hne : W.Nonempty) :
    Grown c (conf c i x W) i := by
  obtain ⟨k, hk⟩ := hne
  have h := mem_erase.1 (hW hk)
  obtain ⟨v, hv⟩ := mem_active.1 h.2
  exact ⟨v, by simp [conf, hv, hk], by rw [hv]; exact h.1⟩

/-- Systems that describe equilibrium play at `c`. -/
def Sys (M : Model V) (m T : ℝ) (c : Config V) : Set (Om V) :=
  {ω | Rel M.f (M.f m) T c.active (Nbr M.G c) c.res ω} ∩ Set.Icc (bnd V 0) (bnd V (max 1 T))

theorem sys_compact (N : Nice M) (hcont : ContinuousOn M.f (Set.Ici 0)) (hm : 0 < m) (T : ℝ)
    (c : Config V) : IsCompact (Sys M m T c) := by
  refine isCompact_Icc.inter_left ?_
  exact (rel_closed hcont (N.poor.pos m hm) T c.active (Nbr M.G c)).preimage
    (f := fun ω : Om V => (c.res, ω)) (continuous_const.prodMk continuous_id)

theorem sys_nonempty (N : Nice M) (hcont : ContinuousOn M.f (Set.Ici 0)) (hm : 0 < m) {T : ℝ}
    (R : Rich3 M m T c) : (Sys M m T c).Nonempty := by
  classical
  have hatt : Attained M c := fun s c' hr hs hlow =>
    best_exists_three N.heir N.conn N.poor N.zero hcont N.all R.good s c' (by
      rcases hr.eq_or_lt N.heir with h | h
      · rw [h, R.card]
      · rw [R.card] at h; exact h.le) hr hs hlow
  obtain ⟨s, hs, _⟩ := exists_mpe_warlike N.heir N.poor.pos R.good hatt
  obtain ⟨ω, h1, h2, _⟩ := rel_of_mpe N hm R hs
  exact ⟨ω, h1, h2⟩

/-- `ω` is an equilibrium system at `c` that is best for the ruler whose kingdom has grown. -/
def Fav (M : Model V) (m T : ℝ) (c₀ c : Config V) (ω : Om V) : Prop :=
  ω ∈ Sys M m T c ∧ ∀ z, Grown c₀ c z → ∀ ω' ∈ Sys M m T c, ω'.2.2 ∅ z ≤ ω.2.2 ∅ z

theorem fav_exists (N : Nice M) (hcont : ContinuousOn M.f (Set.Ici 0)) (hm : 0 < m) {T : ℝ}
    (R : Rich3 M m T c) (hu : ∀ z, Grown c₀ c z → z = i) : ∃ ω, Fav M m T c₀ c ω := by
  obtain ⟨ω, h1, h2⟩ := (sys_compact N hcont hm T c).exists_isMaxOn (sys_nonempty N hcont hm R)
    (f := fun ω : Om V => ω.2.2 ∅ i) (by fun_prop)
  exact ⟨ω, h1, fun z hz ω' h' => by rw [hu z hz]; exact h2 h'⟩

/-- A favourable system at `c`, if there is one. -/
noncomputable def favOf (M : Model V) (m T : ℝ) (c₀ c : Config V) : Om V :=
  open Classical in if h : ∃ ω, Fav M m T c₀ c ω then h.choose else bnd V 0

theorem favOf_spec {T : ℝ} (h : ∃ ω, Fav M m T c₀ c ω) : Fav M m T c₀ c (favOf M m T c₀ c) := by
  classical
  unfold favOf; rw [dite_eq_left h]; exact h.choose_spec

/-- Selection rule: with three rulers follow the favourable system, otherwise any best reply. -/
noncomputable def favSel (M : Model V) (m T : ℝ) (c₀ : Config V) (c : Config V) (P : Finset V)
    (i : V) (A : Set (List (Attack V))) : List (Attack V) :=
  open Classical in
  if planOf c (favOf M m T c₀ c) P i ∈ A then planOf c (favOf M m T c₀ c) P i
  else if h : A.Nonempty then h.choose else []

theorem favSel_mem {T : ℝ} {P : Finset V} {A : Set (List (Attack V))} (hA : A.Nonempty) :
    favSel M m T c₀ c P i A ∈ A := by
  classical
  unfold favSel
  split_ifs with h
  · exact h
  · exact hA.choose_spec

theorem favSel_eq {T : ℝ} {P : Finset V} {A : Set (List (Attack V))}
    (h : planOf c (favOf M m T c₀ c) P i ∈ A) :
    favSel M m T c₀ c P i A = planOf c (favOf M m T c₀ c) P i := by
  classical
  unfold favSel; rw [ite_eq_left h]

end SR01
