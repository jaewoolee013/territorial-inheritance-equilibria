/- SR01Few: values with one or two rulers left, and connectivity. -/
import SR01Equil

open Finset

namespace SR01

variable {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c c₀ : Config V} {i : V}
  {a : Attack V} {W : Finset V}

omit [Fintype V] [DecidableEq V] in
theorem Nbr.symm {G : SimpleGraph V} {j : V} (h : Nbr G c i j) : Nbr G c j i := by
  obtain ⟨h1, u, v, h2, h3, h4⟩ := h
  exact ⟨h1.symm, v, u, h3, h2, h4.symm⟩

theorem Nbr.mem_right {G : SimpleGraph V} {j : V} (h : Nbr G c i j) : j ∈ c.active := by
  obtain ⟨_, _, v, _, h3, _⟩ := h
  exact mem_active.2 ⟨v, h3⟩

/-- On a connected map a proper nonempty group of rulers has a neighbour outside the group. -/
theorem exists_nbr {G : SimpleGraph V} (hG : G.Connected) (S : Finset V)
    (h1 : ∃ i ∈ c.active, i ∈ S) (h2 : ∃ j ∈ c.active, j ∉ S) :
    ∃ i ∈ S, ∃ j ∈ c.active, j ∉ S ∧ Nbr G c i j := by
  obtain ⟨i, hi, hiS⟩ := h1
  obtain ⟨j, hj, hjS⟩ := h2
  obtain ⟨u, hu⟩ := mem_active.1 hi
  obtain ⟨v, hv⟩ := mem_active.1 hj
  obtain ⟨p⟩ := hG.preconnected u v
  obtain ⟨d, _, hd1, hd2⟩ := p.exists_boundary_dart {x | c.owner x ∈ S}
    (by simpa [hu] using hiS) (by simpa [hv] using hjS)
  refine ⟨c.owner d.fst, hd1, c.owner d.snd, mem_active.2 ⟨_, rfl⟩, hd2, ?_, d.fst, d.snd, rfl, rfl,
    d.adj⟩
  intro e; exact hd2 (by simpa [e] using hd1)

/-- With one ruler left the game is over. -/
theorem E_one (hh : HeirOK M) {s : Profile V} (hs : Feasible M c₀ s) (hr : Reach M c₀ c)
    (h1 : c.active.card ≤ 1) (φ : Config V → ℝ) {P : Finset V} (hP : P ⊆ c.active) :
    E M s φ c P = φ c := by
  refine peaceful_value hh hs hr φ P (fun Q _ _ i hi hiQ => ?_) hP
  have hv := hs c hr Q i hi hiQ
  cases hl : s c Q i with
  | nil => rfl
  | cons a l =>
    rw [hl] at hv
    obtain ⟨j, hj⟩ := hv.1.nonempty
    have := card_le_one.1 h1 j (hv.1.targets_active hj) i hi
    exact absurd (this ▸ hj) hv.1.not_mem

/-- Eliminated rulers get nothing. -/
theorem E_inactive (hh : HeirOK M) (h0 : Good c₀) {s : Profile V} (hs : Feasible M c₀ s) :
    ∀ c P, Reach M c₀ c → i ∉ c.active → E M s (fun c' => c'.res i) c P = 0 := by
  refine state_ind fun c P ih1 ih2 hr hi => ?_
  rcases sdiff_eq_empty_or c P with h | h
  · rw [E_done h]; exact (hr.good hh h0).zero i hi
  · have h' : c.active \ P ≠ ∅ := by intro e; rw [e] at h; simp at h
    rw [E_avg hh (fun i hi hiP => hs c hr P i hi hiP) h']
    refine div_eq_zero_iff.2 (Or.inl (sum_eq_zero fun j hj => ?_))
    obtain ⟨hj1, hj2⟩ := mem_sdiff.1 hj
    unfold pick
    split_ifs with h1
    · exact ih2 j hj1 hj2 hr hi
    · exact exec_const hh (A := c.active)
        (fun c' hr' hA hc' => ih1 c' hc' ∅ hr' fun h => hi (hA h)) _ c hr (Subset.refl _)
        (hs c hr P j hj1 hj2) le_rfl (Or.inl h1)

/-- The whole army against one neighbour: the only kind of attack in the original model. -/
def single (c : Config V) (i j : V) : Attack V := ⟨{j}, fun _ => c.res i⟩

theorem single_valid {G : SimpleGraph V} {j : V} (hc : Good c) (hi : i ∈ c.active)
    (h : Nbr G c i j) : (single c i j).Valid G c i where
  active := hi
  nonempty := ⟨j, by simp [single]⟩
  nbr k hk := by simp only [single, mem_singleton] at hk; subst hk; exact h
  pos k _ := hc.pos i hi
  total := by simp [single]

/-- Outcome of an attack with one target. -/
theorem exec_one (hf : ∀ x, 0 < x → 0 < M.f x) (hc : Good c) (F : Config V → ℝ)
    (l : List (Attack V)) {j : V} (hv : a.Valid M.G c i) (ht : a.targets = {j}) :
    exec M F i (a :: l) c = win M.f (c.res i) (c.res j) * exec M F i l (after M c i a {j})
      + win M.f (c.res j) (c.res i) * F (after M c i a ∅) := by
  have hs : a.stake j = c.res i := by have := hv.total; rwa [ht, sum_singleton] at this
  have hj : j ∈ a.targets := by rw [ht]; exact mem_singleton_self j
  have hne : (∅ : Finset V) ≠ {j} := (ne_empty_iff_nonempty.2 (singleton_nonempty j)).symm
  have hpw : ({j} : Finset V).powerset = {∅, {j}} := by
    ext k; simp [subset_singleton_iff]
  simp only [exec, ht, hpw]
  rw [sum_insert (by simp), sum_singleton, ite_eq_left rfl, ite_eq_right hne]
  simp only [prob, ht, prod_singleton, Finset.sdiff_self, prod_empty, mul_one, sdiff_empty,
    one_mul, hs]
  rw [one_sub_win hf (hc.pos i hv.active) (hc.pos j (hv.targets_active hj))]
  ring

/-- A plan made with two rulers left is a single attack on the opponent. -/
theorem plan_two {x y : V} (hxy : x ≠ y) (hA : c.active = {x, y})
    {l : List (Attack V)} (hl : l ≠ []) (hv : ValidPlan M x c l) :
    ∃ a, l = [a] ∧ a.Valid M.G c x ∧ M.allow c x a ∧ a.targets = {y} := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a l =>
    have ht : a.targets = {y} := by
      apply Subset.antisymm
      · intro k hk
        have h1 := hv.1.targets_active hk
        rw [hA, mem_insert, mem_singleton] at h1
        rcases h1 with rfl | rfl
        · exact absurd hk hv.1.not_mem
        · exact mem_singleton_self _
      · obtain ⟨k, hk⟩ := hv.1.nonempty
        have h1 := hv.1.targets_active hk
        rw [hA, mem_insert, mem_singleton] at h1
        rcases h1 with rfl | rfl
        · exact absurd hk hv.1.not_mem
        · exact singleton_subset_iff.2 hk
    refine ⟨a, ?_, hv.1, hv.2.1, ht⟩
    cases l with
    | nil => rfl
    | cons a' l' =>
      exfalso
      have h2 := hv.2.2.1
      obtain ⟨k, hk⟩ := h2.nonempty
      have h3 := h2.targets_active hk
      rw [active_win hv.1 (Subset.refl _) hv.1.nonempty, hA, ht, mem_sdiff, mem_insert,
        mem_singleton] at h3
      rcases h3 with ⟨rfl | rfl, h4⟩
      · exact h2.not_mem hk
      · exact h4 rfl

theorem win_two (hh : HeirOK M) {x y : V} (hxy : x ≠ y) (hA : c.active = {x, y})
    (hv : a.Valid M.G c x) (ht : a.targets = {y}) :
    (after M c x a {y}).active = {x} ∧ (after M c x a ∅).active = {y} ∧
    (after M c x a {y}).res x = c.res x + c.res y ∧ (after M c x a ∅).res y = c.res x + c.res y ∧
    (after M c x a {y}).res y = 0 ∧ (after M c x a ∅).res x = 0 := by
  have hs : a.stake y = c.res x := by have := hv.total; rwa [ht, sum_singleton] at this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [active_win hv (by rw [ht]) (singleton_nonempty y), hA]
    ext k; simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact h1
      · exact absurd h1 h2
    · rintro rfl; exact ⟨Or.inl rfl, hxy⟩
  · rw [active_lose hh hv, hA]
    ext k; simp only [mem_erase, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h2, h1 | h1⟩
      · exact absurd h1 h2
      · exact h1
    · rintro rfl; exact ⟨hxy.symm, Or.inr rfl⟩
  · simp [after, hs]
  · simp [after, hxy.symm, ht, hs, add_comm]
  · simp [after, hxy.symm]
  · simp [after]

/-- Any attack made with two rulers left has the same value for each of the two. -/
theorem pick_two (hh : HeirOK M) (hf : ∀ x, 0 < x → 0 < M.f x) {s : Profile V}
    (hs : Feasible M c₀ s) (hr : Reach M c₀ c) (hc : Good c)
    {x y : V} (hxy : x ≠ y) (hA : c.active = {x, y}) {P : Finset V} {l : List (Attack V)}
    (hl : l ≠ []) {k : V} (hk : k ∈ c.active) (hv : ValidPlan M k c l) :
    pick M s (fun c' => c'.res x) c P k l = (c.res x + c.res y) * win M.f (c.res x) (c.res y) := by
  simp only [pick, hl, ite_false]
  rw [hA, mem_insert, mem_singleton] at hk
  have hone : ∀ c' : Config V, Reach M c₀ c' → ∀ z, c'.active = {z} →
      E M s (fun c' => c'.res x) c' ∅ = c'.res x := fun c' hr' z hz =>
    E_one hh hs hr' (by rw [hz, card_singleton]) _ (empty_subset _)
  rcases hk with rfl | rfl
  · obtain ⟨a, rfl, hav, hal, ht⟩ := plan_two hxy hA hl hv
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := win_two hh hxy hA hav ht
    have r1 := Reach.step hr hav hal (W := {y}) (by rw [ht])
    have r2 := Reach.step hr hav hal (W := ∅) (empty_subset _)
    rw [exec_one hf hc _ _ hav ht]
    simp only [exec]
    rw [hone _ r1 _ h1, hone _ r2 _ h2, h3, h6]; ring
  · have hA' : c.active = {k, x} := by rw [hA, pair_comm]
    obtain ⟨a, rfl, hav, hal, ht⟩ := plan_two hxy.symm hA' hl hv
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := win_two hh hxy.symm hA' hav ht
    have r1 := Reach.step hr hav hal (W := {x}) (by rw [ht])
    have r2 := Reach.step hr hav hal (W := ∅) (empty_subset _)
    rw [exec_one hf hc _ _ hav ht]
    simp only [exec]
    rw [hone _ r1 _ h1, hone _ r2 _ h2, h4, h5]; ring

/-- The original one-front attacks are allowed. -/
def SinglesOK (M : Model V) : Prop := ∀ c i j, Nbr M.G c i j → M.allow c i (single c i j)

/-- **Two rulers.**  In every equilibrium the value of a two-ruler state is that of a fight. -/
theorem value_two (hh : HeirOK M) (hG : M.G.Connected) (hf : PoorRewarding M.f)
    (hD : SinglesOK M) (h0 : Good c₀) {s : Profile V} (h : IsMPE M c₀ s) (hr : Reach M c₀ c)
    {x y : V} (hxy : x ≠ y) (hA : c.active = {x, y}) :
    E M s (fun c' => c'.res x) c ∅ = (c.res x + c.res y) * win M.f (c.res x) (c.res y) := by
  have hc := hr.good hh h0
  have hpk := fun P k l hl hk hv =>
    pick_two hh hf.pos h.feasible hr hc hxy hA (P := P) (l := l) hl (k := k) hk hv
  have hA' : c.active = {y, x} := by rw [hA, pair_comm]
  have hpk' := fun P k l hl hk hv =>
    pick_two hh hf.pos h.feasible hr hc hxy.symm hA' (P := P) (l := l) hl (k := k) hk hv
  have hx : x ∈ c.active := by rw [hA]; simp
  have hy : y ∈ c.active := by rw [hA]; simp
  have px := hc.pos x hx
  have py := hc.pos y hy
  -- the two are neighbours
  have hnb : Nbr M.G c x y := by
    obtain ⟨i, hi, j, hj, hj', hn⟩ := exists_nbr (c := c) hG {x} ⟨x, hx, by simp⟩
      ⟨y, hy, by simpa using hxy.symm⟩
    rw [mem_singleton] at hi hj'
    subst hi
    rw [hA, mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact absurd rfl hj'
    · exact hn
  have hsum := win_add hf.pos px py
  -- a strict difference in resources makes the state conflictual
  have strict : ∀ u v : V, u ∈ c.active → v ∈ c.active → c.active = {u, v} → Nbr M.G c u v →
      c.res u < c.res v → Conflictual s c := by
    intro u v hu hv hAu hn huv
    have hne : u ≠ v := hn.1
    have hp1 := fun P k l hl hk hv =>
      pick_two hh hf.pos h.feasible hr hc hne hAu (P := P) (l := l) hl (k := k) hk hv
    have hAv : c.active = {v, u} := by rw [hAu, pair_comm]
    have hp2 := fun P k l hl hk hv =>
      pick_two hh hf.pos h.feasible hr hc hne.symm hAv (P := P) (l := l) hl (k := k) hk hv
    have hgain := hf.poor _ _ (hc.pos u hu) huv
    have hplan : ValidPlan M u c [single c u v] := ⟨single_valid hc hu hn, hD c u v hn, trivial⟩
    have hval : c.res u < attackValue M s c u [single c u v] := by
      rw [← pick_attack s c ∅ u (List.cons_ne_nil _ _), hp1 ∅ u _ (List.cons_ne_nil _ _) hu hplan]
      exact hgain
    refine (S1_dichotomy hh h hr fun k hk => ?_).resolve_left
      (not_peaceful_of_gain hh h hr hu (List.cons_ne_nil _ _) hplan hval)
    rw [hAu, mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact Or.inl ⟨_, List.cons_ne_nil _ _, hplan, hval⟩
    · refine Or.inr fun l hl hvl => ?_
      rw [← pick_attack s c ∅ k hl, hp2 ∅ k l hl hv hvl]
      have e : win M.f (c.res k) (c.res u) = 1 - win M.f (c.res u) (c.res k) := by
        linarith [win_add hf.pos (hc.pos u hu) (hc.pos k hv)]
      rw [e]; linarith
  rcases lt_trichotomy (c.res x) (c.res y) with hlt | heq | hgt
  · exact E_of_conflictual' hh h.feasible hr (strict x y hx hy hA hnb hlt) _ _
      fun P _ k hk hkP hne => hpk P k _ hne hk (h.feasible c hr P k hk hkP)
  · refine E_of_const hh h.feasible hr _ _ ?_
      (fun P _ k hk hkP hne => hpk P k _ hne hk (h.feasible c hr P k hk hkP)) ∅ (empty_subset _)
    have h1 := hf.pos _ py
    rw [heq]; unfold win; field_simp
  · exact E_of_conflictual' hh h.feasible hr (strict y x hy hx hA' hnb.symm hgt) _ _
      fun P _ k hk hkP hne => hpk P k _ hne hk (h.feasible c hr P k hk hkP)

end SR01
