/- SR01Equil: one-shot deviations, and the dichotomy between peace and conflict. -/
import SR01Basic

open Finset

namespace SR01

variable {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c c₀ : Config V} {i : V}
  {a : Attack V} {W : Finset V}

/-- Induction over states: later rounds first, then longer peace sets. -/
theorem state_ind {p : Config V → Finset V → Prop}
    (H : ∀ c P, (∀ c' : Config V, c'.active.card < c.active.card → ∀ Q, p c' Q) →
      (∀ i ∈ c.active, i ∉ P → p c (insert i P)) → p c P) : ∀ c P, p c P := by
  have key : ∀ n (c : Config V), c.active.card = n → ∀ P, p c P := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro c hc
      have inner : ∀ m P, (c.active \ P).card = m → p c P := by
        intro m
        induction m using Nat.strong_induction_on with
        | _ m ih2 =>
          intro P hP
          refine H c P (fun c' hc' Q => ih _ (hc ▸ hc') c' rfl Q) fun i hi hiP => ?_
          refine ih2 _ ?_ (insert i P) rfl
          rw [← hP]
          apply card_lt_card
          rw [ssubset_iff_of_subset]
          · exact ⟨i, by simp [hi, hiP], by simp⟩
          · intro x hx
            simp only [mem_sdiff, mem_insert, not_or] at hx ⊢
            exact ⟨hx.1, hx.2.2⟩
      exact fun P => inner _ P rfl
  exact fun c P => key _ c rfl P

theorem Reach.trans {c₁ c₂ : Config V} (h1 : Reach M c₀ c₁) (h2 : Reach M c₁ c₂) :
    Reach M c₀ c₂ := by
  induction h2 with
  | refl => exact h1
  | step _ ha hal hW ih => exact Reach.step ih ha hal hW

theorem sdiff_eq_empty_or (c : Config V) (P : Finset V) :
    c.active \ P = ∅ ∨ 0 < ((c.active \ P).card : ℝ) := by
  rcases (c.active \ P).eq_empty_or_nonempty with h | h
  · exact Or.inl h
  · exact Or.inr (by exact_mod_cast card_pos.2 h)

/-- `E` at a state only depends on the plans used at this state and later. -/
theorem E_congr (hh : HeirOK M) {s s' : Profile V} (hs : Feasible M c₀ s) (hs' : Feasible M c₀ s')
    (φ : Config V → ℝ) (A : Config V → Finset V → Prop)
    (hA1 : ∀ c P, A c P → ∀ i, A c (insert i P))
    (hA2 : ∀ c P, A c P → ∀ c' : Config V, c'.active.card < c.active.card → A c' ∅)
    (heq : ∀ c P, A c P → ∀ i ∈ c.active, i ∉ P → s c P i = s' c P i) :
    ∀ c P, Reach M c₀ c → A c P → E M s φ c P = E M s' φ c P := by
  refine state_ind fun c P ih1 ih2 hr hAP => ?_
  rcases sdiff_eq_empty_or c P with h | h
  · rw [E_done h, E_done h]
  · have h' : c.active \ P ≠ ∅ := by
      intro e; rw [e] at h; simp at h
    rw [E_avg hh (fun i hi hiP => hs c hr P i hi hiP) h',
      E_avg hh (fun i hi hiP => hs' c hr P i hi hiP) h']
    congr 1
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨hi1, hi2⟩ := mem_sdiff.1 hi
    rw [← heq c P hAP i hi1 hi2]
    unfold pick
    split_ifs with h1
    · exact ih2 i hi1 hi2 hr (hA1 c P hAP i)
    · exact exec_congr_reach hh (N := c.active.card)
        (fun c' hr' hc' => ih1 c' hc' ∅ hr' (hA2 c P hAP c' hc')) _ c hr (hs c hr P i hi1 hi2)
        le_rfl (Or.inl h1)

/-- No profitable change of the plan at a single state. -/
def OneShot (M : Model V) (c₀ : Config V) (s : Profile V) : Prop :=
  ∀ c, Reach M c₀ c → ∀ P, P ⊆ c.active → ∀ i ∈ c.active, i ∉ P → ∀ l, ValidPlan M i c l →
    pick M s (fun c' => c'.res i) c P i l ≤ pick M s (fun c' => c'.res i) c P i (s c P i)

open Classical in
/-- `s` with the plan of `i` at `(c, P)` replaced by `l`. -/
noncomputable def Profile.change (s : Profile V) (c : Config V) (P : Finset V) (i : V)
    (l : List (Attack V)) : Profile V :=
  fun c' P' j => if c' = c ∧ P' = P ∧ j = i then l else s c' P' j

theorem IsMPE.oneShot (hh : HeirOK M) {s : Profile V} (h : IsMPE M c₀ s) : OneShot M c₀ s := by
  classical
  intro c hr P hP i hi hiP l hl
  set s' := s.change c P i l with hs'
  have hfeas : Feasible M c₀ s' := by
    intro c' hr' P' j hj hjP
    by_cases he : c' = c ∧ P' = P ∧ j = i
    · obtain ⟨rfl, rfl, rfl⟩ := he
      simpa [hs', Profile.change] using hl
    · simpa [hs', Profile.change, he] using h.feasible c' hr' P' j hj hjP
  have hopt := h.opt i s' hfeas (fun c' P' j hj => by simp [hs', Profile.change, hj]) c hr P hP hi hiP
  have hne : c.active \ P ≠ ∅ := by
    intro e
    have : i ∈ c.active \ P := mem_sdiff.2 ⟨hi, hiP⟩
    rw [e] at this; simp at this
  have hcard : (0:ℝ) < ((c.active \ P).card : ℝ) := by
    exact_mod_cast card_pos.2 (ne_empty_iff_nonempty.1 hne)
  -- later states are not affected
  have later : ∀ c' P', Reach M c₀ c' → (c'.active.card < c.active.card ∨ (c' = c ∧ i ∈ P')) →
      E M s' (fun c' => c'.res i) c' P' = E M s (fun c' => c'.res i) c' P' := by
    refine E_congr hh hfeas h.feasible _
      (fun c' P' => c'.active.card < c.active.card ∨ (c' = c ∧ i ∈ P')) ?_ ?_ ?_
    · rintro c' P' (h1 | ⟨h1, h2⟩) j
      · exact Or.inl h1
      · exact Or.inr ⟨h1, mem_insert_of_mem h2⟩
    · rintro c' P' (h1 | ⟨h1, h2⟩) c'' h3
      · exact Or.inl (h3.trans h1)
      · exact Or.inl (h1 ▸ h3)
    · rintro c' P' (h1 | ⟨h1, h2⟩) j hj hjP
      · have : c' ≠ c := by rintro rfl; exact lt_irrefl _ h1
        simp [hs', Profile.change, this]
      · have : j ≠ i := by rintro rfl; exact hjP h2
        simp [hs', Profile.change, this]
  have hpick : ∀ j l', j ∈ c.active → j ∉ P → ValidPlan M j c l' →
      (j = i ∨ s' c P j = s c P j) →
      (j = i ∨ pick M s' (fun c' => c'.res i) c P j l' = pick M s (fun c' => c'.res i) c P j l') ∧
      (j = i → pick M s' (fun c' => c'.res i) c P j l' = pick M s (fun c' => c'.res i) c P j l') := by
    intro j l' hj hjP hl' _
    have hex : l' ≠ [] → exec M (fun c' => E M s' (fun c' => c'.res i) c' ∅) j l' c
        = exec M (fun c' => E M s (fun c' => c'.res i) c' ∅) j l' c := fun hne' =>
      exec_congr_reach hh (N := c.active.card)
        (fun c' hr' hc' => later c' ∅ hr' (Or.inl hc')) _ c hr hl' le_rfl (Or.inl hne')
    constructor
    · by_cases hji : j = i
      · exact Or.inl hji
      · right
        unfold pick
        split_ifs with h1
        · -- the state `(c, insert j P)` may still contain `i`'s changed plan only at `(c, P)`
          refine E_congr hh hfeas h.feasible _
            (fun c' P' => c'.active.card < c.active.card ∨ (c' = c ∧ j ∈ P')) ?_ ?_ ?_ c _ hr
            (Or.inr ⟨rfl, mem_insert_self _ _⟩)
          · rintro c' P' (h1 | ⟨h1, h2⟩) k
            · exact Or.inl h1
            · exact Or.inr ⟨h1, mem_insert_of_mem h2⟩
          · rintro c' P' (h1 | ⟨h1, h2⟩) c'' h3
            · exact Or.inl (h3.trans h1)
            · exact Or.inl (h1 ▸ h3)
          · rintro c' P' (h1 | ⟨h1, h2⟩) k hk hkP
            · have : c' ≠ c := by rintro rfl; exact lt_irrefl _ h1
              simp [hs', Profile.change, this]
            · have : P' ≠ P := by rintro rfl; exact hjP h2
              simp [hs', Profile.change, this]
        · exact hex h1
    · rintro rfl
      unfold pick
      split_ifs with h1
      · exact later c _ hr (Or.inr ⟨rfl, mem_insert_self _ _⟩)
      · exact hex h1
  unfold payoff at hopt
  rw [E_avg hh (fun j hj hjP => hfeas c hr P j hj hjP) hne,
    E_avg hh (fun j hj hjP => h.feasible c hr P j hj hjP) hne,
    div_le_div_iff_of_pos_right hcard,
    ← add_sum_erase _ _ (mem_sdiff.2 ⟨hi, hiP⟩), ← add_sum_erase _ _ (mem_sdiff.2 ⟨hi, hiP⟩)] at hopt
  have hrest : ∑ j ∈ (c.active \ P).erase i, pick M s' (fun c' => c'.res i) c P j (s' c P j)
      = ∑ j ∈ (c.active \ P).erase i, pick M s (fun c' => c'.res i) c P j (s c P j) := by
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨hji, hj⟩ := mem_erase.1 hj
    obtain ⟨hj1, hj2⟩ := mem_sdiff.1 hj
    have e : s' c P j = s c P j := by simp [hs', Profile.change, hji]
    rw [e]
    exact ((hpick j _ hj1 hj2 (h.feasible c hr P j hj1 hj2) (Or.inr e)).1).resolve_left hji
  have hself : s' c P i = l := by simp [hs', Profile.change]
  rw [hrest, hself, (hpick i l hi hiP hl (Or.inl rfl)).2 rfl] at hopt
  linarith

theorem OneShot.isMPE (hh : HeirOK M) (hf : ∀ x, 0 < x → 0 < M.f x) (h0 : Good c₀)
    {s : Profile V} (hs : Feasible M c₀ s) (h : OneShot M c₀ s) : IsMPE M c₀ s := by
  refine ⟨hs, fun i s' hs' hother c hr P hP _ _ => ?_⟩
  unfold payoff
  have key : ∀ c P, Reach M c₀ c → P ⊆ c.active →
      E M s' (fun c' => c'.res i) c P ≤ E M s (fun c' => c'.res i) c P := by
    refine state_ind fun c P ih1 ih2 hr hP => ?_
    rcases sdiff_eq_empty_or c P with h1 | h1
    · rw [E_done h1, E_done h1]
    · have h' : c.active \ P ≠ ∅ := by
        intro e; rw [e] at h1; simp at h1
      rw [E_avg hh (fun i hi hiP => hs' c hr P i hi hiP) h',
        E_avg hh (fun i hi hiP => hs c hr P i hi hiP) h', div_le_div_iff_of_pos_right h1]
      refine sum_le_sum fun j hj => ?_
      obtain ⟨hj1, hj2⟩ := mem_sdiff.1 hj
      have step : ∀ l, ValidPlan M j c l →
          pick M s' (fun c' => c'.res i) c P j l ≤ pick M s (fun c' => c'.res i) c P j l := by
        intro l hl
        unfold pick
        split_ifs with h2
        · exact ih2 j hj1 hj2 hr (insert_subset hj1 hP)
        · exact exec_mono hh hf h0 (N := c.active.card)
            (fun c' hr' hc' => ih1 c' hc' ∅ hr' (empty_subset _)) l c hr hl le_rfl (Or.inl h2)
      by_cases hji : j = i
      · subst hji
        exact (step _ (hs' c hr P j hj1 hj2)).trans (h c hr P hP j hj1 hj2 _ (hs' c hr P j hj1 hj2))
      · rw [hother c P j hji]
        exact step _ (hs c hr P j hj1 hj2)
  exact key c P hr hP

/-- Expected final resources of `i` if he starts the plan `l` now. It does not depend on who
has already chosen peace. -/
noncomputable def attackValue (M : Model V) (s : Profile V) (c : Config V) (i : V)
    (l : List (Attack V)) : ℝ :=
  exec M (fun c' => payoff M s i c' ∅) i l c

/-- At `c` no ruler is exactly indifferent between his best attack and his present resources. -/
def NoTie (M : Model V) (s : Profile V) (c : Config V) : Prop :=
  ∀ i ∈ c.active, (∃ l, l ≠ [] ∧ ValidPlan M i c l ∧ c.res i < attackValue M s c i l) ∨
    ∀ l, l ≠ [] → ValidPlan M i c l → attackValue M s c i l < c.res i

theorem peaceful_value (hh : HeirOK M) {s : Profile V} (hs : Feasible M c₀ s)
    (hr : Reach M c₀ c) (φ : Config V → ℝ) (P : Finset V)
    (h : ∀ Q, P ⊆ Q → Q ⊆ c.active → ∀ i ∈ c.active, i ∉ Q → s c Q i = []) (hP : P ⊆ c.active) :
    E M s φ c P = φ c := by
  have key : ∀ m Q, (c.active \ Q).card = m → P ⊆ Q → Q ⊆ c.active → E M s φ c Q = φ c := by
    intro m
    induction m with
    | zero => intro Q hQ _ _; exact E_done (card_eq_zero.1 hQ)
    | succ m ih =>
      intro Q hQ h1 h2
      have h' : c.active \ Q ≠ ∅ := by intro e; rw [e] at hQ; simp at hQ
      rw [E_avg hh (fun i hi hiP => hs c hr Q i hi hiP) h']
      have : ∀ i ∈ c.active \ Q, pick M s φ c Q i (s c Q i) = φ c := by
        intro i hi
        obtain ⟨hi1, hi2⟩ := mem_sdiff.1 hi
        rw [h Q h1 h2 i hi1 hi2]
        simp only [pick, ite_true]
        refine ih (insert i Q) ?_ (h1.trans (subset_insert _ _)) (insert_subset hi1 h2)
        rw [sdiff_insert, card_erase_of_mem hi, hQ]; rfl
      rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
      have hc : ((c.active \ Q).card : ℝ) ≠ 0 := by rw [hQ]; positivity
      field_simp
  exact key _ P rfl (Subset.refl _) hP

/-- Core of the dichotomy: if a set `S` of rulers is exactly the set of those who attack when nobody
after them would, the configuration is peaceful or conflictual. -/
theorem dichotomy_core (hh : HeirOK M) {s : Profile V} (hs : Feasible M c₀ s) (hr : Reach M c₀ c)
    (S : V → Prop)
    (h1 : ∀ Q, Q ⊆ c.active → ∀ i ∈ c.active, i ∉ Q → ¬ S i →
      payoff M s i c (insert i Q) = c.res i → s c Q i = [])
    (h2 : ∀ Q, Q ⊆ c.active → ∀ i ∈ c.active, i ∉ Q → S i →
      payoff M s i c (insert i Q) = c.res i → s c Q i ≠ []) :
    ((∀ i ∈ c.active, ¬ S i) → Peaceful s c) ∧ ((∃ i ∈ c.active, S i) → Conflictual s c) := by
  classical
  -- after `P` only rulers outside `S` remain: they all keep the peace
  have tail : ∀ P, P ⊆ c.active → (∀ i ∈ c.active, i ∉ P → ¬ S i) →
      ∀ Q, P ⊆ Q → Q ⊆ c.active → ∀ i ∈ c.active, i ∉ Q → s c Q i = [] := by
    intro P hP hPS
    have : ∀ m Q, (c.active \ Q).card = m → P ⊆ Q → Q ⊆ c.active →
        ∀ i ∈ c.active, i ∉ Q → s c Q i = [] := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro Q hQ hPQ hQc i hi hiQ
        refine h1 Q hQc i hi hiQ (hPS i hi fun h => hiQ (hPQ h)) ?_
        refine peaceful_value hh hs hr _ _ (fun R hR hRc j hj hjR => ?_) (insert_subset hi hQc)
        refine ih _ ?_ R rfl (hPQ.trans ((subset_insert _ _).trans hR)) hRc j hj hjR
        rw [← hQ]
        apply card_lt_card
        rw [ssubset_iff_of_subset]
        · exact ⟨i, by simp [hi, hiQ], by simp [hR (mem_insert_self i Q)]⟩
        · exact sdiff_subset_sdiff (Subset.refl _) ((subset_insert _ _).trans hR)
    exact fun Q hPQ hQc i hi hiQ => this _ Q rfl hPQ hQc i hi hiQ
  constructor
  · intro hno P i hP hi hiP
    exact tail ∅ (empty_subset _) (fun i hi _ => hno i hi) P (empty_subset _) hP i hi hiP
  · rintro ⟨i₀, hi₀, hSi₀⟩ L hnd hL
    -- the last member of `S` in the order `L`
    have : ∀ L' : List V, (∃ i ∈ L', S i) →
        ∃ l₁ i l₂, L' = l₁ ++ i :: l₂ ∧ S i ∧ ∀ j ∈ l₂, ¬ S j := by
      intro L'
      induction L' with
      | nil => rintro ⟨i, hi, _⟩; simp at hi
      | cons x t ih =>
        rintro ⟨i, hi, hSi⟩
        by_cases ht : ∃ i ∈ t, S i
        · obtain ⟨l₁, k, l₂, rfl, hk, hl⟩ := ih ht
          exact ⟨x :: l₁, k, l₂, rfl, hk, hl⟩
        · push Not at ht
          rcases List.mem_cons.1 hi with rfl | hi
          · exact ⟨[], i, t, rfl, hSi, ht⟩
          · exact absurd hSi (ht i hi)
    obtain ⟨l₁, i, l₂, rfl, hSi, hl⟩ := this L ⟨i₀, by rw [← List.mem_toFinset, hL]; exact hi₀, hSi₀⟩
    refine ⟨l₁, i, l₂, rfl, ?_⟩
    have hmem : ∀ x, x ∈ c.active ↔ x ∈ l₁ ∨ x = i ∨ x ∈ l₂ := by
      intro x; rw [← hL]; simp only [List.mem_toFinset, List.mem_append, List.mem_cons]
    have hi : i ∈ c.active := (hmem i).2 (Or.inr (Or.inl rfl))
    have hil : i ∉ l₁ := by
      intro h
      exact (List.nodup_append.1 hnd).2.2 i h i (by simp) rfl
    have hsub : l₁.toFinset ⊆ c.active := fun x hx =>
      (hmem x).2 (Or.inl (List.mem_toFinset.1 hx))
    refine h2 _ hsub i hi (by simpa using hil) hSi ?_
    refine peaceful_value hh hs hr _ _ ?_ (insert_subset hi hsub)
    refine tail _ (insert_subset hi hsub) fun j hj hjn => ?_
    rw [mem_insert, not_or, List.mem_toFinset] at hjn
    rcases (hmem j).1 hj with h | h | h
    · exact absurd h hjn.2
    · exact absurd h hjn.1
    · exact hl j h

theorem pick_nil (s : Profile V) (φ : Config V → ℝ) (c : Config V) (P : Finset V) (i : V) :
    pick M s φ c P i [] = E M s φ c (insert i P) := by simp [pick]

theorem pick_attack (s : Profile V) (c : Config V) (P : Finset V) (i : V) {l : List (Attack V)}
    (hl : l ≠ []) : pick M s (fun c' => c'.res i) c P i l = attackValue M s c i l := by
  simp [pick, hl, attackValue, payoff]

/-- **The dichotomy away from ties.**  In every equilibrium of the simultaneous-attack game, for every map,
contest function, land rule and set of allowed divisions, a configuration at which nobody is
exactly indifferent is peaceful or conflictual. -/
theorem S1_dichotomy (hh : HeirOK M) {s : Profile V} (h : IsMPE M c₀ s) (hr : Reach M c₀ c)
    (hnt : NoTie M s c) : Peaceful s c ∨ Conflictual s c := by
  classical
  have hos := h.oneShot hh
  have core := dichotomy_core hh h.feasible hr
    (fun i => ∃ l, l ≠ [] ∧ ValidPlan M i c l ∧ c.res i < attackValue M s c i l) ?_ ?_
  · by_cases hex : ∃ i ∈ c.active,
        ∃ l, l ≠ [] ∧ ValidPlan M i c l ∧ c.res i < attackValue M s c i l
    · exact Or.inr (core.2 hex)
    · push Not at hex
      refine Or.inl (core.1 fun i hi => ?_)
      rintro ⟨l, h1, h2, h3⟩
      exact absurd h3 (not_lt.2 (hex i hi l h1 h2))
  · intro Q hQ i hi hiQ hS hval
    by_contra hne
    have hstrict := (hnt i hi).resolve_left hS _ hne (h.feasible c hr Q i hi hiQ)
    have := hos c hr Q hQ i hi hiQ [] trivial
    rw [pick_nil, pick_attack s c Q i hne] at this
    unfold payoff at hval
    linarith
  · rintro Q hQ i hi hiQ ⟨l, h1, h2, h3⟩ hval hnil
    have := hos c hr Q hQ i hi hiQ l h2
    rw [hnil, pick_nil, pick_attack s c Q i h1] at this
    unfold payoff at hval
    linarith

/-- A ruler with a strictly profitable attack rules out peace. -/
theorem not_peaceful_of_gain (hh : HeirOK M) {s : Profile V} (h : IsMPE M c₀ s)
    (hr : Reach M c₀ c) (hi : i ∈ c.active) {l : List (Attack V)} (hl : l ≠ [])
    (hv : ValidPlan M i c l) (hg : c.res i < attackValue M s c i l) : ¬ Peaceful s c := by
  intro hp
  have := h.oneShot hh c hr ∅ (empty_subset _) i hi (notMem_empty _) l hv
  rw [hp ∅ i (empty_subset _) hi (notMem_empty _), pick_nil, pick_attack s c ∅ i hl,
    peaceful_value hh h.feasible hr _ _ (fun Q _ hQ j hj hjQ => hp Q j hQ hj hjQ)
      (insert_subset hi (empty_subset _))] at this
  linarith

/-- Tie-breaking in favour of war: peace is chosen only when it is strictly better than
every attack. -/
def WarlikeTies (M : Model V) (c₀ : Config V) (s : Profile V) : Prop :=
  ∀ c, Reach M c₀ c → ∀ P, P ⊆ c.active → ∀ i ∈ c.active, i ∉ P → s c P i = [] →
    ∀ l, l ≠ [] → ValidPlan M i c l → attackValue M s c i l < payoff M s i c (insert i P)

/-- `exec` of a function that is constant on the later configurations. -/
theorem exec_const (hh : HeirOK M) {F : Config V → ℝ} {k : ℝ} {N : ℕ} {A : Finset V}
    (hF : ∀ c' : Config V, Reach M c₀ c' → c'.active ⊆ A → c'.active.card < N → F c' = k) :
    ∀ (l : List (Attack V)) (c : Config V), Reach M c₀ c → c.active ⊆ A → ValidPlan M i c l →
      c.active.card ≤ N → (l ≠ [] ∨ c.active.card < N) → exec M F i l c = k
  | [], c, hr, hA, _, _, h => by
      rcases h with h | h
      · exact absurd rfl h
      · exact hF c hr hA h
  | a :: l, c, hr, hA, hv, hN, _ => by
      simp only [exec]
      have : ∀ W ∈ a.targets.powerset, prob M c a W *
          (if W = a.targets then exec M F i l (after M c i a W)
            else F (after M c i a W)) = prob M c a W * k := by
        intro W hW
        have hW' := mem_powerset.1 hW
        have hlt := lt_of_lt_of_le (card_after_lt hh hv.1 hW') hN
        have hr' := Reach.step hr hv.1 hv.2.1 hW'
        have hA' := (active_after_subset hh hv.1 hW').trans hA
        congr 1
        split_ifs with h5
        · subst h5; exact exec_const hh hF l _ hr' hA' hv.2.2 hlt.le (Or.inr hlt)
        · exact hF _ hr' hA' hlt
      rw [sum_congr rfl this, ← sum_mul, prob_sum, one_mul]

/-- If a configuration is conflictual and every attack made there is worth `k`, so is the round. -/
theorem E_of_conflictual' (hh : HeirOK M) {s : Profile V}
    (hs : Feasible M c₀ s) (hr : Reach M c₀ c) (hc : Conflictual s c) (φ : Config V → ℝ) (k : ℝ)
    (hk : ∀ P, P ⊆ c.active → ∀ i ∈ c.active, i ∉ P → s c P i ≠ [] →
      pick M s φ c P i (s c P i) = k) :
    E M s φ c ∅ = k := by
  classical
  have key : ∀ m (l : List V), (c.active \ l.toFinset).card = m → l.Nodup →
      l.toFinset ⊆ c.active → (∀ u i v, l = u ++ i :: v → s c u.toFinset i = []) →
      E M s φ c l.toFinset = k := by
    intro m
    induction m with
    | zero =>
      intro l hl hnd hsub hpeace
      have : l.toFinset = c.active :=
        Subset.antisymm hsub (sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 hl))
      obtain ⟨u, i, v, e, hne⟩ := hc l hnd this
      exact absurd (hpeace u i v e) hne
    | succ m ih =>
      intro l hl hnd hsub hpeace
      have h' : c.active \ l.toFinset ≠ ∅ := by intro e; rw [e] at hl; simp at hl
      rw [E_avg hh (fun i hi hiP => hs c hr _ i hi hiP) h']
      have : ∀ i ∈ c.active \ l.toFinset, pick M s φ c l.toFinset i (s c l.toFinset i) = k := by
        intro i hi
        obtain ⟨hi1, hi2⟩ := mem_sdiff.1 hi
        by_cases h1 : s c l.toFinset i = []
        · rw [h1, pick_nil]
          have e : insert i l.toFinset = (l ++ [i]).toFinset := by
            ext x; simp
          rw [e]
          refine ih (l ++ [i]) ?_ ?_ ?_ ?_
          · rw [← e, sdiff_insert, card_erase_of_mem hi, hl]; rfl
          · rw [List.nodup_append]
            refine ⟨hnd, List.nodup_singleton i, ?_⟩
            intro x hx y hy hxy
            rw [List.mem_singleton] at hy
            subst hy; subst hxy
            exact hi2 (List.mem_toFinset.2 hx)
          · rw [← e]; exact insert_subset hi1 hsub
          · intro u j v huv
            rcases List.eq_nil_or_concat v with rfl | ⟨v', y, rfl⟩
            · have := List.append_inj' huv rfl
              obtain ⟨rfl, h3⟩ := this
              simp only [List.cons.injEq, and_true] at h3
              subst h3; exact h1
            · refine hpeace u j v' ?_
              have h4 : l ++ [i] = (u ++ j :: v') ++ [y] := by simpa using huv
              exact (List.append_inj' h4 rfl).1
        · exact hk _ hsub i hi1 hi2 h1
      rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
      have hc : ((c.active \ l.toFinset).card : ℝ) ≠ 0 := by rw [hl]; positivity
      field_simp
  simpa using key _ [] rfl List.nodup_nil (by simp) (by simp)

/-- If stopping and every attack made at `c` are worth `k`, so is every state at `c`. -/
theorem E_of_const (hh : HeirOK M) {s : Profile V}
    (hs : Feasible M c₀ s) (hr : Reach M c₀ c) (φ : Config V → ℝ) (k : ℝ) (h0 : φ c = k)
    (hk : ∀ P, P ⊆ c.active → ∀ i ∈ c.active, i ∉ P → s c P i ≠ [] →
      pick M s φ c P i (s c P i) = k) : ∀ P, P ⊆ c.active → E M s φ c P = k := by
  have key : ∀ m P, (c.active \ P).card = m → P ⊆ c.active → E M s φ c P = k := by
    intro m
    induction m with
    | zero => intro P hP _; rw [E_done (card_eq_zero.1 hP), h0]
    | succ m ih =>
      intro P hP hsub
      have h' : c.active \ P ≠ ∅ := by intro e; rw [e] at hP; simp at hP
      rw [E_avg hh (fun i hi hiP => hs c hr _ i hi hiP) h']
      have : ∀ i ∈ c.active \ P, pick M s φ c P i (s c P i) = k := by
        intro i hi
        obtain ⟨hi1, hi2⟩ := mem_sdiff.1 hi
        by_cases h1 : s c P i = []
        · rw [h1, pick_nil]
          refine ih _ ?_ (insert_subset hi1 hsub)
          rw [sdiff_insert, card_erase_of_mem hi, hP]; rfl
        · exact hk P hsub i hi1 hi2 h1
      rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
      have hc : ((c.active \ P).card : ℝ) ≠ 0 := by rw [hP]; positivity
      field_simp
  exact fun P hP => key _ P rfl hP

end SR01
