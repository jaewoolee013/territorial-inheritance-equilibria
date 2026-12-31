/- SR01Exist: existence of Markov perfect equilibria with a prescribed selection of best replies. -/
import SR01Three

open Finset

namespace SR01

variable {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c c₀ : Config V} {i : V}
  {a : Attack V} {W : Finset V}

/-- Optimal plans of `i` at `(c, P)` when everybody follows `s` afterwards. -/
def Best (M : Model V) (s : Profile V) (c : Config V) (P : Finset V) (i : V) :
    Set (List (Attack V)) :=
  {l | ValidPlan M i c l ∧ ∀ l', ValidPlan M i c l' →
    pick M s (fun c' => c'.res i) c P i l' ≤ pick M s (fun c' => c'.res i) c P i l}

/-- Rank of a state; later states have smaller rank. -/
def rank (c : Config V) (P : Finset V) : ℕ :=
  c.active.card * (Fintype.card V + 1) + (c.active \ P).card

theorem rank_insert_le (c : Config V) (P : Finset V) (i : V) : rank c (insert i P) ≤ rank c P := by
  unfold rank
  exact Nat.add_le_add_left (card_le_card (sdiff_subset_sdiff (Subset.refl _) (subset_insert _ _))) _

theorem rank_insert_lt {P : Finset V} (hi : i ∈ c.active) (hiP : i ∉ P) :
    rank c (insert i P) < rank c P := by
  unfold rank
  refine Nat.add_lt_add_left (card_lt_card ?_) _
  rw [ssubset_iff_of_subset (sdiff_subset_sdiff (Subset.refl _) (subset_insert _ _))]
  exact ⟨i, by simp [hi, hiP], by simp⟩

theorem rank_le_empty (c : Config V) (P : Finset V) : rank c P ≤ rank c ∅ := by
  unfold rank
  exact Nat.add_le_add_left (card_le_card (sdiff_subset_sdiff (Subset.refl _) (empty_subset _))) _

theorem rank_lower {c' : Config V} (P : Finset V) (h : c'.active.card < c.active.card) :
    rank c' ∅ < rank c P := by
  unfold rank
  have h1 : (c'.active \ ∅).card ≤ Fintype.card V := card_le_univ _
  have h2 : (c'.active.card + 1) * (Fintype.card V + 1) ≤ c.active.card * (Fintype.card V + 1) :=
    Nat.mul_le_mul_right _ h
  nlinarith

theorem Reach.eq_or_lt (hh : HeirOK M) (hr : Reach M c₀ c) :
    c = c₀ ∨ c.active.card < c₀.active.card := by
  induction hr with
  | refl => exact Or.inl rfl
  | step _ hv _ hW ih =>
    right
    have := card_after_lt hh hv hW
    rcases ih with rfl | h
    · exact this
    · exact this.trans h

/-- The best attack exists whenever play is already an equilibrium with fewer rulers. -/
def Attained (M : Model V) (c₀ : Config V) : Prop :=
  ∀ (s : Profile V) (c : Config V), Reach M c₀ c → Feasible M c₀ s →
    (∀ c', Reach M c₀ c' → c'.active.card < c.active.card → IsMPE M c' s) →
    ∀ i ∈ c.active, (∃ l, l ≠ [] ∧ ValidPlan M i c l) →
      ∃ l, l ≠ [] ∧ ValidPlan M i c l ∧ ∀ l', l' ≠ [] → ValidPlan M i c l' →
        attackValue M s c i l' ≤ attackValue M s c i l

/-- Optimal plans exist at a state as soon as play is optimal at all states of lower rank. -/
def BestExists (M : Model V) (c₀ : Config V) : Prop :=
  ∀ (s : Profile V) (c : Config V) (P : Finset V), Reach M c₀ c → Feasible M c₀ s →
    (∀ c', Reach M c₀ c' → c'.active.card < c.active.card → IsMPE M c' s) →
    (∀ Q, rank c Q < rank c P → ∀ j ∈ c.active, j ∉ Q → s c Q j ∈ Best M s c Q j) →
    ∀ i ∈ c.active, i ∉ P → (Best M s c P i).Nonempty

theorem Attained.bestExists (hatt : Attained M c₀) : BestExists M c₀ := by
  intro s c P hr hs hlow _ i hi _
  by_cases hex : ∃ l, l ≠ [] ∧ ValidPlan M i c l
  · obtain ⟨l, h1, h2, h3⟩ := hatt s c hr hs hlow i hi hex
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

/-- **Existence with selection.**  If optimal plans exist, then for every rule `sel` that selects
one of them there is an equilibrium that follows the rule at every reachable state. -/
theorem exists_mpe_best (hh : HeirOK M) (hf : ∀ x, 0 < x → 0 < M.f x) (h0 : Good c₀)
    (hatt : BestExists M c₀)
    (sel : Config V → Finset V → V → Set (List (Attack V)) → List (Attack V))
    (hsel : ∀ c P i A, A.Nonempty → sel c P i A ∈ A) :
    ∃ s, IsMPE M c₀ s ∧ ∀ c, Reach M c₀ c → ∀ P i, i ∈ c.active → i ∉ P →
      s c P i = sel c P i (Best M s c P i) := by
  classical
  have key : ∀ n, ∃ s : Profile V, Feasible M c₀ s ∧
      ∀ c, Reach M c₀ c → ∀ P, rank c P < n → ∀ i ∈ c.active, i ∉ P →
        (Best M s c P i).Nonempty ∧ s c P i = sel c P i (Best M s c P i) := by
    intro n
    induction n with
    | zero => exact ⟨fun _ _ _ => [], fun _ _ _ _ _ _ => trivial,
        fun c _ P h => absurd h (Nat.not_lt_zero _)⟩
    | succ n ih =>
      obtain ⟨s, hs, hopt⟩ := ih
      -- lower continuation games are in equilibrium
      have hlow : ∀ c, Reach M c₀ c → rank c ∅ < n → IsMPE M c s := by
        intro c hr hc
        refine OneShot.isMPE hh hf (hr.good hh h0) (fun c' hr' P i hi hiP =>
          hs c' (hr.trans hr') P i hi hiP) ?_
        intro c' hr' P _ i hi hiP l hl
        have hc' : rank c' P < n := by
          refine (rank_le_empty c' P).trans_lt (lt_of_le_of_lt ?_ hc)
          rcases hr'.eq_or_lt hh with rfl | h
          · exact le_rfl
          · exact (rank_lower ∅ h).le
        obtain ⟨h1, h2⟩ := hopt c' (hr.trans hr') P hc' i hi hiP
        rw [h2]
        exact (hsel c' P i _ h1).2 l hl
      have hbest : ∀ c, Reach M c₀ c → ∀ P, rank c P = n → ∀ i ∈ c.active, i ∉ P →
          (Best M s c P i).Nonempty := by
        intro c hr P hn i hi hiP
        refine hatt s c P hr hs (fun c' hr' hlt => hlow c' hr' (hn ▸ rank_lower P hlt))
          (fun Q hQ j hj hjQ => ?_) i hi hiP
        obtain ⟨q1, q2⟩ := hopt c hr Q (hn ▸ hQ) j hj hjQ
        have := hsel c Q j _ q1
        rwa [← q2] at this
      set s' : Profile V := fun c P i => if Reach M c₀ c ∧ rank c P = n ∧ i ∈ c.active ∧ i ∉ P
        then sel c P i (Best M s c P i) else s c P i with hs'
      have hv' : Feasible M c₀ s' := by
        intro c hr P i hi hiP
        simp only [hs']
        split_ifs with h
        · exact (hsel c P i _ (hbest c hr P h.2.1 i hi hiP)).1
        · exact hs c hr P i hi hiP
      -- values of states of rank `< n` are unchanged
      have low : ∀ (φ : Config V → ℝ) c P, Reach M c₀ c → rank c P < n →
          E M s' φ c P = E M s φ c P := by
        intro φ c P hr hc
        refine E_congr hh hv' hs φ
          (fun c P => rank c P < n) (fun c P h i => (rank_insert_le c P i).trans_lt h)
          (fun c P h c' hc' => (rank_lower P hc').trans h) ?_ c P hr hc
        intro c P h i _ _
        simp [hs', h.ne]
      have hpick : ∀ (φ : Config V → ℝ) c P, Reach M c₀ c → rank c P ≤ n → ∀ i ∈ c.active, i ∉ P →
          ∀ l, ValidPlan M i c l → pick M s' φ c P i l = pick M s φ c P i l := by
        intro φ c P hr hc i hi hiP l hl
        unfold pick
        split_ifs with h1
        · exact low φ c _ hr ((rank_insert_lt hi hiP).trans_le hc)
        · exact exec_congr_reach hh (N := c.active.card)
            (fun c' hr' hc' => low φ c' ∅ hr' ((rank_lower P hc').trans_le hc)) l c hr hl le_rfl
              (Or.inl h1)
      have hB : ∀ c P, Reach M c₀ c → rank c P ≤ n → ∀ i ∈ c.active, i ∉ P →
          Best M s' c P i = Best M s c P i := by
        intro c P hr hc i hi hiP
        have p := hpick (fun c' => c'.res i) c P hr hc i hi hiP
        ext l
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨h1, fun l' hl' => by rw [← p l' hl', ← p l h1]; exact h2 l' hl'⟩
        · rintro ⟨h1, h2⟩
          exact ⟨h1, fun l' hl' => by rw [p l' hl', p l h1]; exact h2 l' hl'⟩
      refine ⟨s', hv', fun c hr P hc i hi hiP => ?_⟩
      have hle : rank c P ≤ n := Nat.lt_succ_iff.1 hc
      rw [hB c P hr hle i hi hiP]
      rcases hle.lt_or_eq with h1 | h1
      · obtain ⟨q1, q2⟩ := hopt c hr P h1 i hi hiP
        refine ⟨q1, ?_⟩
        rw [← q2]; simp [hs', h1.ne]
      · exact ⟨hbest c hr P h1 i hi hiP, by simp [hs', h1, hr, hi, hiP]⟩
  obtain ⟨s, hs, hopt⟩ := key (Fintype.card V * (Fintype.card V + 1) + Fintype.card V + 1)
  have hrank : ∀ (c : Config V) P,
      rank c P < Fintype.card V * (Fintype.card V + 1) + Fintype.card V + 1 := by
    intro c P
    unfold rank
    have h1 : (c.active \ P).card ≤ Fintype.card V := card_le_univ _
    have h2 : c.active.card * (Fintype.card V + 1) ≤ Fintype.card V * (Fintype.card V + 1) :=
      Nat.mul_le_mul_right _ (card_le_univ _)
    omega
  refine ⟨s, OneShot.isMPE hh hf h0 hs ?_, fun c hr P i hi hiP => (hopt c hr P (hrank c P) i hi hiP).2⟩
  intro c hr P _ i hi hiP l hl
  obtain ⟨h1, h2⟩ := hopt c hr P (hrank c P) i hi hiP
  rw [h2]
  exact (hsel c P i _ h1).2 l hl

/-- The same with the simpler hypothesis that best attacks exist. -/
theorem exists_mpe_sel (hh : HeirOK M) (hf : ∀ x, 0 < x → 0 < M.f x) (h0 : Good c₀)
    (hatt : Attained M c₀)
    (sel : Config V → Finset V → V → Set (List (Attack V)) → List (Attack V))
    (hsel : ∀ c P i A, A.Nonempty → sel c P i A ∈ A) :
    ∃ s, IsMPE M c₀ s ∧ ∀ c, Reach M c₀ c → ∀ P i, i ∈ c.active → i ∉ P →
      s c P i = sel c P i (Best M s c P i) :=
  exists_mpe_best hh hf h0 hatt.bestExists sel hsel

/-- A best-reply rule that fights when indifferent. -/
theorem exists_mpe_warlike (hh : HeirOK M) (hf : ∀ x, 0 < x → 0 < M.f x) (h0 : Good c₀)
    (hatt : Attained M c₀) : ∃ s, IsMPE M c₀ s ∧ WarlikeTies M c₀ s := by
  classical
  have hex : ∀ A : Set (List (Attack V)), A.Nonempty → ∃ l ∈ A, (l = [] → A ⊆ {[]}) := by
    intro A hA
    by_cases h : ∃ l ∈ A, l ≠ []
    · obtain ⟨l, h1, h2⟩ := h
      exact ⟨l, h1, fun e => absurd e h2⟩
    · push Not at h
      obtain ⟨l, hl⟩ := hA
      exact ⟨l, hl, fun _ x hx => h x hx⟩
  let sel : Set (List (Attack V)) → List (Attack V) := fun A =>
    if h : A.Nonempty then (hex A h).choose else []
  have hsel : ∀ A : Set (List (Attack V)), A.Nonempty → sel A ∈ A ∧ (sel A = [] → A ⊆ {[]}) := by
    intro A hA
    simp only [sel, dite_eq_left hA]
    exact (hex A hA).choose_spec
  obtain ⟨s, hs, hs2⟩ := exists_mpe_sel hh hf h0 hatt (fun _ _ _ A => sel A)
    (fun _ _ _ A hA => (hsel A hA).1)
  refine ⟨s, hs, fun c hr P hP i hi hiP hnil l hne hl => ?_⟩
  have e := hs2 c hr P i hi hiP
  have hos := hs.oneShot hh c hr P hP i hi hiP
  have hmem : ([] : List (Attack V)) ∈ Best M s c P i := by
    refine ⟨trivial, fun l' hl' => ?_⟩
    have := hos l' hl'
    rwa [hnil] at this
  have hsub := (hsel _ ⟨_, hmem⟩).2 (e.symm.trans hnil)
  have hle := hmem.2 l hl
  rw [pick_attack s c P i hne, pick_nil] at hle
  refine lt_of_le_of_ne hle fun he => hne (hsub ⟨hl, fun l' hl' => ?_⟩)
  have := hmem.2 l' hl'
  rw [pick_nil] at this
  rw [pick_attack s c P i hne, he]
  exact this

end SR01
