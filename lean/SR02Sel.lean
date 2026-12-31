/- SR02Sel: existence of equilibria when best replies are known to exist only against later play
that follows a given selection rule. -/
import SR01Exist

open Finset

namespace SR01

variable {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c c₀ : Config V} {i : V}
  {a : Attack V} {W : Finset V}

/-- Optimal plans exist at a state as soon as later play is optimal and follows the rule `sel`. -/
def BestFollow (M : Model V) (c₀ : Config V)
    (sel : Config V → Finset V → V → Set (List (Attack V)) → List (Attack V)) : Prop :=
  ∀ (s : Profile V) (c : Config V) (P : Finset V), Reach M c₀ c → Feasible M c₀ s →
    (∀ c', Reach M c₀ c' → c'.active.card < c.active.card → IsMPE M c' s) →
    (∀ c', Reach M c₀ c' → c'.active.card < c.active.card → ∀ Q, ∀ j, j ∈ c'.active → j ∉ Q →
      s c' Q j = sel c' Q j (Best M s c' Q j)) →
    (∀ Q, rank c Q < rank c P → ∀ j ∈ c.active, j ∉ Q → s c Q j ∈ Best M s c Q j) →
    ∀ i ∈ c.active, i ∉ P → (Best M s c P i).Nonempty

/-- **Existence with selection, weaker hypothesis.**  It is enough that optimal plans exist against
later play that follows the rule `sel`. -/
theorem exists_mpe_follow (hh : HeirOK M) (hf : ∀ x, 0 < x → 0 < M.f x) (h0 : Good c₀)
    (sel : Config V → Finset V → V → Set (List (Attack V)) → List (Attack V))
    (hatt : BestFollow M c₀ sel)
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
          (fun c' hr' hlt Q j hj hjQ => (hopt c' hr' Q ((rank_le_empty c' Q).trans_lt
            (hn ▸ rank_lower P hlt)) j hj hjQ).2)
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

end SR01
