/- SR03W: a Markov perfect equilibrium is subgame perfect among profiles with memory; attacks as a type. -/
import SR03V

open Finset

namespace SR03

open SR01

variable {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c c₀ : Config V} {i j : V} {P : Finset V}

/-! ### Markov profiles -/

theorem run_reach : ∀ (l : List (Attack V)) (ω : List (Finset V)) (c : Config V), ValidPlan M i c l →
    Outc l ω → Reach M c (run M i l ω c)
  | [], _, c, _, _ => Reach.refl
  | _ :: _, [], _, _, h => h.elim
  | a :: l, W :: ω, c, hv, ho => by
      have ho2 := ho.2
      have h1 : Reach M c (after M c i a W) := Reach.step Reach.refl hv.1 hv.2.1 ho.1
      simp only [run]
      split_ifs with e
      · rw [ite_eq_left e] at ho2
        subst e
        exact h1.trans (run_reach l ω _ hv.2.2 ho2)
      · exact h1

theorem nxt_reach {z : Config V × Finset V} {e : Event V} (he : OkE M z e) : Reach M z.1 (nxt M z e).1 := by
  obtain ⟨-, -, h3, h4⟩ := he
  unfold nxt
  split_ifs with h
  · exact Reach.refl
  · exact run_reach _ _ _ h3 h4

theorem cur_reach : ∀ (h : List (Event V)) (z : Config V × Finset V), Legal M z h → Reach M z.1 (cur M z h).1
  | [], _, _ => Reach.refl
  | _ :: h, _, hL => (nxt_reach hL.1).trans (cur_reach h _ hL.2)

theorem cur_append (h g : List (Event V)) (z : Config V × Finset V) : cur M z (h ++ g) = cur M (cur M z h) g := by
  induction h generalizing z with
  | nil => rfl
  | cons e h ih => exact ih _

theorem legal_append (h g : List (Event V)) (z : Config V × Finset V) :
    Legal M z (h ++ g) ↔ Legal M z h ∧ Legal M (cur M z h) g := by
  induction h generalizing z with
  | nil => simp [Legal, cur]
  | cons e h ih => simp only [List.cons_append, Legal, cur, ih, and_assoc]

/-- A Markov profile has the same value in both models. -/
theorem EH_lift (hh : HeirOK M) {s : Profile V} (hs : Feasible M c₀ s) (φ : Config V → ℝ) :
    ∀ c P, Reach M c₀ c → EH M φ c P (lift M (c, P) s) = E M s φ c P := by
  refine state_ind fun c P ih1 ih2 hr => ?_
  by_cases hd : c.active \ P = ∅
  · rw [EH_done hd, E_done hd]
  · have v1 : ∀ i ∈ c.active, i ∉ P → ValidPlan M i c (s c P i) := fun i hi hiP => hs c hr P i hi hiP
    rw [EH_avg hh v1 hd, E_avg hh v1 hd]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨hi, hiP⟩ := mem_sdiff.1 hi
    show pickH M φ c P i (s c P i) (fun ω => lift M (nxt M (c, P) ⟨i, s c P i, ω⟩) s) = pick M s φ c P i (s c P i)
    unfold pickH pick
    by_cases e : s c P i = []
    · rw [ite_eq_left e, ite_eq_left e, e]
      show EH M φ c (insert i P) (lift M (nxt M (c, P) ⟨i, [], []⟩) s) = _
      rw [nxt_peace]
      exact ih2 i hi hiP hr
    · rw [ite_eq_right e, ite_eq_right e, exec_eq]
      refine execH_congr _ _ fun ω ho => ?_
      show EH M φ _ ∅ (lift M (nxt M (c, P) ⟨i, s c P i, ω⟩) s) = _
      rw [nxt_war _ _ e]
      exact ih1 _ ((run_card hh _ ω c (v1 i hi hiP) ho).2 e) ∅ (hr.trans (run_reach _ _ _ (v1 i hi hiP) ho))

theorem mpe_spe (hh : HeirOK M) (hf : ∀ x, 0 < x → 0 < M.f x) (h0 : Good c₀) {s : Profile V} (hs : IsMPE M c₀ s) :
    ∀ c P, Reach M c₀ c → P ⊆ c.active → IsSPE M (c, P) (lift M (c, P) s) := by
  refine state_ind fun c P ih1 ih2 hr hP => ?_
  have v1 : ∀ i ∈ c.active, i ∉ P → ValidPlan M i c (s c P i) := fun i hi hiP => hs.feasible c hr P i hi hiP
  refine IsSPE.glue hh hf (hr.good hh h0) v1 (fun e he => ?_) fun i hi hiP l hl => ?_
  · show IsSPE M (nxt M (c, P) e) (lift M (nxt M (c, P) e) s)
    obtain ⟨i, l, ω⟩ := e
    obtain ⟨h1, h2, h3, h4⟩ := he
    by_cases e : l = []
    · subst e
      rw [nxt_peace]
      exact ih2 i h1 h2 hr (insert_subset h1 hP)
    · rw [nxt_war _ _ e]
      exact ih1 _ ((run_card hh _ ω c h3 h4).2 e) ∅ (hr.trans (run_reach _ _ _ h3 h4)) (empty_subset _)
  · have key : ∀ l, ValidPlan M i c l → pickH M (fun c => c.res i) c P i l (fun ω => shift ⟨i, l, ω⟩ (lift M (c, P) s)) =
        pick M s (fun c => c.res i) c P i l := by
      intro l hl
      show pickH M _ c P i l (fun ω => lift M (nxt M (c, P) ⟨i, l, ω⟩) s) = _
      unfold pickH pick
      by_cases e : l = []
      · subst e
        rw [ite_eq_left rfl, ite_eq_left rfl]
        show EH M _ c (insert i P) (lift M (nxt M (c, P) ⟨i, [], []⟩) s) = _
        rw [nxt_peace]
        exact EH_lift hh hs.feasible _ _ _ hr
      · rw [ite_eq_right e, ite_eq_right e, exec_eq]
        refine execH_congr _ _ fun ω ho => ?_
        show EH M _ _ ∅ (lift M (nxt M (c, P) ⟨i, l, ω⟩) s) = _
        rw [nxt_war _ _ e]
        exact EH_lift hh hs.feasible _ _ _ (hr.trans (run_reach _ _ _ hl ho))
    rw [key l hl]
    have := key _ (v1 i hi hiP)
    change _ ≤ pickH M (fun c => c.res i) c P i (s c P i) (fun ω => shift ⟨i, s c P i, ω⟩ (lift M (c, P) s))
    rw [this]
    exact IsMPE.oneShot hh hs c hr P hP i hi hiP l hl

theorem reach_legal (h : Reach M c₀ c) : ∃ h, Legal M (c₀, ∅) h ∧ cur M (c₀, ∅) h = (c, ∅) := by
  induction h with
  | refl => exact ⟨[], trivial, rfl⟩
  | @step c i a W _ ha hal hW ih =>
    obtain ⟨h, hL, hc⟩ := ih
    refine ⟨h ++ [⟨i, [a], [W]⟩], (legal_append _ _ _).2 ⟨hL, ?_⟩, ?_⟩
    · rw [hc]
      refine ⟨⟨ha.active, by simp, ⟨ha, hal, trivial⟩, hW, ?_⟩, trivial⟩
      split_ifs <;> rfl
    · rw [cur_append, hc]
      show nxt M (c, ∅) ⟨i, [a], [W]⟩ = _
      rw [nxt_war _ _ (by simp)]
      by_cases e : W = a.targets <;> simp [run, e]

theorem peace_legal (c : Config V) (P : Finset V) (hP : P ⊆ c.active) :
    ∃ h, Legal M (c, ∅) h ∧ cur M (c, ∅) h = (c, P) := by
  induction P using Finset.induction_on with
  | empty => exact ⟨[], trivial, rfl⟩
  | @insert i P hi ih =>
    obtain ⟨h, hL, hc⟩ := ih ((subset_insert _ _).trans hP)
    refine ⟨h ++ [⟨i, [], []⟩], (legal_append _ _ _).2 ⟨hL, ?_⟩, ?_⟩
    · rw [hc]; exact ⟨⟨hP (mem_insert_self _ _), hi, trivial, rfl⟩, trivial⟩
    · rw [cur_append, hc]; exact nxt_peace (M := M) (c, P) i []

/-! ### Payoff vectors of equilibria with memory -/

/-- The payoff vectors that the plan `l` of ruler `i` can give when the vectors after a war are taken from `K` and those
after peace from `C`. -/
def Att (M : Model V) (K : Config V → Set (V → ℝ)) (C : Set (V → ℝ)) (i : V) (l : List (Attack V)) (c : Config V) :
    Set (V → ℝ) :=
  {w | (l = [] → w ∈ C) ∧ (l ≠ [] → ∃ g : List (Finset V) → V → ℝ, (∀ ω, Outc l ω → g ω ∈ K (run M i l ω c)) ∧
    ∀ j, w j = execH M i l c (fun ω => g ω j))}

end SR03
