/- SR01Basic: transitions, probabilities, and the unfolding of expected values. -/
import SR01Defs

open Finset

namespace SR01

variable {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c : Config V} {i : V}
  {a : Attack V} {W : Finset V}

theorem mem_active {j : V} : j ∈ c.active ↔ ∃ v, c.owner v = j := by
  simp [Config.active]

theorem Attack.Valid.targets_active (h : a.Valid M.G c i) : a.targets ⊆ c.active := by
  intro j hj
  obtain ⟨_, _, v, _, hv, _⟩ := h.nbr j hj
  exact mem_active.2 ⟨v, hv⟩

theorem Attack.Valid.not_mem (h : a.Valid M.G c i) : i ∉ a.targets :=
  fun hi => (h.nbr i hi).1 rfl

theorem active_win (h : a.Valid M.G c i) (hW : W ⊆ a.targets) (hne : W.Nonempty) :
    (after M c i a W).active = c.active \ W := by
  have hiW : i ∉ W := fun hi => h.not_mem (hW hi)
  have hW0 : W ≠ ∅ := hne.ne_empty
  ext x
  rw [mem_active, mem_sdiff, mem_active]
  simp only [after, hW0, false_and, ite_false]
  constructor
  · rintro ⟨v, hv⟩
    split_ifs at hv with h1
    · subst hv; exact ⟨mem_active.1 h.active, hiW⟩
    · subst hv; exact ⟨⟨v, rfl⟩, h1⟩
  · rintro ⟨⟨v, hv⟩, hx⟩
    refine ⟨v, ?_⟩
    rw [ite_eq_right (by rw [hv]; exact hx)]; exact hv

theorem active_lose (hh : HeirOK M) (h : a.Valid M.G c i) :
    (after M c i a ∅).active = c.active.erase i := by
  have hj := hh c i a h.nonempty
  have hja := h.targets_active hj
  have hji : M.heir c i a ≠ i := fun e => h.not_mem (e ▸ hj)
  ext x
  rw [mem_active, mem_erase, mem_active]
  simp only [after, notMem_empty, ite_false, true_and]
  constructor
  · rintro ⟨v, hv⟩
    split_ifs at hv with h1
    · subst hv; exact ⟨hji, mem_active.1 hja⟩
    · subst hv; exact ⟨h1, v, rfl⟩
  · rintro ⟨hx, v, hv⟩
    refine ⟨v, ?_⟩
    rw [ite_eq_right (by rw [hv]; exact hx)]; exact hv

theorem active_after_subset (hh : HeirOK M) (h : a.Valid M.G c i) (hW : W ⊆ a.targets) :
    (after M c i a W).active ⊆ c.active := by
  rcases W.eq_empty_or_nonempty with rfl | hne
  · rw [active_lose hh h]; exact erase_subset _ _
  · rw [active_win h hW hne]; exact sdiff_subset

theorem card_after_lt (hh : HeirOK M) (h : a.Valid M.G c i) (hW : W ⊆ a.targets) :
    (after M c i a W).active.card < c.active.card := by
  rcases W.eq_empty_or_nonempty with rfl | hne
  · rw [active_lose hh h]; exact card_erase_lt_of_mem h.active
  · rw [active_win h hW hne]
    apply card_lt_card
    rw [ssubset_iff_of_subset sdiff_subset]
    obtain ⟨j, hj⟩ := hne
    exact ⟨j, h.targets_active (hW hj), by simp [hj]⟩

theorem Good.after (hh : HeirOK M) (hc : Good c) (h : a.Valid M.G c i) (hW : W ⊆ a.targets) :
    Good (after M c i a W) := by
  have hpos : ∀ k ∈ W, 0 < a.stake k + c.res k := fun k hk =>
    add_pos (h.pos k (hW hk)) (hc.pos k (h.targets_active (hW hk)))
  rcases W.eq_empty_or_nonempty with rfl | hne
  · constructor
    · intro j hj
      rw [active_lose hh h, mem_erase] at hj
      simp only [SR01.after, ite_eq_right hj.1, notMem_empty, ite_false]
      split_ifs with h1
      · exact add_pos (hc.pos j hj.2) (h.pos j h1)
      · exact hc.pos j hj.2
    · intro j hj
      rw [active_lose hh h, mem_erase, not_and_or, not_not] at hj
      rcases hj with rfl | hj
      · simp [SR01.after]
      · have h1 : j ≠ i := fun e => hj (e ▸ h.active)
        have h2 : j ∉ a.targets := fun e => hj (h.targets_active e)
        simp [SR01.after, h1, h2, hc.zero j hj]
  · constructor
    · intro j hj
      rw [active_win h hW hne, mem_sdiff] at hj
      simp only [SR01.after, ite_eq_right hj.2]
      split_ifs with h1 h2
      · exact sum_pos hpos hne
      · exact add_pos (hc.pos j hj.1) (h.pos j h2)
      · exact hc.pos j hj.1
    · intro j hj
      rw [active_win h hW hne, mem_sdiff, not_and_or, not_not] at hj
      have h1 : j ≠ i := by
        rintro rfl
        rcases hj with hj | hj
        · exact hj h.active
        · exact h.not_mem (hW hj)
      rcases hj with hj | hj
      · have h2 : j ∉ a.targets := fun e => hj (h.targets_active e)
        have h3 : j ∉ W := fun e => h2 (hW e)
        simp [SR01.after, h1, h2, h3, hc.zero j hj]
      · simp [SR01.after, h1, hj]

theorem start_active (r : V → ℝ) : (start r).active = univ := by
  ext x; simp [mem_active, start]

theorem Good.start {r : V → ℝ} (hr : ∀ v, 0 < r v) : Good (start r) :=
  ⟨fun j _ => hr j, fun j hj => absurd (by rw [start_active]; exact mem_univ j) hj⟩

theorem Reach.good (hh : HeirOK M) {c₀ : Config V} (h0 : Good c₀) (h : Reach M c₀ c) : Good c := by
  induction h with
  | refl => exact h0
  | step _ ha _ hW ih => exact ih.after hh ha hW

/-! ### Probabilities -/

theorem win_nonneg {f : ℝ → ℝ} (hf : ∀ x, 0 < x → 0 < f x) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < win f x y := div_pos (hf x hx) (add_pos (hf x hx) (hf y hy))

theorem win_add {f : ℝ → ℝ} (hf : ∀ x, 0 < x → 0 < f x) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    win f x y + win f y x = 1 := by
  have h1 := hf x hx; have h2 := hf y hy
  unfold win; rw [add_comm (f y) (f x), ← add_div, div_self (by positivity)]

theorem one_sub_win {f : ℝ → ℝ} (hf : ∀ x, 0 < x → 0 < f x) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    1 - win f x y = win f y x := by linarith [win_add hf hx hy]

theorem prob_pos (hf : ∀ x, 0 < x → 0 < M.f x) (hc : Good c) (h : a.Valid M.G c i)
    (hW : W ⊆ a.targets) : 0 < prob M c a W := by
  unfold prob
  apply mul_pos
  · exact prod_pos fun j hj => win_nonneg hf (h.pos j (hW hj)) (hc.pos j (h.targets_active (hW hj)))
  · refine prod_pos fun j hj => ?_
    have hj' := (mem_sdiff.1 hj).1
    rw [one_sub_win hf (h.pos j hj') (hc.pos j (h.targets_active hj'))]
    exact win_nonneg hf (hc.pos j (h.targets_active hj')) (h.pos j hj')

theorem prob_sum (c : Config V) (a : Attack V) : ∑ W ∈ a.targets.powerset, prob M c a W = 1 := by
  unfold prob
  rw [← prod_add]
  simp

/-! ### Plans -/

/-- `exec` only looks at configurations with fewer active rulers. -/
theorem exec_congr (hh : HeirOK M) {F F' : Config V → ℝ} {N : ℕ}
    (hF : ∀ c' : Config V, c'.active.card < N → F c' = F' c') :
    ∀ (l : List (Attack V)) (c : Config V), ValidPlan M i c l → c.active.card ≤ N →
      (l ≠ [] ∨ c.active.card < N) → exec M F i l c = exec M F' i l c
  | [], c, _, _, h => by
      rcases h with h | h
      · exact absurd rfl h
      · exact hF c h
  | a :: l, c, hv, hN, _ => by
      simp only [exec]
      refine sum_congr rfl fun W hW => ?_
      have hW' := mem_powerset.1 hW
      have hlt := lt_of_lt_of_le (card_after_lt hh hv.1 hW') hN
      congr 1
      split_ifs with h1
      · subst h1
        exact exec_congr hh hF l _ hv.2.2 hlt.le (Or.inr hlt)
      · exact hF _ hlt

/-- The same, for configurations reachable in the game. -/
theorem exec_congr_reach (hh : HeirOK M) {c₀ : Config V} {F F' : Config V → ℝ} {N : ℕ}
    (hF : ∀ c' : Config V, Reach M c₀ c' → c'.active.card < N → F c' = F' c') :
    ∀ (l : List (Attack V)) (c : Config V), Reach M c₀ c → ValidPlan M i c l → c.active.card ≤ N →
      (l ≠ [] ∨ c.active.card < N) → exec M F i l c = exec M F' i l c
  | [], c, hr, _, _, h => by
      rcases h with h | h
      · exact absurd rfl h
      · exact hF c hr h
  | a :: l, c, hr, hv, hN, _ => by
      simp only [exec]
      refine sum_congr rfl fun W hW => ?_
      have hW' := mem_powerset.1 hW
      have hlt := lt_of_lt_of_le (card_after_lt hh hv.1 hW') hN
      have hr' := Reach.step hr hv.1 hv.2.1 hW'
      congr 1
      split_ifs with h1
      · subst h1
        exact exec_congr_reach hh hF l _ hr' hv.2.2 hlt.le (Or.inr hlt)
      · exact hF _ hr' hlt

theorem exec_mono (hh : HeirOK M) (hf : ∀ x, 0 < x → 0 < M.f x) {c₀ : Config V} (h0 : Good c₀)
    {F F' : Config V → ℝ} {N : ℕ}
    (hF : ∀ c' : Config V, Reach M c₀ c' → c'.active.card < N → F c' ≤ F' c') :
    ∀ (l : List (Attack V)) (c : Config V), Reach M c₀ c → ValidPlan M i c l → c.active.card ≤ N →
      (l ≠ [] ∨ c.active.card < N) → exec M F i l c ≤ exec M F' i l c
  | [], c, hr, _, _, h => by
      rcases h with h | h
      · exact absurd rfl h
      · exact hF c hr h
  | a :: l, c, hr, hv, hN, _ => by
      simp only [exec]
      refine sum_le_sum fun W hW => ?_
      have hW' := mem_powerset.1 hW
      have hlt := lt_of_lt_of_le (card_after_lt hh hv.1 hW') hN
      have hr' := Reach.step hr hv.1 hv.2.1 hW'
      refine mul_le_mul_of_nonneg_left ?_ (prob_pos hf (hr.good hh h0) hv.1 hW').le
      split_ifs with h1
      · subst h1
        exact exec_mono hh hf h0 hF l _ hr' hv.2.2 hlt.le (Or.inr hlt)
      · exact hF _ hr' hlt

/-! ### Unfolding `E` -/

theorem E_done {s : Profile V} {φ : Config V → ℝ} {P : Finset V} (h : c.active \ P = ∅) :
    E M s φ c P = φ c := by
  rw [E, ite_eq_left h]

/-- Value when ruler `i` is picked at `(c, P)` and answers with plan `l`. -/
noncomputable def pick (M : Model V) (s : Profile V) (φ : Config V → ℝ) (c : Config V)
    (P : Finset V) (i : V) (l : List (Attack V)) : ℝ :=
  if l = [] then E M s φ c (insert i P) else exec M (fun c' => E M s φ c' ∅) i l c

theorem E_avg (hh : HeirOK M) {s : Profile V} {φ : Config V → ℝ} {P : Finset V}
    (hv : ∀ i ∈ c.active, i ∉ P → ValidPlan M i c (s c P i)) (h : c.active \ P ≠ ∅) :
    E M s φ c P = (∑ i ∈ c.active \ P, pick M s φ c P i (s c P i)) / ((c.active \ P).card : ℝ) := by
  rw [E, ite_eq_right h, ← sum_attach (c.active \ P)]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have hi := mem_sdiff.1 i.2
  unfold pick
  by_cases hs : s c P i.1 = []
  · simp [hs]
  · rw [ite_eq_right hs, ite_eq_right hs]
    refine exec_congr hh (N := c.active.card) (fun c' hc' => ?_) _ c (hv i.1 hi.1 hi.2) le_rfl
      (Or.inl hs)
    simp [hc']

end SR01
