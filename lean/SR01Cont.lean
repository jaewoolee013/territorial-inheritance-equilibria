/- SR01Cont: three rulers with a completely divisible army.
Values of all attacks and existence of best attacks. -/
import SR01Exist
import SR01Three
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas

open Finset

namespace SR01

variable {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c c₀ : Config V} {i j k : V}
  {a : Attack V} {W : Finset V}

/-- Value, as a share of all resources, of dividing `x` into `u` against `y` and `x - u`
against `z`. -/
noncomputable def splitShare (f : ℝ → ℝ) (x y z u : ℝ) : ℝ :=
  win f u y * win f (x - u) z + win f u y * win f z (x - u) * win f (u + y) (x - u + z)
    + win f y u * win f (x - u) z * win f (x - u + z) (u + y)

/-- Value of a one-front attack on `j` when `k` is the third ruler. -/
theorem single_value (hh : HeirOK M) (hG : M.G.Connected) (hf : PoorRewarding M.f)
    (hD : SinglesOK M) (h0 : Good c₀) {s : Profile V} (hs : Feasible M c₀ s) (hr : Reach M c₀ c)
    (hlow : ∀ c', Reach M c₀ c' → c'.active.card < c.active.card → IsMPE M c' s)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hA : c.active = {i, j, k})
    {l : List (Attack V)} (hv : a.Valid M.G c i) (hal : M.allow c i a) (ht : a.targets = {j})
    (hl : ValidPlan M i (after M c i a a.targets) l) :
    attackValue M s c i (a :: l) = (c.res i + c.res j + c.res k) *
      (win M.f (c.res i) (c.res j) * win M.f (c.res i + c.res j) (c.res k)) := by
  have hc := hr.good hh h0
  have r1 := Reach.step hr hv hal (W := {j}) (by rw [ht])
  have r0 := Reach.step hr hv hal (W := ∅) (empty_subset _)
  have a1 : (after M c i a {j}).active = {i, k} := by
    rw [active_win hv (by rw [ht]) ⟨j, by simp⟩, hA]
    ext z; simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; tauto
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, hij⟩
      · exact ⟨Or.inr (Or.inr rfl), hjk.symm⟩
  have a0 : i ∉ (after M c i a ∅).active := by
    rw [active_lose hh hv]; simp
  have hst : a.stake j = c.res i := by have := hv.total; rwa [ht, sum_singleton] at this
  have v1 : (after M c i a {j}).res i = c.res i + c.res j := by simp [after, hst]
  have v2 : (after M c i a {j}).res k = c.res k := by simp [after, hik.symm, hjk.symm, ht]
  have m1 := hlow _ r1 (card_after_lt hh hv (by rw [ht]))
  have g1 := r1.good hh h0
  have hi1 : i ∈ (after M c i a {j}).active := by rw [a1]; simp
  have val : exec M (fun c' => payoff M s i c' ∅) i l (after M c i a {j})
      = (c.res i + c.res j + c.res k) * win M.f (c.res i + c.res j) (c.res k) := by
    by_cases hne : l = []
    · subst hne
      simp only [exec, payoff]
      rw [value_two hh hG hf hD g1 m1 Reach.refl hik a1, v1, v2]
    · have hl' : ValidPlan M i (after M c i a {j}) l := by rw [← ht]; exact hl
      have := pick_two (P := ∅) hh hf.pos m1.feasible Reach.refl g1 hik a1 hne hi1 hl'
      rw [pick_attack _ _ _ _ hne] at this
      unfold attackValue at this
      rw [this, v1, v2]
  unfold attackValue
  rw [exec_one hf.pos hc _ _ hv ht, val]
  simp only [payoff]
  rw [E_inactive hh h0 hs _ _ r0 a0]
  ring

/-- Value of a two-front attack with three rulers. -/
theorem pair_value (hh : HeirOK M) (hG : M.G.Connected) (hf : PoorRewarding M.f)
    (hD : SinglesOK M) (h0 : Good c₀) {s : Profile V} (hs : Feasible M c₀ s) (hr : Reach M c₀ c)
    (hlow : ∀ c', Reach M c₀ c' → c'.active.card < c.active.card → IsMPE M c' s)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hA : c.active = {i, j, k})
    (hv : a.Valid M.G c i) (hal : M.allow c i a) (ht : a.targets = {j, k}) :
    attackValue M s c i [a] = (c.res i + c.res j + c.res k) *
      splitShare M.f (c.res i) (c.res j) (c.res k) (a.stake j) := by
  have hc := hr.good hh h0
  have hadd : a.stake j + a.stake k = c.res i := by
    have := hv.total; rwa [ht, sum_pair hjk] at this
  have r3 := Reach.step hr hv hal (W := {j, k}) (by rw [ht])
  have r1 := Reach.step hr hv hal (W := {j}) (by rw [ht]; simp)
  have r2 := Reach.step hr hv hal (W := {k}) (by rw [ht]; simp)
  have r0 := Reach.step hr hv hal (W := ∅) (empty_subset _)
  have a3 : (after M c i a {j, k}).active = {i} := by
    rw [active_win hv (by rw [ht]) ⟨j, by simp⟩, hA]
    ext z; simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; tauto
    · rintro rfl; tauto
  have a1 : (after M c i a {j}).active = {i, k} := by
    rw [active_win hv (by rw [ht]; simp) ⟨j, by simp⟩, hA]
    ext z; simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; tauto
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, hij⟩
      · exact ⟨Or.inr (Or.inr rfl), hjk.symm⟩
  have a2 : (after M c i a {k}).active = {i, j} := by
    rw [active_win hv (by rw [ht]; simp) ⟨k, by simp⟩, hA]
    ext z; simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; tauto
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, hik⟩
      · exact ⟨Or.inr (Or.inl rfl), hjk⟩
  have a0 : i ∉ (after M c i a ∅).active := by
    rw [active_lose hh hv]; simp
  have m1 := hlow _ r1 (card_after_lt hh hv (by rw [ht]; simp))
  have m2 := hlow _ r2 (card_after_lt hh hv (by rw [ht]; simp))
  unfold attackValue payoff
  rw [exec_pair hf.pos hc _ hjk hv ht,
    E_one hh hs r3 (by rw [a3, card_singleton]) _ (empty_subset _),
    value_two hh hG hf hD (r1.good hh h0) m1 Reach.refl hik a1,
    value_two hh hG hf hD (r2.good hh h0) m2 Reach.refl hij a2,
    E_inactive hh h0 hs _ _ r0 a0]
  have v3 : (after M c i a {j, k}).res i = c.res i + c.res j + c.res k := by
    simp only [after, ite_true, sum_pair hjk]; linarith
  have v1 : (after M c i a {j}).res i = a.stake j + c.res j := by
    simp only [after, ite_true, sum_singleton]
  have v1' : (after M c i a {j}).res k = c.res i - a.stake j + c.res k := by
    simp [after, hik.symm, hjk.symm, ht]; linarith
  have v2 : (after M c i a {k}).res i = c.res i - a.stake j + c.res k := by
    simp only [after, ite_true, sum_singleton]; linarith
  have v2' : (after M c i a {k}).res j = a.stake j + c.res j := by
    simp [after, hij.symm, hjk, ht]; ring
  have hk' : a.stake k = c.res i - a.stake j := by linarith
  rw [v3, v1, v1', v2, v2', hk']
  unfold splitShare
  ring

/-- With `f 0 = 0` the two one-front attacks are the end points of the divided attack. -/
theorem splitShare_right {f : ℝ → ℝ} (hf : ∀ x, 0 < x → 0 < f x) (hf0 : f 0 = 0) {x y z : ℝ}
    (hz : 0 < z) : splitShare f x y z x = win f x y * win f (x + y) z := by
  have e1 : win f 0 z = 0 := by simp [win, hf0]
  have e2 : win f z 0 = 1 := by simp [win, hf0, (hf z hz).ne']
  simp [splitShare, e1, e2]

theorem splitShare_left {f : ℝ → ℝ} (hf : ∀ x, 0 < x → 0 < f x) (hf0 : f 0 = 0) {x y z : ℝ}
    (hy : 0 < y) : splitShare f x y z 0 = win f x z * win f (x + z) y := by
  have e1 : win f 0 y = 0 := by simp [win, hf0]
  have e2 : win f y 0 = 1 := by simp [win, hf0, (hf y hy).ne']
  simp [splitShare, e1, e2]

theorem splitShare_continuousOn {f : ℝ → ℝ} (hf : ∀ x, 0 < x → 0 < f x) (hf0 : f 0 = 0)
    (hcont : ContinuousOn f (Set.Ici 0)) {x y z : ℝ} (hy : 0 < y) (hz : 0 < z) :
    ContinuousOn (splitShare f x y z) (Set.Icc 0 x) := by
  have hnn : ∀ t, 0 ≤ t → 0 ≤ f t := fun t ht => by
    rcases ht.eq_or_lt with h | h
    · rw [← h, hf0]
    · exact (hf t h).le
  have key : ∀ g h : ℝ → ℝ, ContinuousOn g (Set.Icc 0 x) → ContinuousOn h (Set.Icc 0 x) →
      (∀ u ∈ Set.Icc 0 x, 0 ≤ g u) → (∀ u ∈ Set.Icc 0 x, 0 ≤ h u) →
      (∀ u ∈ Set.Icc 0 x, 0 < g u ∨ 0 < h u) →
      ContinuousOn (fun u => win f (g u) (h u)) (Set.Icc 0 x) := by
    intro g h hg hh h1 h2 h3
    have cg : ContinuousOn (fun u => f (g u)) (Set.Icc 0 x) := hcont.comp hg h1
    have ch : ContinuousOn (fun u => f (h u)) (Set.Icc 0 x) := hcont.comp hh h2
    refine cg.div (cg.add ch) fun u hu => ?_
    rcases h3 u hu with h | h
    · exact (add_pos_of_pos_of_nonneg (hf _ h) (hnn _ (h2 u hu))).ne'
    · exact (add_pos_of_nonneg_of_pos (hnn _ (h1 u hu)) (hf _ h)).ne'
  have id' : ContinuousOn (fun u : ℝ => u) (Set.Icc 0 x) := continuousOn_id
  have co : ∀ t : ℝ, ContinuousOn (fun _ : ℝ => t) (Set.Icc 0 x) := fun t => continuousOn_const
  have sb : ContinuousOn (fun u : ℝ => x - u) (Set.Icc 0 x) := (co x).sub id'
  have p1 : ∀ u ∈ Set.Icc (0:ℝ) x, 0 ≤ u := fun u hu => hu.1
  have p2 : ∀ u ∈ Set.Icc (0:ℝ) x, 0 ≤ x - u := fun u hu => sub_nonneg.2 hu.2
  have p3 : ∀ u ∈ Set.Icc (0:ℝ) x, 0 < u + y := fun u hu => by linarith [hu.1]
  have p4 : ∀ u ∈ Set.Icc (0:ℝ) x, 0 < x - u + z := fun u hu => by linarith [hu.2]
  have q1 := key _ _ id' (co y) p1 (fun _ _ => hy.le) (fun _ _ => Or.inr hy)
  have q1' := key _ _ (co y) id' (fun _ _ => hy.le) p1 (fun _ _ => Or.inl hy)
  have q2 := key _ _ sb (co z) p2 (fun _ _ => hz.le) (fun _ _ => Or.inr hz)
  have q2' := key _ _ (co z) sb (fun _ _ => hz.le) p2 (fun _ _ => Or.inl hz)
  have q3 := key _ _ (id'.add (co y)) (sb.add (co z)) (fun u hu => (p3 u hu).le)
    (fun u hu => (p4 u hu).le) (fun u hu => Or.inl (p3 u hu))
  have q3' := key _ _ (sb.add (co z)) (id'.add (co y)) (fun u hu => (p4 u hu).le)
    (fun u hu => (p3 u hu).le) (fun u hu => Or.inl (p4 u hu))
  exact ((q1.mul q2).add ((q1.mul q2').mul q3)).add ((q1'.mul q2).mul q3')

/-- With three rulers, a valid plan starts with one of three kinds of attacks. -/
theorem targets_three (hv : a.Valid M.G c i) (hA : c.active = {i, j, k}) :
    a.targets = {j} ∨ a.targets = {k} ∨ a.targets = {j, k} := by
  have hsub : ∀ z ∈ a.targets, z = j ∨ z = k := by
    intro z hz
    have h1 := hv.targets_active hz
    rw [hA, mem_insert, mem_insert, mem_singleton] at h1
    rcases h1 with rfl | h1
    · exact absurd hz hv.not_mem
    · exact h1
  obtain ⟨z, hz⟩ := hv.nonempty
  by_cases h1 : j ∈ a.targets <;> by_cases h2 : k ∈ a.targets
  · right; right
    ext w; rw [mem_insert, mem_singleton]
    exact ⟨hsub w, by rintro (rfl | rfl) <;> assumption⟩
  · left
    ext w; rw [mem_singleton]
    refine ⟨fun hw => (hsub w hw).resolve_right fun e => h2 (e ▸ hw), ?_⟩
    rintro rfl; exact h1
  · right; left
    ext w; rw [mem_singleton]
    refine ⟨fun hw => (hsub w hw).resolve_left fun e => h1 (e ▸ hw), ?_⟩
    rintro rfl; exact h2
  · rcases hsub z hz with rfl | rfl
    · exact absurd hz h1
    · exact absurd hz h2

/-- After a complete victory on two fronts nobody is left to attack. -/
theorem plan_pair_nil (hA : c.active = {i, j, k}) (hv : a.Valid M.G c i)
    (ht : a.targets = {j, k}) {l : List (Attack V)}
    (hl : ValidPlan M i (after M c i a a.targets) l) : l = [] := by
  cases l with
  | nil => rfl
  | cons b l =>
    exfalso
    have h2 := hl.1
    obtain ⟨z, hz⟩ := h2.nonempty
    have h3 := h2.targets_active hz
    rw [active_win hv (Subset.refl _) hv.nonempty, hA, ht, mem_sdiff] at h3
    simp only [mem_insert, mem_singleton] at h3
    have : z = i := by tauto
    exact h2.not_mem (this ▸ hz)

/-- **Best attacks exist** at every state with at most three rulers when every division is
allowed and play is already an equilibrium with fewer rulers. -/
theorem best_exists_three (hh : HeirOK M) (hG : M.G.Connected) (hf : PoorRewarding M.f)
    (hf0 : M.f 0 = 0) (hcont : ContinuousOn M.f (Set.Ici 0)) (hall : ∀ c i a, M.allow c i a)
    (h0 : Good c₀) (s : Profile V) (c : Config V) (hcard : c.active.card ≤ 3) (hr : Reach M c₀ c)
    (hs : Feasible M c₀ s)
    (hlow : ∀ c', Reach M c₀ c' → c'.active.card < c.active.card → IsMPE M c' s) :
    ∀ i ∈ c.active, (∃ l, l ≠ [] ∧ ValidPlan M i c l) →
      ∃ l, l ≠ [] ∧ ValidPlan M i c l ∧ ∀ l', l' ≠ [] → ValidPlan M i c l' →
        attackValue M s c i l' ≤ attackValue M s c i l := by
  have hD : SinglesOK M := fun c i j _ => hall _ _ _
  intro i hi ⟨l₀, hne₀, hv₀⟩
  have hc := hr.good hh h0
  -- some opponent exists
  have hge : 2 ≤ c.active.card := by
    cases l₀ with
    | nil => exact absurd rfl hne₀
    | cons a l =>
      obtain ⟨j, hj⟩ := hv₀.1.nonempty
      have : ({i, j} : Finset V) ⊆ c.active := by
        intro z hz; rw [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hi
        · exact hv₀.1.targets_active hj
      have h2 := card_le_card this
      rwa [card_pair (fun e : i = j => hv₀.1.not_mem (by rw [e]; exact hj))] at h2
  have hcases : c.active.card = 2 ∨ c.active.card = 3 := by omega
  rcases hcases with h2 | h3
  · obtain ⟨y, hy, hAy⟩ : ∃ y, i ≠ y ∧ c.active = {i, y} := by
      obtain ⟨p, q, hpq, hA⟩ := card_eq_two.1 h2
      rw [hA, mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact ⟨q, hpq, hA⟩
      · exact ⟨p, hpq.symm, by rw [hA, pair_comm]⟩
    refine ⟨l₀, hne₀, hv₀, fun l hl hv => le_of_eq ?_⟩
    rw [← pick_attack s c ∅ i hl, ← pick_attack s c ∅ i hne₀,
      pick_two hh hf.pos hs hr hc hy hAy hl hi hv, pick_two hh hf.pos hs hr hc hy hAy hne₀ hi hv₀]
  · obtain ⟨j, k, hij, hik, hjk, hA⟩ : ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ c.active = {i, j, k} := by
      obtain ⟨p, q, r, hpq, hpr, hqr, hA⟩ := card_eq_three.1 h3
      rw [hA, mem_insert, mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact ⟨q, r, hpq, hpr, hqr, hA⟩
      · exact ⟨p, r, hpq.symm, hqr, hpr, by rw [hA]; ext; simp only [mem_insert, mem_singleton]; tauto⟩
      · exact ⟨p, q, hpr.symm, hqr.symm, hpq, by rw [hA]; ext; simp only [mem_insert, mem_singleton]; tauto⟩
    have hA' : c.active = {i, k, j} := by rw [hA, pair_comm j k]
    have pi := hc.pos i hi
    have pj := hc.pos j (by rw [hA]; simp)
    have pk := hc.pos k (by rw [hA]; simp)
    have sv := fun a l hv hal ht hl => single_value (a := a) (l := l) hh hG hf hD h0 hs hr hlow
      hij hik hjk hA hv hal ht hl
    have sv' := fun a l hv hal ht hl => single_value (a := a) (l := l) hh hG hf hD h0 hs hr hlow
      hik hij hjk.symm hA' hv hal ht hl
    have S0 : 0 < c.res i + c.res j + c.res k := by positivity
    by_cases hb : Nbr M.G c i j ∧ Nbr M.G c i k
    · obtain ⟨nj, nk⟩ := hb
      obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 pi.le)
        (splitShare_continuousOn hf.pos hf0 hcont (x := c.res i) pj pk)
      have bound : ∀ l, l ≠ [] → ValidPlan M i c l → attackValue M s c i l ≤
          (c.res i + c.res j + c.res k) * splitShare M.f (c.res i) (c.res j) (c.res k) u := by
        intro l hl hv
        cases l with
        | nil => exact absurd rfl hl
        | cons a l =>
          rcases targets_three hv.1 hA with ht | ht | ht
          · rw [sv a l hv.1 hv.2.1 ht hv.2.2, ← splitShare_right hf.pos hf0 pk]
            exact mul_le_mul_of_nonneg_left (hmax (Set.right_mem_Icc.2 pi.le)) S0.le
          · have e : c.res i + c.res k + c.res j = c.res i + c.res j + c.res k := by ring
            rw [sv' a l hv.1 hv.2.1 ht hv.2.2, ← splitShare_left hf.pos hf0 pj, e]
            exact mul_le_mul_of_nonneg_left (hmax (Set.left_mem_Icc.2 pi.le)) S0.le
          · obtain rfl := plan_pair_nil hA hv.1 ht hv.2.2
            rw [pair_value hh hG hf hD h0 hs hr hlow hij hik hjk hA hv.1 hv.2.1 ht]
            refine mul_le_mul_of_nonneg_left (hmax ⟨(hv.1.pos j (by rw [ht]; simp)).le, ?_⟩) S0.le
            have h1 := hv.1.total
            rw [ht, sum_pair hjk] at h1
            have h2 := hv.1.pos k (by rw [ht]; simp)
            linarith
      rcases hu.1.eq_or_lt with h1 | h1
      · refine ⟨[single c i k], List.cons_ne_nil _ _, ⟨single_valid hc hi nk, hall _ _ _, trivial⟩,
          fun l hl hv => (bound l hl hv).trans (le_of_eq ?_)⟩
        rw [sv' _ [] (single_valid hc hi nk) (hall _ _ _) rfl trivial, ← h1,
          splitShare_left hf.pos hf0 pj]; ring
      rcases hu.2.eq_or_lt with h2 | h2
      · refine ⟨[single c i j], List.cons_ne_nil _ _, ⟨single_valid hc hi nj, hall _ _ _, trivial⟩,
          fun l hl hv => (bound l hl hv).trans (le_of_eq ?_)⟩
        rw [sv _ [] (single_valid hc hi nj) (hall _ _ _) rfl trivial, h2,
          splitShare_right hf.pos hf0 pk]
      · set b : Attack V := ⟨{j, k}, fun z => if z = j then u else c.res i - u⟩ with hb
        have bj : b.stake j = u := by simp [hb]
        have bk : b.stake k = c.res i - u := by simp [hb, hjk.symm]
        have hbv : b.Valid M.G c i := by
          refine ⟨hi, ⟨j, by simp [hb]⟩, ?_, ?_, ?_⟩
          · intro z hz
            simp only [hb, mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          · intro z hz
            simp only [hb, mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl
            · rw [bj]; exact h1
            · rw [bk]; linarith
          · show ∑ z ∈ ({j, k} : Finset V), b.stake z = _
            rw [sum_pair hjk, bj, bk]; ring
        refine ⟨[b], List.cons_ne_nil _ _, ⟨hbv, hall _ _ _, trivial⟩, fun l hl hv => ?_⟩
        rw [pair_value hh hG hf hD h0 hs hr hlow hij hik hjk hA hbv (hall _ _ _) rfl, bj]
        exact bound l hl hv
    · -- only one neighbour: all plans have the same value
      have one : ∀ l l', l ≠ [] → l' ≠ [] → ValidPlan M i c l → ValidPlan M i c l' →
          attackValue M s c i l ≤ attackValue M s c i l' := by
        intro l l' hl hl' hv hv'
        cases l with
        | nil => exact absurd rfl hl
        | cons a l =>
        cases l' with
        | nil => exact absurd rfl hl'
        | cons a' l' =>
          have n1 := hv.1.nbr
          have n2 := hv'.1.nbr
          rcases targets_three hv.1 hA with ht | ht | ht <;>
            rcases targets_three hv'.1 hA with ht' | ht' | ht'
          · rw [sv a l hv.1 hv.2.1 ht hv.2.2, sv a' l' hv'.1 hv'.2.1 ht' hv'.2.2]
          · exact absurd ⟨n1 j (by rw [ht]; simp), n2 k (by rw [ht']; simp)⟩ hb
          · exact absurd ⟨n2 j (by rw [ht']; simp), n2 k (by rw [ht']; simp)⟩ hb
          · exact absurd ⟨n2 j (by rw [ht']; simp), n1 k (by rw [ht]; simp)⟩ hb
          · rw [sv' a l hv.1 hv.2.1 ht hv.2.2, sv' a' l' hv'.1 hv'.2.1 ht' hv'.2.2]
          · exact absurd ⟨n2 j (by rw [ht']; simp), n2 k (by rw [ht']; simp)⟩ hb
          · exact absurd ⟨n1 j (by rw [ht]; simp), n1 k (by rw [ht]; simp)⟩ hb
          · exact absurd ⟨n1 j (by rw [ht]; simp), n1 k (by rw [ht]; simp)⟩ hb
          · exact absurd ⟨n1 j (by rw [ht]; simp), n1 k (by rw [ht]; simp)⟩ hb
      exact ⟨l₀, hne₀, hv₀, fun l hl hv => one l l₀ hl hne₀ hv hv₀⟩

end SR01
