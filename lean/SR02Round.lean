/- SR02Round: three rulers; payoffs of all rulers after an attack, as explicit functions of the
resources and of the shares of the army sent to each neighbour. -/
import SR01Cont
import SR01Line
import SR02Sel

open Finset

namespace SR01

variable {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c c₀ : Config V} {i j k z : V}
  {a : Attack V} {W : Finset V} {s : Profile V}

/-- Force sent against `z`, zero when `z` is not attacked. -/
def stk (a : Attack V) (z : V) : ℝ := if z ∈ a.targets then a.stake z else 0

theorem win_zero_right {f : ℝ → ℝ} (hf : ∀ x, 0 < x → 0 < f x) (h0 : f 0 = 0) {x : ℝ} (hx : 0 < x) :
    win f x 0 = 1 := by simp [win, h0, (hf x hx).ne']

theorem win_zero_left {f : ℝ → ℝ} (h0 : f 0 = 0) (x : ℝ) : win f 0 x = 0 := by simp [win, h0]

theorem Nice.singlesB (N : Nice M) : SinglesOK M := fun _ _ _ _ => N.all _ _ _

/-- A set of three with a chosen element. -/
theorem three_split (h : c.active.card = 3) (hi : i ∈ c.active) (hz : z ∈ c.active) (hzi : z ≠ i) :
    ∃ y, i ≠ y ∧ z ≠ y ∧ c.active = {i, z, y} := by
  have h1 : (c.active.erase i).card = 2 := by rw [card_erase_of_mem hi, h]
  have h2 : ((c.active.erase i).erase z).card = 1 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨hzi, hz⟩), h1]
  obtain ⟨y, hy⟩ := card_eq_one.1 h2
  have hy' : y ∈ (c.active.erase i).erase z := by rw [hy]; simp
  simp only [mem_erase] at hy'
  refine ⟨y, hy'.2.1.symm, hy'.1.symm, ?_⟩
  rw [← insert_erase hi, ← insert_erase (mem_erase.2 ⟨hzi, hz⟩), hy]

theorem total_three (hc : Good c) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hA : c.active = {i, j, k}) : total c = c.res i + c.res j + c.res k := by
  unfold total
  rw [← sum_subset (subset_univ c.active) (fun j _ hj => hc.zero j hj), hA,
    sum_insert (by simp [hij, hik]), sum_pair hjk]
  ring

/-- Payoff of a ruler who is not the attacker, three rulers. -/
theorem other_value (N : Nice M) (h0 : Good c₀) (hs : Feasible M c₀ s) (hr : Reach M c₀ c)
    (hlow : ∀ c', Reach M c₀ c' → c'.active.card < c.active.card → IsMPE M c' s)
    (hcard : c.active.card = 3) (hi : i ∈ c.active) {l : List (Attack V)}
    (hv : ValidPlan M i c (a :: l)) (hz : z ∈ c.active) (hzi : z ≠ i) :
    exec M (fun c' => payoff M s z c' ∅) i (a :: l) c = total c *
      (win M.f (c.res z) (stk a z) * win M.f (c.res z + stk a z) (total c - c.res z - stk a z)) := by
  obtain ⟨hh, hG, hf, hf0, hall⟩ := N
  have hD : SinglesOK M := fun _ _ _ _ => hall _ _ _
  obtain ⟨y, hiy, hzy, hA⟩ := three_split hcard hi hz hzi
  have hc := hr.good hh h0
  have hy : y ∈ c.active := by rw [hA]; simp
  have pz := hc.pos z hz
  have pi := hc.pos i hi
  have py := hc.pos y hy
  have hT := total_three hc hzi.symm hiy hzy hA
  have hva := hv.1
  have rW : ∀ W, W ⊆ a.targets → Reach M c₀ (after M c i a W) := fun W hW =>
    Reach.step hr hva (hall _ _ _) hW
  have mW : ∀ W, W ⊆ a.targets → IsMPE M (after M c i a W) s := fun W hW =>
    hlow _ (rW W hW) (card_after_lt hh hva hW)
  have a0 : (after M c i a ∅).active = {z, y} := by
    rw [active_lose hh hva, hA]; ext w; simp only [mem_erase, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; tauto
    · rintro (rfl | rfl)
      · exact ⟨hzi, by simp⟩
      · exact ⟨hiy.symm, by simp⟩
  -- value of a two-ruler state for `z`
  have two : ∀ W, W ⊆ a.targets → ∀ u, z ≠ u → (after M c i a W).active = {z, u} →
      payoff M s z (after M c i a W) ∅ = ((after M c i a W).res z + (after M c i a W).res u) *
        win M.f ((after M c i a W).res z) ((after M c i a W).res u) := fun W hW u hu hAu =>
    value_two hh hG hf hD ((rW W hW).good hh h0) (mW W hW) Reach.refl hu hAu
  have dead : ∀ W, W ⊆ a.targets → z ∈ W → payoff M s z (after M c i a W) ∅ = 0 := by
    intro W hW hzW
    refine E_inactive hh h0 hs _ _ (rW W hW) ?_
    rw [active_win hva hW ⟨z, hzW⟩]; simp [hzW]
  rcases targets_three hva hA with ht | ht | ht
  · have hst : a.stake z = c.res i := by have := hva.total; rwa [ht, sum_singleton] at this
    have e : stk a z = c.res i := by simp [stk, ht, hst]
    have hW : ({z} : Finset V) ⊆ a.targets := by rw [ht]
    have a1 : (after M c i a {z}).active = {i, y} := by
      rw [active_win hva hW ⟨z, by simp⟩, hA]; ext w
      simp only [mem_sdiff, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩; tauto
      · rintro (rfl | rfl)
        · exact ⟨by simp, hzi.symm⟩
        · exact ⟨by simp, hzy.symm⟩
    have v1 : exec M (fun c' => payoff M s z c' ∅) i l (after M c i a {z}) = 0 := by
      refine exec_const hh (c₀ := c₀) (A := (after M c i a {z}).active)
        (N := (after M c i a {z}).active.card + 1) (fun c' hr' hsub _ => ?_) l _ (rW _ hW)
        (Subset.refl _) (by have := hv.2.2; rwa [ht] at this) (Nat.le_succ _)
        (Or.inr (Nat.lt_succ_self _))
      refine E_inactive hh h0 hs _ _ hr' fun hz' => ?_
      have := hsub hz'
      rw [a1] at this; simp [hzi, hzy] at this
    rw [exec_one hf.pos hc _ l hva ht, v1, two ∅ (empty_subset _) y hzy a0, e, hT]
    have e1 : (after M c i a ∅).res z = c.res z + c.res i := by simp [after, hzi, ht, hst]
    have e2 : (after M c i a ∅).res y = c.res y := by simp [after, hiy.symm, ht, hzy.symm]
    rw [e1, e2]
    have e3 : c.res i + c.res z + c.res y - c.res z - c.res i = c.res y := by ring
    rw [e3]; ring
  · have hst : a.stake y = c.res i := by have := hva.total; rwa [ht, sum_singleton] at this
    have e : stk a z = 0 := by simp [stk, ht, hzy]
    have hW : ({y} : Finset V) ⊆ a.targets := by rw [ht]
    have a1 : (after M c i a {y}).active = {z, i} := by
      rw [active_win hva hW ⟨y, by simp⟩, hA]; ext w
      simp only [mem_sdiff, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩; tauto
      · rintro (rfl | rfl)
        · exact ⟨by simp, hzy⟩
        · exact ⟨by simp, hiy⟩
    have g1 := (rW _ hW).good hh h0
    have e1 : (after M c i a {y}).res z = c.res z := by simp [after, hzi, ht, hzy]
    have e2 : (after M c i a {y}).res i = c.res i + c.res y := by simp [after, hst]
    have v1 : exec M (fun c' => payoff M s z c' ∅) i l (after M c i a {y})
        = (c.res z + (c.res i + c.res y)) * win M.f (c.res z) (c.res i + c.res y) := by
      by_cases hl : l = []
      · subst hl
        simp only [exec]
        rw [two {y} hW i hzi a1, e1, e2]
      · have hv2 : ValidPlan M i (after M c i a {y}) l := by have := hv.2.2; rwa [ht] at this
        have := pick_two (P := ∅) hh hf.pos (mW _ hW).feasible Reach.refl g1 hzi a1 hl
          (by rw [a1]; simp) hv2
        simp only [pick, hl, ite_false] at this
        rw [e1, e2] at this
        exact this
    rw [exec_one hf.pos hc _ l hva ht, v1, two ∅ (empty_subset _) y hzy a0, e, hT,
      win_zero_right hf.pos hf0 pz]
    have e3 : (after M c i a ∅).res z = c.res z := by simp [after, hzi, ht, hzy]
    have e4 : (after M c i a ∅).res y = c.res i + c.res y := by simp [after, hiy.symm, ht, hst]; ring
    rw [e3, e4]
    have e5 : c.res i + c.res z + c.res y - c.res z - 0 = c.res i + c.res y := by ring
    rw [e5, add_zero]
    have := win_add hf.pos pi py
    linear_combination (c.res i + c.res z + c.res y) * win M.f (c.res z) (c.res i + c.res y) * this
  · obtain rfl := plan_pair_nil hA hva ht hv.2.2
    have hadd : a.stake z + a.stake y = c.res i := by
      have := hva.total; rwa [ht, sum_pair hzy] at this
    have qz := hva.pos z (by rw [ht]; simp)
    have qy := hva.pos y (by rw [ht]; simp)
    have e : stk a z = a.stake z := by simp [stk, ht]
    have W1 : ({z, y} : Finset V) ⊆ a.targets := by rw [ht]
    have W2 : ({z} : Finset V) ⊆ a.targets := by rw [ht]; simp
    have W3 : ({y} : Finset V) ⊆ a.targets := by rw [ht]; simp
    have a1 : (after M c i a {y}).active = {z, i} := by
      rw [active_win hva W3 ⟨y, by simp⟩, hA]; ext w
      simp only [mem_sdiff, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩; tauto
      · rintro (rfl | rfl)
        · exact ⟨by simp, hzy⟩
        · exact ⟨by simp, hiy⟩
    rw [exec_pair hf.pos hc _ hzy hva ht, dead _ W1 (by simp), dead _ W2 (by simp),
      two {y} W3 i hzi a1, two ∅ (empty_subset _) y hzy a0, e, hT]
    have e1 : (after M c i a {y}).res z = c.res z + a.stake z := by simp [after, hzi, ht, hzy]
    have e2 : (after M c i a {y}).res i = a.stake y + c.res y := by simp [after]
    have e3 : (after M c i a ∅).res z = c.res z + a.stake z := by simp [after, hzi, ht]
    have e4 : (after M c i a ∅).res y = a.stake y + c.res y := by
      simp [after, hiy.symm, ht]; ring
    rw [e1, e2, e3, e4]
    have e5 : c.res i + c.res z + c.res y - c.res z - a.stake z = a.stake y + c.res y := by linarith
    have e6 : c.res z + a.stake z + (a.stake y + c.res y) = c.res i + c.res z + c.res y := by
      linarith
    rw [e5, e6]
    have := win_add hf.pos qy py
    linear_combination (c.res i + c.res z + c.res y) * win M.f (c.res z) (a.stake z) *
      win M.f (c.res z + a.stake z) (a.stake y + c.res y) * this

/-- Payoffs of all rulers add up to all resources. -/
theorem exec_three_sum (N : Nice M) (h0 : Good c₀) (hs : Feasible M c₀ s) (hr : Reach M c₀ c)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hA : c.active = {i, j, k})
    {l : List (Attack V)} (hl : l ≠ []) (hv : ValidPlan M z c l) :
    exec M (fun c' => payoff M s i c' ∅) z l c + exec M (fun c' => payoff M s j c' ∅) z l c
      + exec M (fun c' => payoff M s k c' ∅) z l c = total c := by
  have hh := N.heir
  have hf := N.poor.pos
  rw [← exec_add, ← exec_add]
  refine exec_const hh (c₀ := c₀) (A := c.active) (N := c.active.card) (fun c' hr' hsub _ => ?_) l c hr
    (Subset.refl _) hv le_rfl (Or.inl hl)
  have g' := hr'.good hh h0
  -- resources of rulers outside `{i, j, k}` stay zero
  have fe : Feasible M c' s := fun c'' h => hs c'' (hr'.trans h)
  unfold payoff
  rw [← E_add hh fe _ _ c' ∅ Reach.refl, ← E_add hh fe _ _ c' ∅ Reach.refl]
  refine E_const hh hf g' fe (fun c'' hr'' => ?_) c' ∅ Reach.refl
  have g'' := hr''.good hh g'
  have hsub' : c''.active ⊆ c.active := by
    refine Subset.trans ?_ hsub
    clear g'' hsub
    induction hr'' with
    | refl => exact Subset.refl _
    | step _ hv' _ hW ih => exact (active_after_subset hh hv' hW).trans ih
  have t1 : total c'' = total c := by rw [total_reach (hr'.trans hr''), total_reach hr]
  rw [← t1]; unfold total
  rw [← sum_subset (subset_univ c.active) (fun j _ hj => g''.zero j fun h => hj (hsub' h)), hA,
    sum_insert (by simp [hij, hik]), sum_pair hjk]
  ring

end SR01
