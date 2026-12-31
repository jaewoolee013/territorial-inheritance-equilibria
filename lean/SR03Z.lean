/- SR03Z: limits of whole plans; closed graph and nonemptiness of the sets of equilibrium payoffs with memory. -/
import SR03Y

open Finset Filter Topology

namespace SR03

open SR01

variable {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c c₀ : Config V} {i j : V} {P W : Finset V} {a : Attack V}
  {K : Config V → Set (V → ℝ)}

/-- Payoff vectors of a plan, attack by attack. -/
def Phi (M : Model V) (K : Config V → Set (V → ℝ)) (i : V) : List (Attack V) → Config V → Set (V → ℝ)
  | [], c => K c
  | a :: l, c => {w | ∃ v : Finset V → V → ℝ, (∀ W ⊆ a.targets, W ≠ a.targets → v W ∈ K (after M c i a W)) ∧
      v a.targets ∈ Phi M K i l (after M c i a a.targets) ∧ ∀ j, w j = ∑ W ∈ a.targets.powerset, prob M c a W * v W j}

theorem phi_iff : ∀ (l : List (Attack V)) (c : Config V) (w : V → ℝ), w ∈ Phi M K i l c ↔
    ∃ g : List (Finset V) → V → ℝ, (∀ ω, Outc l ω → g ω ∈ K (run M i l ω c)) ∧ ∀ j, w j = execH M i l c (fun ω => g ω j)
  | [], c, w => by
      constructor
      · intro h; exact ⟨fun _ => w, fun ω _ => h, fun j => rfl⟩
      · rintro ⟨g, h1, h2⟩
        have : w = g [] := funext h2
        rw [this]; exact h1 [] rfl
  | a :: l, c, w => by
      constructor
      · rintro ⟨v, h1, h2, h3⟩
        obtain ⟨g, h4, h5⟩ := (phi_iff l _ _).1 h2
        refine ⟨fun ω => match ω with
          | [] => 0
          | W :: ω => if W = a.targets then g ω else v W, ?_, fun j => ?_⟩
        · rintro (_ | ⟨W, ω⟩) ho
          · exact ho.elim
          · have ho2 := ho.2
            by_cases e : W = a.targets
            · simp only [e, ite_true, run] at ho2 ⊢; exact h4 ω ho2
            · simp only [e, ite_false, run]; exact h1 W ho.1 e
        · rw [h3 j]; simp only [execH]
          refine sum_congr rfl fun W _ => ?_
          congr 1
          by_cases e : W = a.targets
          · subst e; simp only [ite_true]; exact h5 j
          · simp only [e, ite_false]
      · rintro ⟨g, h1, h2⟩
        refine ⟨fun W => if W = a.targets then fun j => execH M i l (after M c i a a.targets) (fun ω => g (a.targets :: ω) j)
          else g [W], fun W hW e => ?_, ?_, fun j => ?_⟩
        · have := h1 [W] ⟨hW, by rw [ite_eq_right e]⟩
          simpa [run, e] using this
        · simp only [ite_true]
          refine (phi_iff l _ _).2 ⟨fun ω => g (a.targets :: ω), fun ω ho => ?_, fun j => rfl⟩
          have := h1 (a.targets :: ω) ⟨subset_rfl, by rw [ite_eq_left rfl]; exact ho⟩
          simpa [run] using this
        · rw [h2 j]; simp only [execH]
          refine sum_congr rfl fun W _ => ?_
          congr 1
          by_cases e : W = a.targets
          · subst e; simp only [ite_true]
          · simp only [e, ite_false]

theorem att_iff {C : Set (V → ℝ)} {l : List (Attack V)} {w : V → ℝ} :
    w ∈ Att M K C i l c ↔ (l = [] ∧ w ∈ C) ∨ (l ≠ [] ∧ w ∈ Phi M K i l c) := by
  rw [phi_iff]
  by_cases e : l = []
  · simp [Att, e]
  · simp [Att, e]

/-- All vectors in the set are nonnegative and at most the total of resources. -/
def Bx (K : Config V → Set (V → ℝ)) (c : Config V) : Prop := ∀ w ∈ K c, ∀ j, 0 ≤ w j ∧ w j ≤ sumR c

theorem phi_box (hM : Nice M) : ∀ (l : List (Attack V)) (c : Config V), (∀ c', Good c' → c'.active.card < c.active.card → Bx K c') →
    (l = [] → Bx K c) → Good c → ValidPlan M i c l → Bx (fun c => Phi M K i l c) c
  | [], c, _, h, _, _ => h rfl
  | a :: l, c, h, _, hc, hv => by
      rintro w ⟨v, h1, h2, h3⟩ j
      have bd : ∀ W ⊆ a.targets, 0 ≤ v W j ∧ v W j ≤ sumR c := by
        intro W hW
        have lt := card_after_lt hM.heir hv.1 hW
        have gd := hc.after hM.heir hv.1 hW
        have et : sumR (after M c i a W) = sumR c := total_after hv.1 hW
        rw [← et]
        by_cases e : W = a.targets
        · subst e
          exact phi_box hM l _ (fun c' g' l' => h c' g' (l'.trans lt)) (fun _ => h _ gd lt) gd hv.2.2 _ h2 j
        · exact h _ gd lt _ (h1 W hW e) j
      rw [h3 j]
      have pp : ∀ W ∈ a.targets.powerset, 0 ≤ prob M c a W := fun W hW => (prob_pos hM.poor.pos hc hv.1 (mem_powerset.1 hW)).le
      constructor
      · exact sum_nonneg fun W hW => mul_nonneg (pp W hW) (bd W (mem_powerset.1 hW)).1
      · calc ∑ W ∈ a.targets.powerset, prob M c a W * v W j ≤ ∑ W ∈ a.targets.powerset, prob M c a W * sumR c :=
              sum_le_sum fun W hW => mul_le_mul_of_nonneg_left (bd W (mem_powerset.1 hW)).2 (pp W hW)
          _ = sumR c := by rw [← sum_mul, prob_sum, one_mul]

end SR03
