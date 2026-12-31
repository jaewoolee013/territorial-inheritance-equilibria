/- SR05ZA: the fork of five blocks and a connected map of this form for every number `n ≥ 5` of rulers. -/
import SR05W
import SR05Y
import SR04AN
import SR04AP
import SR03T
import SR02Exist4
import SR01Line
import SR01Cont
import SR01Tullock
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import SR01Asym
import SR01Claims

open Finset

namespace SR05

open Real SR01 SR03 SR03.Mix SR04

variable {γ : ℝ} {n : ℕ} {G : SimpleGraph (Fin n)} {e : Fin 5 → Fin n} {q : Fin n → Fin 5}

/-- **The five blocks.** `0` borders `1` and `4`; `4` borders `2` and `3`; no other two blocks border each other, except perhaps `1` and `4`. -/
structure Fork5 (Q : SimpleGraph (Fin 5)) : Prop where
  a01 : Q.Adj 0 1
  a04 : Q.Adj 0 4
  a42 : Q.Adj 4 2
  a43 : Q.Adj 4 3
  n02 : ¬ Q.Adj 0 2
  n03 : ¬ Q.Adj 0 3
  n12 : ¬ Q.Adj 1 2
  n13 : ¬ Q.Adj 1 3
  n23 : ¬ Q.Adj 2 3

theorem quo_nbr (B : Blocks e q) {M : Model (Fin n)} (r0 : Fin 5 → ℝ) (a b : Fin 5) :
    Nbr M.G (up e q (start r0)) (e a) (e b) ↔ (quo M.G q).Adj a b := by
  constructor
  · rintro ⟨h, u, v, h1, h2, h3⟩
    exact ⟨fun e' => h (by rw [e']), u, v, B.inj h1, B.inj h2, h3⟩
  · rintro ⟨h, u, v, h1, h2, h3⟩
    refine ⟨fun e' => h (B.inj e'), u, v, ?_, ?_, h3⟩
    · show e (q u) = e a; rw [h1]
    · show e (q v) = e b; rw [h2]

/-! ### A map for every number of rulers -/

/-- The fork `1 - 0 - 4`, `2 - 4`, `3 - 4` with `n - 5` more leaves at the vertex `4`. -/
def forkT (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := (i.val, j.val) ∈ ({(1, 0), (0, 4), (2, 4), (3, 4)} : Finset (ℕ × ℕ)) ∨ (j.val, i.val) ∈ ({(1, 0), (0, 4), (2, 4), (3, 4)} : Finset (ℕ × ℕ)) ∨
    (i.val = 4 ∧ 5 ≤ j.val) ∨ (j.val = 4 ∧ 5 ≤ i.val)
  symm := ⟨fun _ _ h => by tauto⟩
  loopless := ⟨fun i h => by simp only [mem_insert, mem_singleton, Prod.mk.injEq] at h; omega⟩

def fr (v : Fin n) : Fin 5 := if h : v.val < 5 then ⟨v.val, h⟩ else 4

theorem fr_blocks (hn : 5 ≤ n) : Blocks (Fin.castLE hn) (fr (n := n)) := ⟨fun u => by simp [fr]⟩

theorem fr_val (v : Fin n) : (v.val < 5 ∧ (fr v).val = v.val) ∨ (5 ≤ v.val ∧ (fr v).val = 4) := by
  unfold fr; split_ifs with h
  · exact Or.inl ⟨h, rfl⟩
  · exact Or.inr ⟨by omega, rfl⟩

theorem forkT_quo (hn : 5 ≤ n) (a b : Fin 5) : (quo (forkT n) fr).Adj a b ↔ (a.val, b.val) ∈ ({(1, 0), (0, 4), (2, 4), (3, 4)} : Finset (ℕ × ℕ)) ∨
    (b.val, a.val) ∈ ({(1, 0), (0, 4), (2, 4), (3, 4)} : Finset (ℕ × ℕ)) := by
  constructor
  · rintro ⟨h, u, v, rfl, rfl, h3⟩
    have h : (fr u).val ≠ (fr v).val := fun e => h (Fin.ext e)
    have h3 : (u.val, v.val) ∈ ({(1, 0), (0, 4), (2, 4), (3, 4)} : Finset (ℕ × ℕ)) ∨ (v.val, u.val) ∈ ({(1, 0), (0, 4), (2, 4), (3, 4)} : Finset (ℕ × ℕ)) ∨
      (u.val = 4 ∧ 5 ≤ v.val) ∨ (v.val = 4 ∧ 5 ≤ u.val) := h3
    simp only [mem_insert, mem_singleton, Prod.mk.injEq] at h3 ⊢
    rcases fr_val u with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases fr_val v with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;> omega
  · intro h
    refine ⟨?_, Fin.castLE hn a, Fin.castLE hn b, (fr_blocks hn).id a, (fr_blocks hn).id b, ?_⟩
    · rintro rfl
      simp only [mem_insert, mem_singleton, Prod.mk.injEq] at h; omega
    · rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)

theorem forkT_fork (hn : 5 ≤ n) : Fork5 (quo (forkT n) fr) := by
  constructor <;> rw [forkT_quo hn] <;> decide

theorem forkT_pre (hn : 5 ≤ n) (u : Fin 5) : ((forkT n).induce {v | fr v = u}).Preconnected := by
  have key : ∀ v : Fin n, ∀ hv : fr v = u, ((forkT n).induce {v | fr v = u}).Reachable ⟨v, hv⟩ ⟨Fin.castLE hn u, (fr_blocks hn).id u⟩ := by
    intro v hv
    rcases fr_val v with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · have : v = Fin.castLE hn u := Fin.ext (by rw [← a2, hv]; rfl)
      subst this; exact SimpleGraph.Reachable.refl _
    · refine SimpleGraph.Adj.reachable ?_
      show (forkT n).Adj v (Fin.castLE hn u)
      refine Or.inr (Or.inr (Or.inr ⟨?_, a1⟩))
      show u.val = 4; rw [← hv, a2]
  exact fun a b => (key a.1 a.2).trans (key b.1 b.2).symm

theorem forkT_conn (hn : 5 ≤ n) : (forkT n).Connected := by
  have w : Fin n := ⟨4, by omega⟩
  have adj : ∀ (a b : ℕ) (ha : a < n) (hb : b < n), ((a, b) ∈ ({(1, 0), (0, 4), (2, 4), (3, 4)} : Finset (ℕ × ℕ)) ∨ (b = 4 ∧ 5 ≤ a)) →
      (forkT n).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := fun a b ha hb h => SimpleGraph.Adj.reachable (by
        rcases h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr h)))
  have key : ∀ v : Fin n, (forkT n).Reachable v ⟨4, by omega⟩ := by
    rintro ⟨v, hv⟩
    by_cases h5 : 5 ≤ v
    · exact adj v 4 hv (by omega) (Or.inr ⟨rfl, h5⟩)
    · have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · exact adj 0 4 hv (by omega) (Or.inl (by decide))
      · exact (adj 1 0 hv (by omega) (Or.inl (by decide))).trans (adj 0 4 (by omega) (by omega) (Or.inl (by decide)))
      · exact adj 2 4 hv (by omega) (Or.inl (by decide))
      · exact adj 3 4 hv (by omega) (Or.inl (by decide))
      · exact SimpleGraph.Reachable.refl _
  exact { preconnected := fun a b => (key a).trans (key b).symm, nonempty := ⟨w⟩ }

end SR05
