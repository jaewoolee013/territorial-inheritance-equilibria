/- SR06D: the lottery in proportion to the stakes, and "the largest stake inherits" with ties decided by the attacker: equilibria with memory on
every map with any number of rulers. -/
import SR06C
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

open Finset Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SR06

open SR01
open SR03 (sumR good_nonneg good_le_sumR limA subseq_box)

variable {V : Type} [Fintype V] [DecidableEq V] {L : LModel V} {c c₀ : Config V} {i j h t : V} {P W : Finset V} {a : Attack V} {o : Out V}

/-- **Lottery in proportion to the stakes.**  Nature draws the heir; the label is not used (it has to be the attacker's name). -/
noncomputable def propL (G : SimpleGraph V) (f : ℝ → ℝ) : LModel V where
  G := G
  f := f
  tag _ i _ t := t = i
  lot _ _ b h := b.1.stake h / ∑ k ∈ b.1.targets, b.1.stake k

/-- **The largest stake inherits**; when several stakes are largest the attacker names one of them. -/
def maxL (G : SimpleGraph V) (f : ℝ → ℝ) : LModel V where
  G := G
  f := f
  tag _ _ a t := t ∈ a.targets ∧ ∀ k ∈ a.targets, a.stake k ≤ a.stake t
  lot _ _ b h := if h = b.2 then 1 else 0

theorem prop_lott {G : SimpleGraph V} {f : ℝ → ℝ} : Lott (propL G f) := by
  have p : ∀ {c : Config V} {i : V} {a : Attack V}, a.Valid G c i → 0 < ∑ k ∈ a.targets, a.stake k := fun hv => sum_pos hv.pos hv.nonempty
  refine ⟨fun c i a t h hv _ hh => div_nonneg (hv.pos h hh).le (p hv).le, fun c i a t hv _ => ?_⟩
  show ∑ h ∈ a.targets, a.stake h / ∑ k ∈ a.targets, a.stake k = 1
  rw [← sum_div, div_self (p hv).ne']

theorem max_lott {G : SimpleGraph V} {f : ℝ → ℝ} : Lott (maxL G f) := by
  refine ⟨fun c i a t h hv _ hh => ?_, fun c i a t hv ht => ?_⟩
  · show (0:ℝ) ≤ if h = t then 1 else 0
    split_ifs <;> norm_num
  · show ∑ h ∈ a.targets, (if h = t then (1:ℝ) else 0) = 1
    rw [sum_ite_eq' a.targets t, ite_eq_left ht.1]

variable {C : ℕ → Config V} {A : ℕ → Attack V} {S : Finset V} {x : V → ℝ}

theorem AConv.total (h : AConv L C c i A S x) : ∑ j ∈ S, x j = c.res i ∧ ∑ j ∈ (limA S x).targets, x j = c.res i := by
  refine ⟨?_, h.valid_lim.total⟩
  refine tendsto_nhds_unique (tendsto_finsetSum S fun j hj => h.lim j hj) ?_
  have : (fun n => ∑ j ∈ S, (A n).stake j) = fun n => (C n).res i := by
    funext n; rw [← h.tar n]; exact (h.valid n).total
  rw [this]; exact h.conv.lim i

theorem AConv.zero (h : AConv L C c i A S x) (hj : j ∈ S) (hn : j ∉ (limA S x).targets) : x j = 0 := by
  have : ¬ 0 < x j := fun e => hn (mem_filter.2 ⟨hj, e⟩)
  exact le_antisymm (not_lt.1 this) (h.nonneg hj)

theorem prop_closed {G : SimpleGraph V} {f : ℝ → ℝ} : Closed (propL G f) := by
  refine ⟨fun C c i A S x t h ht => ⟨ht 0, fun k hk => ?_⟩, fun c i a t _ _ ht _ _ _ => ht⟩
  have pos : 0 < c.res i := h.good.pos i h.valid_lim.active
  have lim : Tendsto (fun n => (A n).stake k / (C n).res i) atTop (𝓝 (x k / c.res i)) := (h.lim k hk).div (h.conv.lim i) pos.ne'
  refine (lim.congr fun n => ?_).trans (le_of_eq ?_)
  · show _ = (A n).stake k / ∑ l ∈ (A n).targets, (A n).stake l
    rw [(h.valid n).total]
  · congr 1
    split_ifs with e
    · show _ = x k / ∑ l ∈ (limA S x).targets, x l
      rw [h.total.2]
    · rw [h.zero hk e, zero_div]

theorem max_closed {G : SimpleGraph V} {f : ℝ → ℝ} : Closed (maxL G f) := by
  refine ⟨fun C c i A S x t h ht => ?_, fun c i a t hc hv ht C hC n => ⟨ht.1, fun k hk => ?_⟩⟩
  · have tS : t ∈ S := h.tar 0 ▸ (ht 0).1
    have le : ∀ k ∈ S, x k ≤ x t := fun k hk =>
      le_of_tendsto_of_tendsto' (h.lim k hk) (h.lim t tS) fun n => (ht n).2 k (by rw [h.tar n]; exact hk)
    have tT : t ∈ (limA S x).targets := by
      by_contra hn
      have z := h.zero tS hn
      have : ∑ j ∈ S, x j ≤ 0 := sum_nonpos fun j hj => (le j hj).trans z.le
      rw [h.total.1] at this
      exact absurd (h.good.pos i h.valid_lim.active) (not_lt.2 this)
    refine ⟨⟨tT, fun k hk => le k (limA_sub hk)⟩, fun k hk => ?_⟩
    show Tendsto (fun _ : ℕ => if k = t then (1:ℝ) else 0) atTop (𝓝 (if k ∈ (limA S x).targets then (if k = t then (1:ℝ) else 0) else 0))
    have : (if k ∈ (limA S x).targets then (if k = t then (1:ℝ) else 0) else 0) = if k = t then 1 else 0 := by
      by_cases e : k = t
      · subst e; simp [tT]
      · simp [e]
    rw [this]; exact tendsto_const_nhds
  · have hi := hc.pos i hv.active
    have hn := (hC.good n).pos i (hC.act n ▸ hv.active)
    exact mul_le_mul_of_nonneg_right (ht.2 k hk) (div_pos hn hi).le

theorem start_good {n : ℕ} {r : Fin n → ℝ} (hr : ∀ v, 0 < r v) : Good (start r) := Good.start hr

/-- **Lottery in proportion to the stakes: an equilibrium with memory always exists**, for every `n`, every map and all positive resources. -/
theorem prop_exists {n : ℕ} (G : SimpleGraph (Fin n)) {f : ℝ → ℝ} (hf : Reg f) {r : Fin n → ℝ} (hr : ∀ v, 0 < r v) :
    ∃ σ, IsSPE (propL G f) (start r, ∅) σ := exists_spe prop_lott hf prop_closed (start_good hr)

/-- **The largest stake inherits, ties decided by the attacker: an equilibrium with memory always exists.** -/
theorem max_exists {n : ℕ} (G : SimpleGraph (Fin n)) {f : ℝ → ℝ} (hf : Reg f) {r : Fin n → ℝ} (hr : ∀ v, 0 < r v) :
    ∃ σ, IsSPE (maxL G f) (start r, ∅) σ := exists_spe max_lott hf max_closed (start_good hr)

/-- The Tullock function satisfies the assumptions for every positive exponent. -/
theorem tullock_reg {γ : ℝ} (h0 : 0 < γ) : Reg (tullock γ) :=
  ⟨fun x hx => Real.rpow_pos_of_pos hx γ, Real.zero_rpow h0.ne', (Real.continuous_rpow_const h0.le).continuousOn⟩

end SR06
