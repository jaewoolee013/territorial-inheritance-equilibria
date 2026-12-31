/- SR03Y: limits of attacks and of plans. -/
import SR03X
import SR01Line
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sequences

open Finset Filter Topology

namespace SR03

open SR01

variable {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c c₀ : Config V} {i j : V} {P W : Finset V} {a : Attack V}

theorem subseq_box {ι : Type} [Fintype ι] {x : ℕ → ι → ℝ} {B : ℝ} (h : ∀ n i, 0 ≤ x n i ∧ x n i ≤ B) :
    ∃ (y : ι → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ i, Tendsto (fun n => x (φ n) i) atTop (𝓝 (y i)) := by
  have hc : IsCompact (Set.pi Set.univ fun _ : ι => Set.Icc (0:ℝ) B) := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨y, -, φ, hφ, hy⟩ := hc.tendsto_subseq (x := x) fun n i _ => ⟨(h n i).1, (h n i).2⟩
  exact ⟨y, φ, hφ, fun i => (tendsto_pi_nhds.1 hy) i⟩

def sumR (c : Config V) : ℝ := ∑ j, c.res j

theorem good_nonneg (hc : Good c) (j : V) : 0 ≤ c.res j := by
  by_cases h : j ∈ c.active
  · exact (hc.pos j h).le
  · exact (hc.zero j h).ge

theorem good_le_sumR (hc : Good c) (j : V) : c.res j ≤ sumR c :=
  single_le_sum (f := c.res) (fun k _ => good_nonneg hc k) (mem_univ j)

/-! ### One attack in the limit -/

/-- The limit of attacks with targets `S` and stakes that converge to `x`: fronts whose stake vanishes are dropped. -/
noncomputable def limA (S : Finset V) (x : V → ℝ) : Attack V := ⟨S.filter fun j => 0 < x j, x⟩

variable {C : ℕ → Config V} {A : ℕ → Attack V} {S : Finset V} {x : V → ℝ}

end SR03
