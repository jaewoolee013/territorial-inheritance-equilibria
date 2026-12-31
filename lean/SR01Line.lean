/- SR01Line: expected values are additive; the common hypotheses `Nice` on a game. -/
import SR01Asym

open Finset

namespace SR01

variable {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c c₀ : Config V} {i j k : V}
  {a : Attack V} {W : Finset V}

/-! ### Subgames and additivity -/

omit [Fintype V] in
theorem exec_add (F F' : Config V → ℝ) :
    ∀ (l : List (Attack V)) (c : Config V),
      exec M (fun c => F c + F' c) i l c = exec M F i l c + exec M F' i l c
  | [], _ => rfl
  | a :: l, c => by
      simp only [exec]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun W _ => ?_
      split_ifs with h1
      · rw [exec_add F F' l]; ring
      · ring

theorem E_add (hh : HeirOK M) {s : Profile V} (hs : Feasible M c₀ s) (φ ψ : Config V → ℝ) :
    ∀ c P, Reach M c₀ c →
      E M s (fun c => φ c + ψ c) c P = E M s φ c P + E M s ψ c P := by
  refine state_ind fun c P ih1 ih2 hr => ?_
  rcases sdiff_eq_empty_or c P with h | h
  · rw [E_done h, E_done h, E_done h]
  · have h' : c.active \ P ≠ ∅ := by intro e; rw [e] at h; simp at h
    rw [E_avg hh (fun i hi hiP => hs c hr P i hi hiP) h',
      E_avg hh (fun i hi hiP => hs c hr P i hi hiP) h',
      E_avg hh (fun i hi hiP => hs c hr P i hi hiP) h', ← add_div, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨hj1, hj2⟩ := mem_sdiff.1 hj
    unfold pick
    split_ifs with hn
    · exact ih2 j hj1 hj2 hr
    · rw [← exec_add]
      exact exec_congr_reach hh (N := c.active.card) (fun c' hr' hlt => ih1 c' hlt ∅ hr') _ c hr
        (hs c hr P j hj1 hj2) le_rfl (Or.inl hn)

theorem total_reach (hr : Reach M c₀ c) : total c = total c₀ := by
  induction hr with
  | refl => rfl
  | step _ hv _ hW ih => rw [← ih]; exact total_after hv hW

theorem E_const (hh : HeirOK M) (hf : ∀ x, 0 < x → 0 < M.f x) (h0 : Good c₀) {s : Profile V}
    (hs : Feasible M c₀ s) {φ : Config V → ℝ} {K : ℝ} (hφ : ∀ c, Reach M c₀ c → φ c = K) (c : Config V)
    (P : Finset V) (hr : Reach M c₀ c) : E M s φ c P = K := by
  refine le_antisymm (E_le hh hf h0 hs (fun c h => (hφ c h).le) c P hr) ?_
  have h1 := E_one_sub hh hf h0 hs (φ := φ) c P hr
  have h2 := E_le hh hf h0 hs (φ := fun c => 1 - φ c) (K := 1 - K)
    (fun c h => by rw [hφ c h]) c P hr
  linarith

/-! ### Standing assumptions -/

/-- Standing assumptions on the model used below. -/
structure Nice (M : Model V) : Prop where
  heir : HeirOK M
  conn : M.G.Connected
  poor : PoorRewarding M.f
  zero : M.f 0 = 0
  all : ∀ c i a, M.allow c i a

variable {s : Profile V} {x m y : V}

end SR01
