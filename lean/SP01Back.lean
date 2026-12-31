/- SP01Back: the other direction, from the game with one heir to the game with labels.

In the game with labels a total defeat has an outcome for every attacked ruler as heir, also when his probability is zero, and strategies are
defined after such an outcome.  An equilibrium with memory therefore needs an equilibrium after it as well.  If every state with fewer active
rulers has one, both games have the same payoff vectors.  By C07 this is so up to five active rulers.  From six rulers on a state with an heir of
probability zero may have no equilibrium, and nothing is claimed. -/
import SP01Sure
import SR06F

open Finset

namespace SP01

open SR01 SR06

variable {V : Type} [Fintype V] [DecidableEq V] {L : LModel V} {M : Model V} {c c₀ : Config V} {i : V} {P : Finset V}

/-- The fronts won can be read off an outcome with labels. -/
theorem mk_fst : ∀ {k : List (Attack V)} {c : Config V} {ω : List (Finset V)}, SR03.Outc k ω → (mk M i c k ω).map Prod.fst = ω
  | [], _, ω, h => by
      have h : ω = [] := h
      subst h; rfl
  | a :: k, c, [], h => h.elim
  | a :: k, c, W :: ω, h => by
      show W :: (mk M i (after M c i a W) k ω).map Prod.fst = W :: ω
      by_cases e : W = a.targets
      · have h2 := h.2
        rw [ite_eq_left e] at h2
        rw [mk_fst h2]
      · have h2 := h.2
        rw [ite_eq_right e] at h2
        subst h2
        cases k <;> rfl

/-- One plan: a vector of the game with one heir is a vector of the game with labels if the states after heirs with probability zero have
vectors at all. -/
theorem att_back (H : Sure L M) (hc : Good c) {l : List (Act V)} {k : List (Attack V)} (hl : VP L i c l) (hk : ValidPlan M i c k) (h : Off L M i c l k)
    {K K' : Config V → Set (V → ℝ)} {C C' : Set (V → ℝ)} (hK : ∀ c', Good c' → c'.active.card < c.active.card → K' c' ⊆ K c' ∧ (K c').Nonempty) (hC : C' ⊆ C) :
    SR03.Att M K' C' i k c ⊆ Att L K C i l c := by
  classical
  rintro w ⟨h1, h2⟩
  refine ⟨fun e => hC (h1 (h.nil.1 e)), fun e => ?_⟩
  obtain ⟨g, g1, g2⟩ := h2 fun e' => e (h.nil.2 e')
  have low : ∀ ω, Outc i l ω → Good (run i l ω c) ∧ (run i l ω c).active.card < c.active.card := fun ω ho =>
    ⟨run_good l ω c hc hl ho, (run_card l ω c hl ho).2 e⟩
  let g' : List (Out V) → V → ℝ := fun ω => if h : SR03.Outc k (ω.map Prod.fst) ∧ mk M i c k (ω.map Prod.fst) = ω then g (ω.map Prod.fst)
    else if h' : (K (run i l ω c)).Nonempty then h'.some else 0
  refine ⟨g', fun ω ho => ?_, fun j => ?_⟩
  · obtain ⟨n1, n2⟩ := low ω ho
    show (if h : _ then _ else _) ∈ _
    split_ifs with e1 e2
    · have := g1 _ e1.1
      rw [← off_run H hc hk h _ e1.1, e1.2] at this
      exact (hK _ n1 n2).1 this
    · exact e2.some_mem
    · exact absurd (hK _ n1 n2).2 e2
  · rw [g2 j, off_exec H hc hk h]
    refine SR03.execH_congr _ _ fun ω ho => ?_
    have e1 := mk_fst (M := M) (i := i) (c := c) ho
    show _ = (if h : _ then _ else _ : V → ℝ) j
    rw [dite_eq_left (by rw [e1]; exact ⟨ho, rfl⟩), e1]

/-- **If every state with fewer active rulers has an equilibrium in the game with labels, the two games have the same payoff vectors.** -/
theorem eqS_back (H : Sure L M) (hh : HeirOK M) : ∀ c P, Good c → (∀ c', Good c' → c'.active.card < c.active.card → (EqS L c' ∅).Nonempty) →
    SR03.EqS M c P ⊆ EqS L c P := by
  refine state_ind fun c P ih1 ih2 hc ne w hw => ?_
  by_cases hd : c.active \ P = ∅
  · exact (EqS_done hd).2 ((SR03.EqS_done hd).1 hw)
  · obtain ⟨u, h1, h2⟩ := (SR03.EqS_avg hh hd).1 hw
    refine (EqS_avg hd).2 ⟨u, fun i hi hiP => ?_, h2⟩
    obtain ⟨k, g1, g2, g3⟩ := h1 i hi hiP
    have sub : ∀ {l k}, VP L i c l → ValidPlan M i c k → Off L M i c l k →
        SR03.Att M (fun c' => SR03.EqS M c' ∅) (SR03.EqS M c (insert i P)) i k c ⊆ Att L (fun c' => EqS L c' ∅) (EqS L c (insert i P)) i l c := fun hl hk h =>
      att_back H hc hl hk h (fun c' g h => ⟨ih1 c' h ∅ g fun c'' g' h' => ne c'' g' (h'.trans h), ne c' g h⟩) (ih2 i hi hiP hc ne)
    obtain ⟨l, e1, e2⟩ := off_up H k c hc g1
    refine ⟨l, e1, sub e1 g1 e2 g2, fun l' hl' => ?_⟩
    obtain ⟨e3, e4⟩ := off_down H l' c hc hl'
    obtain ⟨w', g4, g5⟩ := g3 _ e3
    exact ⟨w', sub hl' e3 e4 g4, g5⟩

/-- **Existence carries over in both directions** under the same condition. -/
theorem spe_sure_iff (H : Sure L M) (hh : HeirOK M) (hL : Lott L) (hf : ∀ x, 0 < x → 0 < M.f x) (hc : Good c)
    (ne : ∀ c', Good c' → c'.active.card < c.active.card → (EqS L c' ∅).Nonempty) : (∃ σ, IsSPE L (c, P) σ) ↔ ∃ σ, SR03.IsSPE M (c, P) σ := by
  refine ⟨spe_sure H hh hL hf hc, fun h => ?_⟩
  obtain ⟨σ, hσ⟩ := h
  have hf' : ∀ x, 0 < x → 0 < L.f x := by rw [H.f]; exact hf
  obtain ⟨τ, h, -⟩ := EqS_sound hL hf' c P hc _ (eqS_back H hh c P hc ne (SR03.spe_eqS hh c P hc σ hσ))
  exact ⟨τ, h⟩

end SP01
