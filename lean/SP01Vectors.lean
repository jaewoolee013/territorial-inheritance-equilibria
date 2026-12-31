/- SP01Vectors: the payoff vectors of equilibria with memory in the game with one heir (`Model`), by backward induction.

`SR06A` has the same recursion for the game with labels and a lottery for the heir (`LModel`).  Here it is stated for `Model`, so that the two
games can be compared in `SP01Sure`.  `Att` is defined in `SR03W`.  `Opt`, `EqS` and the lemmas up to `EqS_sound` belong to the larger development
from which this package was cut and stand here as they stand there; `spe_eqS` is the converse, with the argument of `SR06ZI` for `Model`. -/
import SR03W

open Finset

namespace SR03

open SR01

variable {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c c₀ : Config V} {i j : V} {P : Finset V}

theorem run_good (hh : HeirOK M) : ∀ (l : List (Attack V)) (ω : List (Finset V)) (c : Config V), Good c → ValidPlan M i c l →
    Outc l ω → Good (run M i l ω c)
  | [], _, c, hc, _, _ => hc
  | _ :: _, [], _, _, _, h => h.elim
  | a :: l, W :: ω, c, hc, hv, ho => by
      have ho2 := ho.2
      simp only [run]
      split_ifs with e
      · rw [ite_eq_left e] at ho2
        subst e
        exact run_good hh l ω _ (hc.after hh hv.1 ho.1) hv.2.2 ho2
      · exact hc.after hh hv.1 ho.1

/-- The vectors that can follow when ruler `i` is picked: some plan gives `w`, and every other plan can be followed by
something that is not better for `i`. -/
def Opt (M : Model V) (K : Config V → Set (V → ℝ)) (C : Set (V → ℝ)) (i : V) (c : Config V) : Set (V → ℝ) :=
  {w | ∃ l, ValidPlan M i c l ∧ w ∈ Att M K C i l c ∧ ∀ l', ValidPlan M i c l' → ∃ w' ∈ Att M K C i l' c, w' i ≤ w i}

/-- Payoff vectors of subgame perfect equilibria from the state `(c, P)`, by backward induction. -/
def EqS (M : Model V) : Config V → Finset V → Set (V → ℝ)
  | c, P => {w | (c.active \ P = ∅ → w = c.res) ∧ (c.active \ P ≠ ∅ → ∃ u : V → V → ℝ,
      (∀ i : {i // i ∈ c.active \ P}, u i.1 ∈ Opt M (fun c' => {w | ∃ _ : c'.active.card < c.active.card, w ∈ EqS M c' ∅})
        (EqS M c (insert i.1 P)) i.1 c) ∧
      ∀ j, w j = (∑ i ∈ c.active \ P, u i j) / ((c.active \ P).card : ℝ))}
  termination_by c P => (c.active.card, (c.active \ P).card)
  decreasing_by
    · exact Prod.Lex.left _ _ (by assumption)
    · apply Prod.Lex.right
      apply card_lt_card
      rw [ssubset_iff_of_subset]
      · refine ⟨i.1, i.2, ?_⟩
        simp
      · intro x hx
        simp only [mem_sdiff, mem_insert, not_or] at hx ⊢
        exact ⟨hx.1, hx.2.2⟩

theorem Att_congr (hh : HeirOK M) {K K' : Config V → Set (V → ℝ)} {C : Set (V → ℝ)} {l : List (Attack V)}
    (hl : ValidPlan M i c l) (h : ∀ c', c'.active.card < c.active.card → K c' = K' c') : Att M K C i l c = Att M K' C i l c := by
  ext w
  unfold Att
  refine and_congr Iff.rfl (forall_congr' fun hne => exists_congr fun g => and_congr ?_ Iff.rfl)
  exact forall_congr' fun ω => forall_congr' fun ho => by rw [h _ ((run_card hh l ω c hl ho).2 hne)]

theorem Opt_congr (hh : HeirOK M) {K K' : Config V → Set (V → ℝ)} {C : Set (V → ℝ)}
    (h : ∀ c', c'.active.card < c.active.card → K c' = K' c') : Opt M K C i c = Opt M K' C i c := by
  ext w
  constructor
  · rintro ⟨l, h1, h2, h3⟩
    refine ⟨l, h1, (Att_congr hh h1 h) ▸ h2, fun l' h4 => ?_⟩
    obtain ⟨w', h5, h6⟩ := h3 l' h4
    exact ⟨w', (Att_congr hh h4 h) ▸ h5, h6⟩
  · rintro ⟨l, h1, h2, h3⟩
    refine ⟨l, h1, (Att_congr hh h1 h).symm ▸ h2, fun l' h4 => ?_⟩
    obtain ⟨w', h5, h6⟩ := h3 l' h4
    exact ⟨w', (Att_congr hh h4 h).symm ▸ h5, h6⟩

theorem EqS_done {w : V → ℝ} (h : c.active \ P = ∅) : w ∈ EqS M c P ↔ w = c.res := by
  rw [EqS]; simp [h]

theorem EqS_avg (hh : HeirOK M) {w : V → ℝ} (h : c.active \ P ≠ ∅) : w ∈ EqS M c P ↔ ∃ u : V → V → ℝ,
    (∀ i ∈ c.active, i ∉ P → u i ∈ Opt M (fun c' => EqS M c' ∅) (EqS M c (insert i P)) i c) ∧
      ∀ j, w j = (∑ i ∈ c.active \ P, u i j) / ((c.active \ P).card : ℝ) := by
  rw [EqS]
  have e : ∀ i, Opt M (fun c' => {w | ∃ _ : c'.active.card < c.active.card, w ∈ EqS M c' ∅}) (EqS M c (insert i P)) i c =
      Opt M (fun c' => EqS M c' ∅) (EqS M c (insert i P)) i c := fun i => Opt_congr hh fun c' hc' => by
    ext w; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hc', h⟩⟩
  constructor
  · rintro ⟨-, h2⟩
    obtain ⟨u, h3, h4⟩ := h2 h
    exact ⟨u, fun i hi hiP => e i ▸ h3 ⟨i, mem_sdiff.2 ⟨hi, hiP⟩⟩, h4⟩
  · rintro ⟨u, h3, h4⟩
    refine ⟨fun h' => absurd h' h, fun _ => ⟨u, fun i => ?_, h4⟩⟩
    have := h3 i.1 (mem_sdiff.1 i.2).1 (mem_sdiff.1 i.2).2
    exact (e i.1).symm ▸ this

/-- **The vectors are payoffs of equilibria**: every vector in `EqS M c P` is the payoff vector of a subgame perfect
equilibrium with memory of the game that starts at `(c, P)`. -/
theorem EqS_sound (hh : HeirOK M) (hf : ∀ x, 0 < x → 0 < M.f x) : ∀ c P, Good c → ∀ w ∈ EqS M c P,
    ∃ σ, IsSPE M (c, P) σ ∧ ∀ j, EH M (fun c => c.res j) c P σ = w j := by
  classical
  refine state_ind fun c P ih1 ih2 hc w hw => ?_
  by_cases hd : c.active \ P = ∅
  · have hw := (EqS_done hd).1 hw
    subst hw
    have no : ∀ i ∈ c.active, i ∉ P → False := fun i hi hiP => by
      have : i ∈ c.active \ P := mem_sdiff.2 ⟨hi, hiP⟩
      rw [hd] at this; exact absurd this (notMem_empty _)
    refine ⟨fun _ _ => [], ⟨fun h hL i hi hiP => trivial, ?_⟩, fun j => EH_done hd⟩
    rintro i τ - - (_ | ⟨e, h⟩) hL
    · show EH M _ c P _ ≤ EH M _ c P _
      rw [EH_done hd, EH_done hd]
    · exact (no _ hL.1.1 hL.1.2.1).elim
  · obtain ⟨u, hu, hw⟩ := (EqS_avg hh hd).1 hw
    -- continuations after every plan of every ruler
    have key : ∀ i ∈ c.active, i ∉ P → ∃ (L : List (Attack V)) (τ : List (Attack V) → List (Finset V) → HProfile V),
        ValidPlan M i c L ∧ (∀ l ω, OkE M (c, P) ⟨i, l, ω⟩ → IsSPE M (nxt M (c, P) ⟨i, l, ω⟩) (τ l ω)) ∧
        (∀ j, pickH M (fun c => c.res j) c P i L (τ L) = u i j) ∧
        ∀ l, ValidPlan M i c l → pickH M (fun c => c.res i) c P i l (τ l) ≤ u i i := by
      intro i hi hiP
      obtain ⟨L, h1, h2, h3⟩ := hu i hi hiP
      -- one plan and one vector
      have one : ∀ l, ValidPlan M i c l → ∀ v ∈ Att M (fun c' => EqS M c' ∅) (EqS M c (insert i P)) i l c,
          ∃ τ : List (Finset V) → HProfile V, (∀ ω, OkE M (c, P) ⟨i, l, ω⟩ → IsSPE M (nxt M (c, P) ⟨i, l, ω⟩) (τ ω)) ∧
            ∀ j, pickH M (fun c => c.res j) c P i l τ = v j := by
        rintro l hl v ⟨hv1, hv2⟩
        by_cases e : l = []
        · subst e
          obtain ⟨σ, hs1, hs2⟩ := ih2 i hi hiP hc v (hv1 rfl)
          refine ⟨fun _ => σ, fun ω _ => by rw [nxt_peace]; exact hs1, fun j => ?_⟩
          rw [pickH, ite_eq_left rfl]; exact hs2 j
        · obtain ⟨g, hg1, hg2⟩ := hv2 e
          have : ∀ ω, ∃ σ : HProfile V, Outc l ω → IsSPE M (run M i l ω c, ∅) σ ∧
              ∀ j, EH M (fun c => c.res j) (run M i l ω c) ∅ σ = g ω j := by
            intro ω
            by_cases ho : Outc l ω
            · obtain ⟨σ, h⟩ := ih1 _ ((run_card hh l ω c hl ho).2 e) ∅ (run_good hh l ω c hc hl ho) _ (hg1 ω ho)
              exact ⟨σ, fun _ => h⟩
            · exact ⟨fun _ _ => [], fun h => absurd h ho⟩
          choose τ hτ using this
          refine ⟨τ, fun ω ho => by rw [nxt_war _ _ e]; exact (hτ ω ho.2.2.2).1, fun j => ?_⟩
          rw [pickH, ite_eq_right e, hg2 j]
          exact execH_congr _ _ fun ω ho => (hτ ω ho).2 j
      obtain ⟨τ0, h4, h5⟩ := one L h1 _ h2
      have rest : ∀ l, ∃ τ : List (Finset V) → HProfile V, ValidPlan M i c l →
          (∀ ω, OkE M (c, P) ⟨i, l, ω⟩ → IsSPE M (nxt M (c, P) ⟨i, l, ω⟩) (τ ω)) ∧
            pickH M (fun c => c.res i) c P i l τ ≤ u i i := by
        intro l
        by_cases hl : ValidPlan M i c l
        · obtain ⟨v, hv1, hv2⟩ := h3 l hl
          obtain ⟨τ, h6, h7⟩ := one l hl v hv1
          exact ⟨τ, fun _ => ⟨h6, by rw [h7]; exact hv2⟩⟩
        · exact ⟨fun _ _ _ => [], fun h => absurd h hl⟩
      choose τ hτ using rest
      refine ⟨L, fun l => if l = L then τ0 else τ l, h1, fun l ω ho => ?_, fun j => ?_, fun l hl => ?_⟩
      · by_cases e : l = L
        · subst e; simp only [ite_true]; exact h4 ω ho
        · simp only [ite_eq_right e]; exact (hτ l ho.2.2.1).1 ω ho
      · simp only [ite_true]; exact h5 j
      · by_cases e : l = L
        · subst e; simp only [ite_true]; exact (h5 i).le
        · simp only [ite_eq_right e]; exact (hτ l hl).2
    have key' : ∀ i, ∃ (L : List (Attack V)) (τ : List (Attack V) → List (Finset V) → HProfile V), i ∈ c.active → i ∉ P →
        ValidPlan M i c L ∧ (∀ l ω, OkE M (c, P) ⟨i, l, ω⟩ → IsSPE M (nxt M (c, P) ⟨i, l, ω⟩) (τ l ω)) ∧
        (∀ j, pickH M (fun c => c.res j) c P i L (τ L) = u i j) ∧
        ∀ l, ValidPlan M i c l → pickH M (fun c => c.res i) c P i l (τ l) ≤ u i i := by
      intro i
      by_cases h : i ∈ c.active ∧ i ∉ P
      · obtain ⟨L, τ, h'⟩ := key i h.1 h.2
        exact ⟨L, τ, fun _ _ => h'⟩
      · exact ⟨[], fun _ _ _ _ => [], fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
    choose L τ hL using key'
    let σ : HProfile V := fun h j => match h with
      | [] => L j
      | e :: h => τ e.who e.plan e.won h j
    have sh : ∀ i l ω, shift ⟨i, l, ω⟩ σ = τ i l ω := fun i l ω => rfl
    have hv : ∀ i ∈ c.active, i ∉ P → ValidPlan M i c (σ [] i) := fun i hi hiP => (hL i hi hiP).1
    refine ⟨σ, IsSPE.glue hh hf hc hv (fun e he => ?_) (fun i hi hiP l hl => ?_), fun j => ?_⟩
    · exact (hL e.who he.1 he.2.1).2.1 e.plan e.won he
    · simp only [sh]
      show _ ≤ pickH M (fun c => c.res i) c P i (L i) (τ i (L i))
      rw [(hL i hi hiP).2.2.1 i]
      exact (hL i hi hiP).2.2.2 l hl
    · rw [EH_avg hh hv hd, hw j]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      obtain ⟨hi, hiP⟩ := mem_sdiff.1 hi
      simp only [sh]
      exact (hL i hi hiP).2.2.1 j

/-! ### The converse (the argument of `SR06ZI`, for one heir) -/

section
variable {σ : HProfile V}

/-- The profile that changes only after the event `e`. -/
theorem IsSPE.next {z : Config V × Finset V} (H : IsSPE M z σ) {e : Event V} (he : OkE M z e) : IsSPE M (nxt M z e) (shift e σ) := by
  classical
  refine ⟨H.feasible.shift he, fun i τ ft ha h hL => ?_⟩
  let τ' : HProfile V := fun g j => match g with
    | [] => σ [] j
    | e' :: g' => if e' = e then τ g' j else σ (e' :: g') j
  have e1 : shift e τ' = τ := by funext g j; simp [shift, τ']
  have e2 : ∀ e', e' ≠ e → shift e' τ' = shift e' σ := fun e' hh => by funext g j; simp [shift, τ', hh]
  have fe : FeasH M z τ' := by
    rintro (_ | ⟨e', g⟩) hg j hj hjP
    · exact H.feasible [] trivial j hj hjP
    · by_cases hh : e' = e
      · subst hh
        have : τ' (e' :: g) = τ g := by funext j; simp [τ']
        rw [this]; exact ft g hg.2 j hj hjP
      · have : τ' (e' :: g) = σ (e' :: g) := by funext j; simp [τ', hh]
        rw [this]; exact H.feasible _ hg j hj hjP
  have ag : ∀ g j, j ≠ i → τ' g j = σ g j := by
    rintro (_ | ⟨e', g⟩) j hj
    · rfl
    · by_cases hh : e' = e
      · subst hh
        have : τ' (e' :: g) j = τ g j := by simp [τ']
        rw [this, ha g j hj]; rfl
      · simp [τ', hh]
  have := H.opt i τ' fe ag (e :: h) ⟨he, hL⟩
  have s1 : shifts (e :: h) τ' = shifts h τ := by rw [← e1]; rfl
  rw [s1] at this
  exact this

/-- **Payoffs of equilibria with memory satisfy the recursion.** -/
theorem spe_eqS (hh : HeirOK M) : ∀ c P, Good c → ∀ σ, IsSPE M (c, P) σ → (fun j => EH M (fun c => c.res j) c P σ) ∈ EqS M c P := by
  classical
  refine state_ind fun c P ih1 ih2 hc σ H => ?_
  by_cases hd : c.active \ P = ∅
  · rw [EqS_done hd]; funext j; exact EH_done hd
  have fe : ∀ i ∈ c.active, i ∉ P → ValidPlan M i c (σ [] i) := fun i hi hiP => H.feasible [] trivial i hi hiP
  have hcard : (0:ℝ) < ((c.active \ P).card : ℝ) := by exact_mod_cast card_pos.2 (ne_empty_iff_nonempty.1 hd)
  let A : V → List (Attack V) → V → ℝ := fun i l j => pickH M (fun c => c.res j) c P i l (fun ω => shift ⟨i, l, ω⟩ σ)
  have att : ∀ i ∈ c.active, i ∉ P → ∀ l, ValidPlan M i c l → A i l ∈ Att M (fun c' => EqS M c' ∅) (EqS M c (insert i P)) i l c := by
    intro i hi hiP l hl
    refine ⟨?_, fun hne => ?_⟩
    · rintro rfl
      have ok : OkE M (c, P) ⟨i, [], []⟩ := ⟨hi, hiP, trivial, rfl⟩
      have := H.next ok
      rw [nxt_peace] at this
      have := ih2 i hi hiP hc _ this
      have e : A i [] = fun j => EH M (fun c => c.res j) c (insert i P) (shift ⟨i, [], []⟩ σ) := by
        funext j; show pickH M _ c P i [] _ = _; rw [pickH, ite_eq_left rfl]
      rw [e]; exact this
    · refine ⟨fun ω j => EH M (fun c => c.res j) (run M i l ω c) ∅ (shift ⟨i, l, ω⟩ σ), fun ω ho => ?_, fun j => ?_⟩
      · have ok : OkE M (c, P) ⟨i, l, ω⟩ := ⟨hi, hiP, hl, ho⟩
        have := H.next ok
        rw [nxt_war _ _ hne] at this
        exact ih1 _ ((run_card hh l ω c hl ho).2 hne) ∅ (run_good hh l ω c hc hl ho) _ this
      · show pickH M _ c P i l _ = _
        rw [pickH, ite_eq_right hne]
  rw [EqS_avg hh hd]
  refine ⟨fun i => A i (σ [] i), fun i hi hiP => ⟨_, fe i hi hiP, att i hi hiP _ (fe i hi hiP), fun l hl => ⟨A i l, att i hi hiP l hl, ?_⟩⟩, fun j => EH_avg hh fe hd⟩
  -- one deviation at the start
  let τ : HProfile V := fun h' j => if h' = [] ∧ j = i then l else σ h' j
  have ft : FeasH M (c, P) τ := by
    intro h' hL' j hj hjP
    by_cases e : h' = [] ∧ j = i
    · obtain ⟨rfl, rfl⟩ := e
      have : τ [] j = l := by simp [τ]
      rw [this]; exact hl
    · have : τ h' j = σ h' j := by simp only [τ, e, ite_false]
      rw [this]; exact H.feasible h' hL' j hj hjP
  have ha : ∀ h' j, j ≠ i → τ h' j = σ h' j := fun h' j hj => by simp [τ, hj]
  have opt := H.opt i τ ft ha [] trivial
  have t0 : ∀ j, τ [] j = if j = i then l else σ [] j := fun j => by simp [τ]
  have ft' : ∀ j ∈ c.active, j ∉ P → ValidPlan M j c (τ [] j) := fun j hj hjP => ft [] trivial j hj hjP
  have later : ∀ e, shift e τ = shift e σ := by
    intro e; funext g j; simp [shift, τ]
  change EH M (fun c => c.res i) c P τ ≤ EH M (fun c => c.res i) c P σ at opt
  rw [EH_avg hh ft' hd, EH_avg hh fe hd, div_le_div_iff_of_pos_right hcard] at opt
  simp only [later] at opt
  rw [← add_sum_erase _ _ (mem_sdiff.2 ⟨hi, hiP⟩), ← add_sum_erase _ _ (mem_sdiff.2 ⟨hi, hiP⟩)] at opt
  have rest : ∑ j ∈ (c.active \ P).erase i, pickH M (fun c => c.res i) c P j (τ [] j) (fun ω => shift ⟨j, τ [] j, ω⟩ σ) =
      ∑ j ∈ (c.active \ P).erase i, pickH M (fun c => c.res i) c P j (σ [] j) (fun ω => shift ⟨j, σ [] j, ω⟩ σ) := by
    refine sum_congr rfl fun j hj => ?_
    rw [t0, ite_eq_right (mem_erase.1 hj).1]
  rw [rest, t0, ite_eq_left rfl] at opt
  show pickH M _ c P i l _ ≤ pickH M _ c P i _ _
  linarith

end

end SR03
