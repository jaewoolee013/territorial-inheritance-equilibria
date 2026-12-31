/- SR06ZI: equilibria with memory of the model with lotteries have payoff vectors in `EqS`; histories that lead to a given state; the fork of five blocks. -/
import SR06ZH
import SR06W

open Finset Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SR06

open Real SR01 SR03 SR04 SR05

section
variable {V : Type} [Fintype V] [DecidableEq V] {L : LModel V} {c c₀ : Config V} {P : Finset V} {i j h : V} {σ : HP V}

omit [Fintype V] in
theorem curL_append (h g : List (EvR V)) (z : Config V × Finset V) : cur z (h ++ g) = cur (cur z h) g := by
  induction h generalizing z with
  | nil => rfl
  | cons e h ih => exact ih _

theorem legalL_append (h g : List (EvR V)) (z : Config V × Finset V) : Legal L z (h ++ g) ↔ Legal L z h ∧ Legal L (cur z h) g := by
  induction h generalizing z with
  | nil => simp [Legal, cur]
  | cons e h ih => simp only [List.cons_append, Legal, cur, ih, and_assoc]

/-- The profile that changes only after the event `e`. -/
theorem IsSPE.next {z : Config V × Finset V} (H : IsSPE L z σ) {e : EvR V} (he : OkE L z e) : IsSPE L (nxt z e) (shift e σ) := by
  classical
  refine ⟨H.feasible.shift he, fun i τ ft ha h hL => ?_⟩
  let τ' : HP V := fun g j => match g with
    | [] => σ [] j
    | e' :: g' => if e' = e then τ g' j else σ (e' :: g') j
  have e1 : shift e τ' = τ := by funext g j; simp [shift, τ']
  have e2 : ∀ e', e' ≠ e → shift e' τ' = shift e' σ := fun e' hh => by funext g j; simp [shift, τ', hh]
  have fe : FeasH L z τ' := by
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

theorem IsSPE.after {z : Config V × Finset V} : ∀ (h : List (EvR V)) {z : Config V × Finset V} {σ : HP V}, IsSPE L z σ → Legal L z h → IsSPE L (cur z h) (shifts h σ)
  | [], _, _, H, _ => H
  | e :: h, z, σ, H, hL => IsSPE.after (z := z) h (H.next hL.1) hL.2

/-- **Payoffs of equilibria with memory satisfy the recursion.** -/
theorem spe_eqS (hh : Lott L) (hf : ∀ x, 0 < x → 0 < L.f x) : ∀ c P, Good c → ∀ σ, IsSPE L (c, P) σ → (fun j => EH L (fun c => c.res j) c P σ) ∈ EqS L c P := by
  classical
  refine state_ind fun c P ih1 ih2 hc σ H => ?_
  by_cases hd : c.active \ P = ∅
  · rw [EqS_done hd]; funext j; exact EH_done hd
  have fe : ∀ i ∈ c.active, i ∉ P → VP L i c (σ [] i) := fun i hi hiP => H.feasible [] trivial i hi hiP
  have hcard : (0:ℝ) < ((c.active \ P).card : ℝ) := by exact_mod_cast card_pos.2 (ne_empty_iff_nonempty.1 hd)
  let A : V → List (Act V) → V → ℝ := fun i l j => pickH L (fun c => c.res j) c P i l (fun ω => shift ⟨i, l, ω⟩ σ)
  have att : ∀ i ∈ c.active, i ∉ P → ∀ l, VP L i c l → A i l ∈ Att L (fun c' => EqS L c' ∅) (EqS L c (insert i P)) i l c := by
    intro i hi hiP l hl
    refine ⟨?_, fun hne => ?_⟩
    · rintro rfl
      have ok : OkE L (c, P) ⟨i, [], []⟩ := ⟨hi, hiP, trivial, rfl⟩
      have := H.next ok
      rw [nxt_peace] at this
      have := ih2 i hi hiP hc _ this
      have e : A i [] = fun j => EH L (fun c => c.res j) c (insert i P) (shift ⟨i, [], []⟩ σ) := by
        funext j; show pickH L _ c P i [] _ = _; rw [pickH, ite_eq_left rfl]
      rw [e]; exact this
    · refine ⟨fun ω j => EH L (fun c => c.res j) (run i l ω c) ∅ (shift ⟨i, l, ω⟩ σ), fun ω ho => ?_, fun j => ?_⟩
      · have ok : OkE L (c, P) ⟨i, l, ω⟩ := ⟨hi, hiP, hl, ho⟩
        have := H.next ok
        rw [nxt_war _ _ hne] at this
        exact ih1 _ ((run_card l ω c hl ho).2 hne) ∅ (run_good l ω c hc hl ho) _ this
      · show pickH L _ c P i l _ = _
        rw [pickH, ite_eq_right hne]
  rw [EqS_avg hd]
  refine ⟨fun i => A i (σ [] i), fun i hi hiP => ⟨_, fe i hi hiP, att i hi hiP _ (fe i hi hiP), fun l hl => ⟨A i l, att i hi hiP l hl, ?_⟩⟩, fun j => EH_avg fe hd⟩
  -- one deviation at the start
  let τ : HP V := fun h' j => if h' = [] ∧ j = i then l else σ h' j
  have ft : FeasH L (c, P) τ := by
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
  have ft' : ∀ j ∈ c.active, j ∉ P → VP L j c (τ [] j) := fun j hj hjP => ft [] trivial j hj hjP
  have later : ∀ e, shift e τ = shift e σ := by
    intro e; funext g j; simp [shift, τ]
  change EH L (fun c => c.res i) c P τ ≤ EH L (fun c => c.res i) c P σ at opt
  rw [EH_avg ft' hd, EH_avg fe hd, div_le_div_iff_of_pos_right hcard] at opt
  simp only [later] at opt
  rw [← add_sum_erase _ _ (mem_sdiff.2 ⟨hi, hiP⟩), ← add_sum_erase _ _ (mem_sdiff.2 ⟨hi, hiP⟩)] at opt
  have rest : ∑ j ∈ (c.active \ P).erase i, pickH L (fun c => c.res i) c P j (τ [] j) (fun ω => shift ⟨j, τ [] j, ω⟩ σ) =
      ∑ j ∈ (c.active \ P).erase i, pickH L (fun c => c.res i) c P j (σ [] j) (fun ω => shift ⟨j, σ [] j, ω⟩ σ) := by
    refine sum_congr rfl fun j hj => ?_
    rw [t0, ite_eq_right (mem_erase.1 hj).1]
  rw [rest, t0, ite_eq_left rfl] at opt
  show pickH L _ c P i l _ ≤ pickH L _ c P i _ _
  linarith

/-- What the old model with a fixed heir can reach, the model with the lottery can reach. -/
theorem reach_legalL (R : Rule L) (h : V) (H : Reach (L.at h) c₀ c) : ∃ g, Legal L (c₀, ∅) g ∧ cur (c₀, ∅) g = (c, ∅) := by
  induction H with
  | refl => exact ⟨[], trivial, rfl⟩
  | @step c i a W _ ha _ hW ih =>
    obtain ⟨g, hL, hc⟩ := ih
    obtain ⟨t, ht⟩ := R.tag c i a ha
    have hn : a.targets.Nonempty := ha.nonempty
    let o : Out V := (W, if W = ∅ then (L.at h).heir c i a else i)
    have ho : o ∈ outs i a := by
      refine mem_outs.2 ⟨hW, ?_⟩
      show if W = ∅ then _ else _
      split_ifs with e
      · show (if W = ∅ then (L.at h).heir c i a else i) ∈ _
        rw [ite_eq_left e]; exact at_heir h c i a hn
      · show (if W = ∅ then (L.at h).heir c i a else i) = _
        rw [ite_eq_right e]
    have ea : aft c i a o = SR01.after (L.at h) c i a W := by
      refine Config.ext (funext fun v => ?_) rfl
      show (if c.owner v ∈ W then i else if W = ∅ ∧ c.owner v = i then (if W = ∅ then (L.at h).heir c i a else i) else c.owner v) =
        (if c.owner v ∈ W then i else if W = ∅ ∧ c.owner v = i then (L.at h).heir c i a else c.owner v)
      by_cases e : W = ∅ <;> simp [e]
    refine ⟨g ++ [⟨i, [(a, t)], [o]⟩], (legalL_append _ _ _).2 ⟨hL, ?_⟩, ?_⟩
    · rw [hc]
      refine ⟨⟨ha.active, by simp, ⟨ha, ht, trivial⟩, ho, ?_⟩, trivial⟩
      split_ifs <;> rfl
    · rw [curL_append, hc]
      show nxt (c, ∅) ⟨i, [(a, t)], [o]⟩ = _
      rw [nxt_war _ _ (by simp), ← ea]
      by_cases e : o = full i a <;> simp [run, e]

theorem peace_legalL (c : Config V) (P : Finset V) (hP : P ⊆ c.active) : ∃ h, Legal L (c, ∅) h ∧ cur (c, ∅) h = (c, P) := by
  induction P using Finset.induction_on with
  | empty => exact ⟨[], trivial, rfl⟩
  | @insert i P hi ih =>
    obtain ⟨h, hL, hc⟩ := ih ((subset_insert _ _).trans hP)
    refine ⟨h ++ [⟨i, [], []⟩], (legalL_append _ _ _).2 ⟨hL, ?_⟩, ?_⟩
    · rw [hc]; exact ⟨⟨hP (mem_insert_self _ _), hi, trivial, rfl⟩, trivial⟩
    · rw [curL_append, hc]; exact nxt_peace (c, P) i []

end

variable {γ : ℝ} {n : ℕ} {G : SimpleGraph (Fin n)} {e : Fin 5 → Fin n} {q : Fin n → Fin 5}

/-- **No equilibrium with memory** if a state is reached in which the blocks have the armies `x` and no equilibrium payoffs exist. -/
theorem none_of_reachL (B : Blocks e q) (hq : Fork5 (quo G q)) {L : LModel (Fin n)} (R : Rule L) (hf : ∀ x, 0 < x → 0 < L.f x)
    (hG : L.G = G) {x : P5} (N5 : ∀ {c : Config (Fin n)}, Good c → Five (L.at (e 0)) c (e 0) (e 1) (e 4) (e 2) (e 3) x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 → EqS L c {e 1, e 4, e 2, e 3} = ∅)
    {r : Fin n → ℝ} (hr : ∀ v, 0 < r v) (hre : Reach (L.at (e 0)) (start r) (up e q (start (vec x)))) : ¬ ∃ σ, IsSPE L (start r, ∅) σ := by
  subst hG
  rintro ⟨σ, hs⟩
  have g0 := Good.start hr
  have g1 : Good (up e q (start (vec x))) := hre.good (at_heir _) g0
  have five : Five (L.at (e 0)) (up e q (start (vec x))) (e 0) (e 1) (e 4) (e 2) (e 3) x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := five_gen B hq x
  have sub : ({e 1, e 4, e 2, e 3} : Finset (Fin n)) ⊆ (up e q (start (vec x))).active := by
    rw [five.act]; exact subset_insert _ _
  obtain ⟨h1, a1, a2⟩ := reach_legalL R (e 0) hre
  obtain ⟨h2, b1, b2⟩ := peace_legalL (L := L) _ _ sub
  have H := IsSPE.after (z := (start r, ∅)) (h1 ++ h2) hs ((legalL_append _ _ _).2 ⟨a1, by rw [a2]; exact b1⟩)
  rw [curL_append, a2, b2] at H
  have := spe_eqS R.lott hf _ _ g1 _ H
  rw [N5 g1 five] at this
  exact this

/-- **No equilibrium with memory** when the blocks have the armies `x` and the state of the blocks has no equilibrium payoffs. -/
theorem none_of_fiveL (B : Blocks e q) (hc : ∀ u, (G.induce {v | q v = u}).Preconnected) (hq : Fork5 (quo G q)) {L : LModel (Fin n)} (R : Rule L) (hf : ∀ x, 0 < x → 0 < L.f x)
    (hG : L.G = G) {x : P5} (N5 : ∀ {c : Config (Fin n)}, Good c → Five (L.at (e 0)) c (e 0) (e 1) (e 4) (e 2) (e 3) x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 → EqS L c {e 1, e 4, e 2, e 3} = ∅)
    {r : Fin n → ℝ} (hr : ∀ v, 0 < r v) (hb : bsum q r = vec x) : ¬ ∃ σ, IsSPE L (start r, ∅) σ := by
  subst hG
  have hre := reach_blocks (M := L.at (e 0)) B (fun _ _ _ => trivial) hc hr
  rw [hb] at hre
  exact none_of_reachL B hq R hf rfl N5 hr hre

end SR06
