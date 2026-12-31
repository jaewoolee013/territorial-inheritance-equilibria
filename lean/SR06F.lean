/- SR06F: with at most four rulers an equilibrium with memory exists for every rule for the heir. -/
import SR06E
import SR02Exist4

open Finset Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SR06

open SR01
open SR03 (sumR good_nonneg good_le_sumR limA)

variable {V : Type} [Fintype V] [DecidableEq V] {L L' : LModel V} {c c' c₀ : Config V} {i j h t x y : V} {P W : Finset V} {a : Attack V} {o o' : Out V}

/-- From four rulers on: the same attack brings the attacker the same, whoever inherits after a total defeat. -/
theorem phi_four (B : Both L L') (hc : Good c) (h4 : c.active.card ≤ 4) (ne : ∀ x, Good x → x.active.card ≤ 3 → (EqS L x ∅).Nonempty)
    {l l' : List (Act V)} (hl : l ≠ []) (e : l'.map Prod.fst = l.map Prod.fst) (hv : VP L i c l) (hv' : VP L' i c l') {w' : V → ℝ}
    (hw : w' ∈ Phi L' (fun c => EqS L' c ∅) i l' c) : ∃ w ∈ Phi L (fun c => EqS L c ∅) i l c, w i = w' i := by
  obtain ⟨⟨a, t⟩, l, rfl⟩ := List.exists_cons_of_ne_nil hl
  obtain ⟨⟨a', t'⟩, l', rfl⟩ : ∃ b l2, l' = b :: l2 := by
    cases l' with
    | nil => simp at e
    | cons b l2 => exact ⟨b, l2, rfl⟩
  simp only [List.map_cons, List.cons.injEq] at e
  obtain ⟨rfl, e⟩ := e
  obtain ⟨v', h1, h2, h3⟩ := hw
  have lt : ∀ o ∈ outs i a', (aft c i a' o).active.card ≤ 3 := fun o ho => by
    have h9 : (aft c i a' o).active.card < c.active.card := card_aft_lt hv.1 ho
    omega
  have gd : ∀ o ∈ outs i a', Good (aft c i a' o) := fun o ho => good_aft hc hv.1 ho
  have fm := full_mem (i := i) hv.1.nonempty
  have S := B.symm
  have hG : L'.G = L.G := B.g.symm
  have : ∀ o : Out V, ∃ u : V → ℝ, (o ∈ outs i a' → o.1 = ∅ → u ∈ EqS L (aft c i a' o) ∅) := fun o => by
    by_cases ho : o ∈ outs i a'
    · obtain ⟨u, hu⟩ := ne _ (gd o ho) (lt o ho); exact ⟨u, fun _ _ => hu⟩
    · exact ⟨0, fun h => absurd h ho⟩
  choose u hu using this
  let v : Out V → V → ℝ := fun o => if o.1 = ∅ then u o else v' o
  refine ⟨fun j => ∑ o ∈ outs i a', pro L c i (a', t) o * v o j, ⟨v, fun o ho ne => ?_, ?_, fun j => rfl⟩, ?_⟩
  · by_cases e0 : o.1 = ∅
    · simp only [v, e0, ite_true]; exact hu o ho e0
    · simp only [v, e0, ite_false]
      exact eqS_same S _ _ (lt o ho) (gd o ho) _ Sim.rfl' _ (h1 o ho ne)
  · have : (full i a').1 ≠ ∅ := hv.1.nonempty.ne_empty
    simp only [v, this, ite_false]
    by_cases el : l' = []
    · subst el
      have : l = [] := by simpa using e.symm
      subst this; exact eqS_same S _ _ (lt _ fm) (gd _ fm) _ Sim.rfl' _ h2
    · exact phi_same S le_rfl (fun x x' g lt s => eqS_same S _ _ (by omega) g _ s) l' l _ _ e.symm (lt _ fm) (fun h => absurd h el) (gd _ fm) Sim.rfl' hv'.2.2
        hv.2.2 _ h2
  · show ∑ o ∈ outs i a', pro L c i (a', t) o * v o i = w' i
    rw [h3 i]
    refine sum_congr rfl fun o ho => ?_
    by_cases e0 : o.1 = ∅
    · have ni : i ∉ (aft c i a' o).active := by rw [act_aft hv.1 ho, ite_eq_left e0]; simp
      have z1 : v o i = 0 := by
        simp only [v, e0, ite_true]; exact eqS_dead B.l1 _ _ (gd o ho) _ (hu o ho e0) i ni
      have z2 : v' o i = 0 := by
        refine eqS_dead B.l2 _ ∅ (gd o ho) _ (h1 o ho fun h => hv.1.nonempty.ne_empty ?_) i ni
        rw [h] at e0; exact e0
      rw [z1, z2, mul_zero, mul_zero]
    · simp only [v, e0, ite_false]
      unfold pro; rw [ite_eq_right e0, ite_eq_right e0, prob_same B rfl]

/-- The two facts about a rule that are always needed: probabilities of the heirs, and some label may be written on every attack. -/
structure Rule (L : LModel V) : Prop where
  lott : Lott L
  tag : ∀ c i a, a.Valid L.G c i → ∃ t, L.tag c i a t

theorem Rule.both (R : Rule L) (hf : Reg L.f) (hp : PoorRewarding L.f) (hG : L.G.Connected) : Both L (propL L.G L.f) :=
  ⟨rfl, rfl, R.lott, prop_lott, hf, hp, hG, R.tag, fun _ i _ _ => ⟨i, rfl⟩⟩

theorem ne_three (R : Rule L) (hf : Reg L.f) (hp : PoorRewarding L.f) (hG : L.G.Connected) (c : Config V) (hc : Good c) (h3 : c.active.card ≤ 3) (P : Finset V) :
    (EqS L c P).Nonempty := by
  obtain ⟨w, hw⟩ := (eqS_main (L := propL L.G L.f) prop_lott hf prop_closed c P hc).2
  exact ⟨w, eqS_same (R.both hf hp hG).symm c P h3 hc c Sim.rfl' w hw⟩

/-- **Four rulers: an equilibrium whatever the rule for the heir.** -/
theorem ne_four (R : Rule L) (hf : Reg L.f) (hp : PoorRewarding L.f) (hG : L.G.Connected) (c : Config V) (hc : Good c) (h4 : c.active.card ≤ 4) :
    ∀ m P, (c.active \ P).card = m → (EqS L c P).Nonempty := by
  have B := R.both hf hp hG
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro P hP
    by_cases hd : c.active \ P = ∅
    · exact ⟨c.res, (EqS_done hd).2 rfl⟩
    · have : ∀ i, ∃ u : V → ℝ, i ∈ c.active → i ∉ P → u ∈ Opt L (fun c' => EqS L c' ∅) (EqS L c (insert i P)) i c := by
        intro i
        by_cases hi : i ∈ c.active ∧ i ∉ P
        swap; · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩
        -- the payoffs after waiting are fixed, the rest is taken from the proportional lottery
        obtain ⟨wD, hwD⟩ := ih (c.active \ insert i P).card (by
          rw [← hP]; apply card_lt_card
          rw [ssubset_iff_of_subset (sdiff_subset_sdiff subset_rfl (subset_insert _ _))]
          exact ⟨i, mem_sdiff.2 hi, by simp⟩) (insert i P) rfl
        let D : Config V → Set (V → ℝ) := fun x => {w | x = c ∧ w = wD}
        have now : Now (propL L.G L.f) (fun c => EqS (propL L.G L.f) c ∅) D c :=
          ⟨prop_lott, hf, prop_closed, ⟨fun c' g _ => (eqS_main prop_lott hf prop_closed c' ∅ g).1, fun c' g _ => eqS_box prop_lott hf c' ∅ g⟩, hc,
            fun C w w0 _ hw hl => ⟨rfl, funext fun j => tendsto_nhds_unique (hl j) (by simp only [(hw _).2]; exact tendsto_const_nhds)⟩,
            fun w hw => by obtain ⟨-, rfl⟩ := hw; exact eqS_box R.lott hf c _ hc _ hwD⟩
        obtain ⟨u, l', g1, g2, g3⟩ := now.opt_ne (i := i) fun l hl => by
          by_cases e : l = []
          · exact ⟨wD, (att_iff hl).2 (Or.inl ⟨e, rfl, rfl⟩)⟩
          · obtain ⟨w, hw⟩ := phi_nonempty (K := fun c => EqS (propL L.G L.f) c ∅) l c (fun c' g _ => (eqS_main prop_lott hf prop_closed c' ∅ g).2)
              (fun h => absurd h e) hc hl
            exact ⟨w, (att_iff hl).2 (Or.inr ⟨e, hw⟩)⟩
        -- every plan under one rule corresponds to a plan under the other
        have plan : ∀ {L L' : LModel V}, Both L L' → ∀ l, VP L i c l → ∃ l' : List (Act V), l'.map Prod.fst = l.map Prod.fst ∧ VP L' i c l' := by
          intro L L' B l hl
          cases l with
          | nil => exact ⟨[], rfl, trivial⟩
          | cons b l =>
            obtain ⟨t', ht'⟩ := B.t2 _ _ _ (B.g ▸ hl.1)
            obtain ⟨m, e1, e2⟩ := plan_same B l (aft c i b.1 (full i b.1)) (aft c i b.1 (full i b.1)) (by
              have h9 : (aft c i b.1 (full i b.1)).active.card < c.active.card := card_aft_lt hl.1 (full_mem hl.1.nonempty)
              omega) Sim.rfl' hl.2.2
            exact ⟨(b.1, t') :: m, by simp [e1], B.g ▸ hl.1, ht', e2⟩
        have n3 := fun x g h => ne_three R hf hp hG x g h ∅
        have move : ∀ {l l' : List (Act V)} {w' : V → ℝ}, l'.map Prod.fst = l.map Prod.fst → VP L i c l → VP (propL L.G L.f) i c l' →
            w' ∈ Att (propL L.G L.f) (fun c => EqS (propL L.G L.f) c ∅) (D c) i l' c → ∃ w ∈ Att L (fun c => EqS L c ∅) (EqS L c (insert i P)) i l c, w i = w' i := by
          intro l l' w' e hl hl' hw'
          rcases (att_iff hl').1 hw' with h | h
          · have : l = [] := by simpa [h.1] using e.symm
            obtain ⟨-, rfl⟩ := h.2
            exact ⟨_, (att_iff hl).2 (Or.inl ⟨this, hwD⟩), rfl⟩
          · have hne : l ≠ [] := fun e' => h.1 (by simpa [e'] using e)
            obtain ⟨w, h5, h6⟩ := phi_four B hc h4 n3 hne e hl hl' h.2
            exact ⟨w, (att_iff hl).2 (Or.inr ⟨hne, h5⟩), h6⟩
        obtain ⟨l, e, g4⟩ := plan B.symm l' g1
        obtain ⟨w, g5, g6⟩ := move e.symm g4 g1 g2
        refine ⟨w, fun _ _ => ⟨l, g4, g5, fun k hk => ?_⟩⟩
        obtain ⟨k', e', g7⟩ := plan B k hk
        obtain ⟨w', g8, g9⟩ := g3 k' g7
        obtain ⟨w2, g10, g11⟩ := move e' hk g7 g8
        exact ⟨w2, g10, by rw [g11, g6]; exact g9⟩
      choose u hu using this
      exact ⟨_, (EqS_avg hd).2 ⟨u, hu, fun j => rfl⟩⟩

/-- **At most four rulers: an equilibrium with memory exists for every rule for the heir** (deterministic or a lottery of nature, with or without
jumps, with or without a say of the attacker), on every connected map, for all positive resources. -/
theorem exists_spe_le_four (R : Rule L) (hf : Reg L.f) (hp : PoorRewarding L.f) (hG : L.G.Connected) (h0 : Good c₀) (h4 : c₀.active.card ≤ 4) :
    ∃ σ, IsSPE L (c₀, ∅) σ := by
  obtain ⟨w, hw⟩ := ne_four R hf hp hG c₀ h0 h4 _ ∅ rfl
  obtain ⟨σ, h, -⟩ := EqS_sound R.lott hf.pos c₀ ∅ h0 w hw
  exact ⟨σ, h⟩

/-- The same in the model with one heir for every attack. -/
theorem exists_spe_le_four' {M : Model V} (N : Nice M) (hcont : ContinuousOn M.f (Set.Ici 0)) (h0 : Good c₀) (h4 : c₀.active.card ≤ 4) :
    ∃ σ, SR03.IsSPE M (c₀, ∅) σ := by
  obtain ⟨s, hs⟩ := exists_mpe_four N hcont h0 h4
  exact ⟨_, SR03.mpe_spe N.heir N.poor.pos h0 hs c₀ ∅ Reach.refl (empty_subset _)⟩

end SR06
