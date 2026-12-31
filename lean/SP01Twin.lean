/- SP01Twin: two games with labels and lotteries that offer the same choices.

A move of the formal game (`Attack` with a label) carries more than the paper needs: stakes are written down for rulers who are not
attacked, and a rule may allow several labels that change nothing.  This file shows that such copies of a move do not matter.  If every
admissible move of one game has a twin in the other one (same targets, same stakes against them, same probabilities of the heirs), and the
other way round, then both games have the same payoff vectors of equilibria with memory, and one has an equilibrium exactly when the other
one has.  Only states with positive resources and possible attacks are compared. -/
import SR06ZI

open Finset

namespace SP01

open SR01 SR06

variable {V : Type} [Fintype V] [DecidableEq V] {L L' : LModel V} {c : Config V} {i : V} {P : Finset V}

/-- The same attack as far as the game is concerned: same targets, same stakes against them. -/
def Same (a a' : Attack V) : Prop := a'.targets = a.targets ∧ ∀ j ∈ a.targets, a'.stake j = a.stake j

omit [Fintype V] [DecidableEq V] in
theorem Same.rfl' {a : Attack V} : Same a a := ⟨rfl, fun _ _ => rfl⟩

omit [Fintype V] [DecidableEq V] in
theorem Same.symm {a a' : Attack V} (h : Same a a') : Same a' a := ⟨h.1.symm, fun j hj => (h.2 j (h.1 ▸ hj)).symm⟩

theorem Same.valid {G : SimpleGraph V} {a a' : Attack V} (h : Same a a') (hv : a.Valid G c i) : a'.Valid G c i := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨hv.active, h1 ▸ hv.nonempty, fun j hj => hv.nbr j (h1 ▸ hj), fun j hj => ?_, ?_⟩
  · rw [h1] at hj; rw [h2 j hj]; exact hv.pos j hj
  · rw [h1, sum_congr rfl h2]; exact hv.total

theorem Same.outs {a a' : Attack V} (h : Same a a') : outs i a' = outs i a := by unfold SR06.outs; rw [h.1]

omit [Fintype V] [DecidableEq V] in
theorem Same.full {a a' : Attack V} (h : Same a a') : full i a' = full i a := by unfold SR06.full; rw [h.1]

theorem Same.aft {a a' : Attack V} (h : Same a a') {o : Out V} (ho : o ∈ SR06.outs i a) : aft c i a' o = aft c i a o := by
  have hs := outs_sub ho
  refine Config.ext rfl (funext fun j => ?_)
  show (if j = i then ∑ k ∈ o.1, (a'.stake k + c.res k) else if j ∈ o.1 then 0 else if j ∈ a'.targets then c.res j + a'.stake j else c.res j) =
    (if j = i then ∑ k ∈ o.1, (a.stake k + c.res k) else if j ∈ o.1 then 0 else if j ∈ a.targets then c.res j + a.stake j else c.res j)
  rw [h.1, sum_congr rfl fun k hk => by rw [h.2 k (hs hk)]]
  split_ifs with h1 h2 h3
  · rfl
  · rfl
  · rw [h.2 j h3]
  · rfl

/-- The probability of winning exactly the fronts `W` depends on the stakes against the targets only. -/
theorem Same.prob {M M' : Model V} (hf : M'.f = M.f) {a a' : Attack V} (h : Same a a') {W : Finset V} (hW : W ⊆ a.targets) :
    prob M' c a' W = prob M c a W := by
  unfold SR01.prob
  rw [h.1, hf]
  congr 1
  · exact prod_congr rfl fun k hk => by rw [h.2 k (hW hk)]
  · exact prod_congr rfl fun k hk => by rw [h.2 k (mem_sdiff.1 hk).1]

/-- `b'` in the game `L'` is a twin of the move `b` in the game `L`. -/
structure Twin (L L' : LModel V) (c : Config V) (i : V) (b b' : Act V) : Prop where
  same : Same b.1 b'.1
  lot : ∀ h ∈ b.1.targets, L'.lot c i b' h = L.lot c i b h

/-- Every admissible move of `L` in a state with positive resources has a twin in `L'`. -/
structure Into (L L' : LModel V) : Prop where
  G : L'.G = L.G
  f : L'.f = L.f
  ex : ∀ c i b, Good c → b.1.Valid L.G c i → L.tag c i b.1 b.2 → ∃ b', L'.tag c i b'.1 b'.2 ∧ Twin L L' c i b b'

/-- Two plans whose moves are twins, one after the other. -/
def Plans (L L' : LModel V) (i : V) : Config V → List (Act V) → List (Act V) → Prop
  | _, [], [] => True
  | c, b :: l, b' :: l' => Twin L L' c i b b' ∧ Plans L L' i (aft c i b.1 (full i b.1)) l l'
  | _, _, _ => False

theorem Twin.pro (hf : L'.f = L.f) {b b' : Act V} (h : Twin L L' c i b b') {o : Out V} (ho : o ∈ outs i b.1) : pro L' c i b' o = pro L c i b o := by
  unfold SR06.pro
  rw [h.same.prob (M := L.at i) (M' := L'.at i) hf (outs_sub ho)]
  split_ifs with e
  · have := (mem_outs.1 ho).2; rw [ite_eq_left e] at this
    rw [h.lot _ this]
  · rfl

theorem plans_ex (H : Into L L') : ∀ (l : List (Act V)) (c : Config V), Good c → VP L i c l → ∃ l', VP L' i c l' ∧ Plans L L' i c l l'
  | [], _, _, _ => ⟨[], trivial, trivial⟩
  | b :: l, c, hc, hl => by
      obtain ⟨b', h1, h2⟩ := H.ex c i b hc hl.1 hl.2.1
      have hm := full_mem (i := i) hl.1.nonempty
      obtain ⟨l', h3, h4⟩ := plans_ex H l _ (good_aft hc hl.1 hm) hl.2.2
      refine ⟨b' :: l', ⟨H.G ▸ h2.same.valid hl.1, h1, ?_⟩, h2, h4⟩
      rw [h2.same.full, h2.same.aft hm]; exact h3

theorem Plans.nil : ∀ {l l' : List (Act V)} {c : Config V}, Plans L L' i c l l' → (l = [] ↔ l' = [])
  | [], [], _, _ => Iff.rfl
  | _ :: _, _ :: _, _, _ => by simp
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim

theorem Plans.outc : ∀ {l l' : List (Act V)} {c : Config V}, Plans L L' i c l l' → ∀ ω, Outc i l' ω ↔ Outc i l ω
  | [], [], _, _, _ => Iff.rfl
  | b :: l, b' :: l', c, h, ω => by
      cases ω with
      | nil => exact Iff.rfl
      | cons o ω =>
        show (o ∈ outs i b'.1 ∧ if o = full i b'.1 then Outc i l' ω else ω = []) ↔ (o ∈ outs i b.1 ∧ if o = full i b.1 then Outc i l ω else ω = [])
        rw [h.1.same.outs, h.1.same.full]
        split_ifs with e
        · rw [Plans.outc h.2 ω]
        · exact Iff.rfl
  | [], _ :: _, _, h, _ => h.elim
  | _ :: _, [], _, h, _ => h.elim

theorem Plans.run : ∀ {l l' : List (Act V)} {c : Config V}, Plans L L' i c l l' → ∀ ω, Outc i l ω → run i l' ω c = run i l ω c
  | [], [], _, _, _, _ => rfl
  | b :: l, b' :: l', c, h, ω, ho => by
      cases ω with
      | nil => exact ho.elim
      | cons o ω =>
        have ho2 := ho.2
        show (if o = full i b'.1 then SR06.run i l' ω (aft c i b'.1 o) else aft c i b'.1 o) = (if o = full i b.1 then SR06.run i l ω (aft c i b.1 o) else aft c i b.1 o)
        rw [h.1.same.full, h.1.same.aft ho.1]
        split_ifs with e
        · rw [ite_eq_left e] at ho2; subst e
          exact Plans.run h.2 ω ho2
        · rfl
  | [], _ :: _, _, h, _, _ => h.elim
  | _ :: _, [], _, h, _, _ => h.elim

theorem Plans.exec (hf : L'.f = L.f) : ∀ {l l' : List (Act V)} {c : Config V}, Plans L L' i c l l' → ∀ F, execH L' i l' c F = execH L i l c F
  | [], [], _, _, _ => rfl
  | b :: l, b' :: l', c, h, F => by
      simp only [execH]
      rw [h.1.same.outs]
      refine sum_congr rfl fun o ho => ?_
      rw [h.1.pro hf ho, h.1.same.full, h.1.same.aft ho]
      congr 1
      split_ifs with e
      · subst e; exact Plans.exec hf h.2 _
      · rfl
  | [], _ :: _, _, h, _ => h.elim
  | _ :: _, [], _, h, _ => h.elim

theorem Plans.att (hf : L'.f = L.f) {l l' : List (Act V)} (h : Plans L L' i c l l') (K : Config V → Set (V → ℝ)) (C : Set (V → ℝ)) :
    Att L' K C i l' c = Att L K C i l c := by
  ext w
  unfold Att
  have hn : l' ≠ [] ↔ l ≠ [] := not_congr h.nil.symm
  refine and_congr (imp_congr h.nil.symm Iff.rfl) (imp_congr hn (exists_congr fun g => and_congr ?_ ?_))
  · refine forall_congr' fun ω => ?_
    rw [h.outc ω]
    exact forall_congr' fun ho => by rw [h.run ω ho]
  · exact forall_congr' fun j => by rw [h.exec hf]

theorem att_mono {K K' : Config V → Set (V → ℝ)} {C C' : Set (V → ℝ)} {l : List (Act V)} (hc : Good c) (hl : VP L i c l)
    (hK : ∀ c', Good c' → c'.active.card < c.active.card → K c' ⊆ K' c') (hC : C ⊆ C') : Att L K C i l c ⊆ Att L K' C' i l c := by
  rintro w ⟨h1, h2⟩
  refine ⟨fun e => hC (h1 e), fun e => ?_⟩
  obtain ⟨g, g1, g2⟩ := h2 e
  exact ⟨g, fun ω ho => hK _ (run_good l ω c hc hl ho) ((run_card l ω c hl ho).2 e) (g1 ω ho), g2⟩

theorem Into.opt (H : Into L L') (H' : Into L' L) (hc : Good c) {K K' : Config V → Set (V → ℝ)} {C C' : Set (V → ℝ)}
    (hK : ∀ c', Good c' → c'.active.card < c.active.card → K c' ⊆ K' c') (hC : C ⊆ C') : Opt L K C i c ⊆ Opt L' K' C' i c := by
  rintro w ⟨l, h1, h2, h3⟩
  obtain ⟨l', g1, g2⟩ := plans_ex H l c hc h1
  refine ⟨l', g1, by rw [g2.att H.f]; exact att_mono hc h1 hK hC h2, fun k hk => ?_⟩
  obtain ⟨k', g3, g4⟩ := plans_ex H' k c hc hk
  obtain ⟨w', h4, h5⟩ := h3 k' g3
  exact ⟨w', by rw [← g4.att H'.f]; exact att_mono hc g3 hK hC h4, h5⟩

theorem eqS_into (H : Into L L') (H' : Into L' L) : ∀ c P, Good c → EqS L c P ⊆ EqS L' c P := by
  refine state_ind fun c P ih1 ih2 hc w hw => ?_
  by_cases hd : c.active \ P = ∅
  · exact (EqS_done hd).2 ((EqS_done hd).1 hw)
  · obtain ⟨u, h1, h2⟩ := (EqS_avg hd).1 hw
    exact (EqS_avg hd).2 ⟨u, fun i hi hiP => H.opt H' hc (fun c' g h => ih1 c' h ∅ g) (ih2 i hi hiP hc) (h1 i hi hiP), h2⟩

/-- **Twin games have the same payoff vectors of equilibria with memory**, in every state with positive resources. -/
theorem eqS_twin (H : Into L L') (H' : Into L' L) (hc : Good c) : EqS L c P = EqS L' c P :=
  Set.Subset.antisymm (eqS_into H H' c P hc) (eqS_into H' H c P hc)

/-- **Twin games: one has a subgame perfect equilibrium with memory if and only if the other one has.** -/
theorem spe_twin (H : Into L L') (H' : Into L' L) (hL : Lott L) (hL' : Lott L') (hf : ∀ x, 0 < x → 0 < L.f x) (hc : Good c) :
    (∃ σ, IsSPE L (c, P) σ) ↔ ∃ σ, IsSPE L' (c, P) σ := by
  have hf' : ∀ x, 0 < x → 0 < L'.f x := by rw [H.f]; exact hf
  constructor
  · rintro ⟨σ, hσ⟩
    obtain ⟨τ, h, -⟩ := EqS_sound hL' hf' c P hc _ (eqS_into H H' c P hc (spe_eqS hL hf c P hc σ hσ))
    exact ⟨τ, h⟩
  · rintro ⟨σ, hσ⟩
    obtain ⟨τ, h, -⟩ := EqS_sound hL hf c P hc _ (eqS_into H' H c P hc (spe_eqS hL' hf' c P hc σ hσ))
    exact ⟨τ, h⟩

/-! ### Labels without effect -/

/-- Two games that differ only in the labels a ruler may write on an attack, when the labels do not change the lottery for the heir. -/
structure SameButTags (L L' : LModel V) : Prop where
  G : L'.G = L.G
  f : L'.f = L.f
  tag : ∀ c i a, Good c → a.Valid L.G c i → (∃ t, L.tag c i a t) → ∃ t, L'.tag c i a t
  tag' : ∀ c i a, Good c → a.Valid L.G c i → (∃ t, L'.tag c i a t) → ∃ t, L.tag c i a t
  lot : ∀ c i a t t', Good c → a.Valid L.G c i → L.tag c i a t → L'.tag c i a t' → ∀ h ∈ a.targets, L'.lot c i (a, t') h = L.lot c i (a, t) h

theorem SameButTags.into (H : SameButTags L L') : Into L L' ∧ Into L' L := by
  refine ⟨⟨H.G, H.f, fun c i b hc hv ht => ?_⟩, ⟨H.G.symm, H.f.symm, fun c i b hc hv ht => ?_⟩⟩
  · obtain ⟨t, h⟩ := H.tag c i b.1 hc hv ⟨_, ht⟩
    exact ⟨(b.1, t), h, Same.rfl', H.lot c i b.1 b.2 t hc hv ht h⟩
  · rw [H.G] at hv
    obtain ⟨t, h⟩ := H.tag' c i b.1 hc hv ⟨_, ht⟩
    exact ⟨(b.1, t), h, Same.rfl', fun k hk => (H.lot c i b.1 t b.2 hc hv h ht k hk).symm⟩

/-- **Labels without effect do not matter** for the existence of an equilibrium with memory. -/
theorem spe_tags (H : SameButTags L L') (hL : Lott L) (hL' : Lott L') (hf : ∀ x, 0 < x → 0 < L.f x) (hc : Good c) :
    (∃ σ, IsSPE L (c, P) σ) ↔ ∃ σ, IsSPE L' (c, P) σ := spe_twin H.into.1 H.into.2 hL hL' hf hc

/-! ### Stakes written down for rulers who are not attacked -/

/-- The attack with the stake zero for everybody who is not attacked. -/
def clean (a : Attack V) : Attack V := ⟨a.targets, fun j => if j ∈ a.targets then a.stake j else 0⟩

omit [Fintype V] in
theorem clean_same (a : Attack V) : Same a (clean a) := ⟨rfl, fun _ hj => ite_eq_left hj⟩

/-- Labels and lottery depend on an attack only through its targets and the stakes against them. -/
structure OnTargets (L : LModel V) : Prop where
  tag : ∀ c i a a' t, Good c → a.Valid L.G c i → Same a a' → L.tag c i a t → L.tag c i a' t
  lot : ∀ c i a a' t, Good c → a.Valid L.G c i → Same a a' → L.tag c i a t → ∀ h ∈ a.targets, L.lot c i (a', t) h = L.lot c i (a, t) h

/-- The game of the paper: an attack is a pair `(T, x)` with `x` a vector on `T`.  Here the stakes outside `T` have to be zero. -/
def onT (L : LModel V) : LModel V where
  G := L.G
  f := L.f
  tag c i a t := L.tag c i a t ∧ ∀ j, j ∉ a.targets → a.stake j = 0
  lot := L.lot

/-- In `onT L` an admissible attack is determined by its targets and the stakes against them. -/
theorem onT_ext {a a' : Attack V} {t t' : V} (h : (onT L).tag c i a t) (h' : (onT L).tag c i a' t') (hs : Same a a') : a = a' := by
  obtain ⟨T, x⟩ := a
  obtain ⟨T', x'⟩ := a'
  obtain ⟨h1, h2⟩ := hs
  change T' = T at h1
  subst h1
  have : x = x' := funext fun j => by
    by_cases hj : j ∈ T'
    · exact (h2 j hj).symm
    · exact (h.2 j hj).trans (h'.2 j hj).symm
  rw [this]

theorem onT_lott (hL : Lott L) : Lott (onT L) := ⟨fun c i a t h hv ht => hL.nn c i a t h hv ht.1, fun c i a t hv ht => hL.one c i a t hv ht.1⟩

theorem onT_into (H : OnTargets L) : Into L (onT L) ∧ Into (onT L) L := by
  refine ⟨⟨rfl, rfl, fun c i b hc hv ht => ⟨(clean b.1, b.2), ⟨H.tag c i b.1 _ b.2 hc hv (clean_same _) ht, fun _ hj => ite_eq_right hj⟩,
    clean_same _, H.lot c i b.1 _ b.2 hc hv (clean_same _) ht⟩⟩, ⟨rfl, rfl, fun c i b hc hv ht => ⟨b, ht.1, Same.rfl', fun _ _ => rfl⟩⟩⟩

/-- **Stakes written down outside the targets do not matter** for the existence of an equilibrium with memory. -/
theorem spe_onT (H : OnTargets L) (hL : Lott L) (hf : ∀ x, 0 < x → 0 < L.f x) (hc : Good c) :
    (∃ σ, IsSPE (onT L) (c, P) σ) ↔ ∃ σ, IsSPE L (c, P) σ := (spe_twin (onT_into H).1 (onT_into H).2 hL (onT_lott hL) hf hc).symm

end SP01
