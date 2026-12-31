/- SR06E: with at most four rulers an equilibrium with memory exists for EVERY rule for the heir, jumps or not, deterministic or drawn by nature. -/
import SR06D
import SR04W

open Finset Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SR06

open SR01
open SR03 (sumR good_nonneg good_le_sumR limA)

variable {V : Type} [Fintype V] [DecidableEq V] {L L' : LModel V} {c c' c₀ : Config V} {i j h t x y : V} {P W : Finset V} {a : Attack V} {o o' : Out V}
  {K K' : Config V → Set (V → ℝ)}

/-- Two states with the same rulers, resources and borders. -/
structure Sim (G : SimpleGraph V) (c c' : Config V) : Prop where
  act : c.active = c'.active
  res : c.res = c'.res
  nbr : ∀ i j, Nbr G c i j ↔ Nbr G c' i j

theorem Sim.symm {G : SimpleGraph V} (h : Sim G c c') : Sim G c' c := ⟨h.act.symm, h.res.symm, fun i j => (h.nbr i j).symm⟩

theorem Sim.rfl' {G : SimpleGraph V} : Sim G c c := ⟨rfl, rfl, fun _ _ => Iff.rfl⟩

theorem two_adj {G : SimpleGraph V} (hG : G.Connected) (hc : c.active.card ≤ 2) (h1 : i ∈ c.active) (h2 : j ∈ c.active) (hij : i ≠ j) : Nbr G c i j := by
  have e : c.active = {i, j} := by
    symm; refine eq_of_subset_of_card_le (insert_subset h1 (singleton_subset_iff.2 h2)) ?_
    rw [card_pair hij]; exact hc
  exact SR04.two_nbr (M := (⟨G, fun x => x, fun _ i _ => i, fun _ _ _ => True⟩ : Model V)) hG hij e

theorem nbr_act {G : SimpleGraph V} (h : Nbr G c i j) : i ∈ c.active ∧ j ∈ c.active := by
  obtain ⟨-, u, v, h1, h2, -⟩ := h
  exact ⟨mem_active.2 ⟨u, h1⟩, mem_active.2 ⟨v, h2⟩⟩

theorem sim_two {G : SimpleGraph V} (hG : G.Connected) (hc : c.active.card ≤ 2) (h1 : c.active = c'.active) (h2 : c.res = c'.res) : Sim G c c' :=
  ⟨h1, h2, fun i j => ⟨fun h => two_adj hG (h1 ▸ hc) (h1 ▸ (nbr_act h).1) (h1 ▸ (nbr_act h).2) h.1,
    fun h => two_adj hG hc (h1 ▸ (nbr_act h).1) (h1 ▸ (nbr_act h).2) h.1⟩⟩

theorem act_aft (hv : a.Valid L.G c i) (ho : o ∈ outs i a) : (aft c i a o).active = if o.1 = ∅ then c.active.erase i else c.active \ o.1 := by
  rw [aft_eq (L := L) ho]
  split_ifs with e
  · rw [e]; exact active_lose (at_heir _) hv
  · exact active_win (M := L.at o.2) hv (outs_sub ho) (nonempty_of_ne_empty e)

theorem res_aft (hr : c.res = c'.res) (hW : o.1 = o'.1) : (aft c i a o).res = (aft c' i a o').res := by
  simp only [aft, hr, hW]

theorem Sim.valid (h : Sim L.G c c') (hv : a.Valid L.G c i) : a.Valid L.G c' i :=
  ⟨h.act ▸ hv.active, hv.nonempty, fun j hj => (h.nbr i j).1 (hv.nbr j hj), hv.pos, h.res ▸ hv.total⟩

theorem sim_aft (hG : L.G.Connected) (hc : c.active.card ≤ 3) (h : Sim L.G c c') (hv : a.Valid L.G c i) (ho : o ∈ outs i a) (ho' : o' ∈ outs i a)
    (hW : o.1 = o'.1) : Sim L.G (aft c i a o) (aft c' i a o') := by
  have := card_aft_lt hv ho
  refine sim_two hG (by omega) ?_ (res_aft h.res hW)
  rw [act_aft hv ho, act_aft (h.valid hv) ho', hW, h.act]

/-! ### Dead rulers, one ruler, two rulers -/

theorem eqS_dead (hL : Lott L) : ∀ c P, Good c → ∀ w ∈ EqS L c P, ∀ i, i ∉ c.active → w i = 0 := by
  have phi : ∀ (l : List (Act V)) (c : Config V) (k i : V), (∀ c', Good c' → c'.active.card < c.active.card → ∀ w ∈ EqS L c' ∅, ∀ i, i ∉ c'.active → w i = 0) →
      (l = [] → ∀ w ∈ EqS L c ∅, ∀ i, i ∉ c.active → w i = 0) → Good c → VP L k c l → i ∉ c.active → ∀ w ∈ Phi L (fun c => EqS L c ∅) k l c, w i = 0 := by
    intro l
    induction l with
    | nil => intro c k i _ h _ _ hi w hw; exact h rfl w hw i hi
    | cons b l ih =>
      rintro c k i h - hc hv hi w ⟨v, h1, h2, h3⟩
      rw [h3 i]
      refine sum_eq_zero fun o ho => ?_
      have lt := card_aft_lt hv.1 ho
      have gd := good_aft hc hv.1 ho
      have ni : i ∉ (aft c k b.1 o).active := by
        rw [act_aft hv.1 ho]; split_ifs
        · exact fun e => hi (mem_of_mem_erase e)
        · exact fun e => hi (mem_sdiff.1 e).1
      by_cases e : o = full k b.1
      · subst e
        rw [ih _ k i (fun c' g l' => h c' g (l'.trans lt)) (fun _ => h _ gd lt) gd hv.2.2 ni _ h2, mul_zero]
      · rw [h _ gd lt _ (h1 o ho e) i ni, mul_zero]
  refine state_ind fun c P ih1 ih2 hc w hw i hi => ?_
  by_cases hd : c.active \ P = ∅
  · rw [(EqS_done hd).1 hw]; exact hc.zero i hi
  · obtain ⟨u, h1, h2⟩ := (EqS_avg hd).1 hw
    rw [h2 i, sum_eq_zero, zero_div]
    intro k hk
    obtain ⟨hk, hkP⟩ := mem_sdiff.1 hk
    obtain ⟨l, h3, h4, -⟩ := h1 k hk hkP
    rcases (att_iff h3).1 h4 with h | h
    · exact ih2 k hk hkP hc _ h.2 i hi
    · exact phi l c k i (fun c' g lt => ih1 c' lt ∅ g) (fun e => absurd e h.1) hc h3 hi _ h.2

/-- A single ruler keeps everything. -/
theorem eqS_solo (h1 : c.active.card ≤ 1) : ∀ P, ∀ w ∈ EqS L c P, w = c.res := by
  have key : ∀ m P, (c.active \ P).card = m → ∀ w ∈ EqS L c P, w = c.res := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro P hP w hw
      by_cases hd : c.active \ P = ∅
      · exact (EqS_done hd).1 hw
      · obtain ⟨u, h2, h3⟩ := (EqS_avg hd).1 hw
        have : ∀ k ∈ c.active \ P, u k = c.res := by
          intro k hk
          obtain ⟨hk', hkP⟩ := mem_sdiff.1 hk
          obtain ⟨l, h4, h5, -⟩ := h2 k hk' hkP
          cases l with
          | nil =>
            refine ih _ ?_ (insert k P) rfl _ (h5.1 rfl)
            rw [← hP]; apply card_lt_card
            rw [ssubset_iff_of_subset (sdiff_subset_sdiff subset_rfl (subset_insert _ _))]
            exact ⟨k, hk, by simp⟩
          | cons b l =>
            obtain ⟨j, hj⟩ := h4.1.nonempty
            have := h4.1.nbr j hj
            have e := card_le_one.1 h1 _ (nbr_act this).1 _ (nbr_act this).2
            exact absurd e this.1
        funext j
        have pos : ((c.active \ P).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 (ne_empty_iff_nonempty.1 hd)).ne'
        rw [h3 j, sum_congr rfl fun k hk => by rw [this k hk], sum_const, nsmul_eq_mul]; field_simp
  exact fun P => key _ P rfl

/-- What any attack brings when only `x` and `y` are left. -/
noncomputable def duel (f : ℝ → ℝ) (c : Config V) (x y : V) : V → ℝ := fun j =>
  if j = x then win f (c.res x) (c.res y) * (c.res x + c.res y) else if j = y then win f (c.res y) (c.res x) * (c.res x + c.res y) else 0

theorem duel_symm {f : ℝ → ℝ} (hxy : x ≠ y) : duel f c x y = duel f c y x := by
  funext j; unfold duel
  by_cases h1 : j = x
  · subst h1; simp [hxy, add_comm]
  · by_cases h2 : j = y
    · subst h2; simp [h1, add_comm]
    · simp [h1, h2]

theorem att_duel (hL : Lott L) (hf : Reg L.f) (hc : Good c) (hxy : x ≠ y) (hA : c.active = {x, y}) {l : List (Act V)} (hl : l ≠ [])
    (hv : VP L x c l) {w : V → ℝ} (hw : w ∈ Phi L (fun c => EqS L c ∅) x l c) : w = duel L.f c x y := by
  obtain ⟨⟨a, t⟩, l, rfl⟩ := List.exists_cons_of_ne_nil hl
  have hx : x ∈ c.active := by rw [hA]; simp
  have hy : y ∈ c.active := by rw [hA]; simp
  have ht : a.targets = {y} := by
    have sub : a.targets ⊆ {y} := fun j hj => by
      have h1 := (nbr_act (hv.1.nbr j hj)).2
      rw [hA] at h1; simp only [mem_insert, mem_singleton] at h1 ⊢
      exact h1.resolve_left fun e => (hv.1.nbr j hj).1 e.symm
    exact subset_antisymm sub (singleton_subset_iff.2 (by obtain ⟨j, hj⟩ := hv.1.nonempty; exact mem_singleton.1 (sub hj) ▸ hj))
  have hs : a.stake y = c.res x := by have := hv.1.total; rwa [ht, sum_singleton] at this
  obtain ⟨v, h1, h2, h3⟩ := hw
  have o1 : ((∅, y) : Out V) ∈ outs x a := outs_lose (by rw [ht]; simp)
  have o2 : (({y}, x) : Out V) ∈ outs x a := outs_win (by rw [ht]) (singleton_nonempty _).ne_empty
  have fe : full x a = ({y}, x) := by unfold full; rw [ht]
  have ne1 : ((∅, y) : Out V) ≠ full x a := by rw [fe]; intro e; exact (singleton_nonempty y).ne_empty (Prod.mk.inj e).1.symm
  have c1 : (aft c x a (∅, y)).active.card ≤ 1 := by
    rw [act_aft hv.1 o1, ite_eq_left rfl, card_erase_of_mem hx, hA, card_pair hxy]
  have c2 : (aft c x a ({y}, x)).active.card ≤ 1 := by
    rw [act_aft hv.1 o2, ite_eq_right (singleton_nonempty _).ne_empty, hA, sdiff_singleton_eq_erase, card_erase_of_mem (by simp), card_pair hxy]
  have v1 := eqS_solo c1 _ _ (h1 _ o1 ne1)
  have v2 : v ({y}, x) = (aft c x a ({y}, x)).res := by
    rw [fe] at h2
    cases l with
    | nil => exact eqS_solo c2 _ _ h2
    | cons b l =>
      have hv2 := hv.2.2
      change VP L x (aft c x a (full x a)) (b :: l) at hv2
      rw [fe] at hv2
      obtain ⟨j, hj⟩ := hv2.1.nonempty
      have := hv2.1.nbr j hj
      exact absurd (card_le_one.1 c2 _ (nbr_act this).1 _ (nbr_act this).2) this.1
  have lot1 : L.lot c x (a, t) y = 1 := by have := hL.one c x a t hv.1 hv.2.1; rwa [ht, sum_singleton] at this
  have p1 : pro L c x (a, t) (∅, y) = 1 - win L.f (c.res x) (c.res y) := by
    unfold pro; rw [ite_eq_left rfl, lot1, mul_one]; unfold prob; simp only [ht, prod_empty, one_mul, sdiff_empty, prod_singleton, hs]; rfl
  have p2 : pro L c x (a, t) ({y}, x) = win L.f (c.res x) (c.res y) := by
    unfold pro; rw [ite_eq_right (singleton_nonempty _).ne_empty, mul_one]; unfold prob; simp only [ht, prod_singleton, Finset.sdiff_self, prod_empty, mul_one, hs]; rfl
  have fl : 1 - win L.f (c.res x) (c.res y) = win L.f (c.res y) (c.res x) := one_sub_win hf.pos (hc.pos x hx) (hc.pos y hy)
  funext j
  have pe : a.targets.powerset.erase ∅ = {{y}} := by
    rw [ht]; ext W
    simp only [mem_erase, mem_powerset, subset_singleton_iff, mem_singleton]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact absurd h2 h1
      · exact h2
    · rintro rfl; exact ⟨(singleton_nonempty _).ne_empty, Or.inr rfl⟩
  rw [h3 j, sum_outs]
  show ∑ h ∈ a.targets, pro L c x (a, t) (∅, h) * v (∅, h) j + ∑ W ∈ a.targets.powerset.erase ∅, pro L c x (a, t) (W, x) * v (W, x) j = _
  rw [pe, ht, sum_singleton, sum_singleton, p1, p2, v1, v2, fl]
  unfold duel aft
  by_cases e1 : j = x
  · subst e1; simp [hs]
  · by_cases e2 : j = y
    · subst e2
      have e3 : c.res x + c.res j = c.res j + c.res x := add_comm _ _
      simp [ht, hs, e1, e3]
    · simp [ht, e1, e2, hc.zero j (by rw [hA]; simp [e1, e2])]

/-- **Two rulers**: a single payoff vector. -/
theorem eqS_two (hL : Lott L) (hf : Reg L.f) (hp : PoorRewarding L.f) (hG : L.G.Connected) (hc : Good c) (hxy : x ≠ y) (hA : c.active = {x, y})
    (lab : ∀ c i a, a.Valid L.G c i → ∃ t, L.tag c i a t) :
    ∀ w ∈ EqS L c ∅, w = duel L.f c x y := by
  -- the poorer ruler may be called `x`
  wlog hr : c.res x ≤ c.res y generalizing x y
  · intro w hw
    rw [duel_symm hxy]
    exact this hxy.symm (by rw [hA, pair_comm]) (not_le.1 hr).le w hw
  have hx : x ∈ c.active := by rw [hA]; simp
  have hy : y ∈ c.active := by rw [hA]; simp
  have X0 := hc.pos x hx; have Y0 := hc.pos y hy
  have fl : 1 - win L.f (c.res x) (c.res y) = win L.f (c.res y) (c.res x) := one_sub_win hf.pos X0 Y0
  -- an attack is possible
  have can : ∀ {x y : V}, x ≠ y → c.active = {x, y} → ∃ l, l ≠ [] ∧ VP L x c l := by
    intro x y hxy hA
    have hx : x ∈ c.active := by rw [hA]; simp
    have hy : y ∈ c.active := by rw [hA]; simp
    have hv : (⟨{y}, fun _ => c.res x⟩ : Attack V).Valid L.G c x := ⟨hx, singleton_nonempty _, fun j hj => by
      rw [mem_singleton.1 hj]; exact two_adj hG (by rw [hA, card_pair hxy]) hx hy hxy, fun j _ => hc.pos x hx, sum_singleton _ _⟩
    obtain ⟨t, ht⟩ := lab _ _ _ hv
    exact ⟨[(_, t)], by simp, hv, ht, trivial⟩
  have at1 : ∀ {D : Set (V → ℝ)} {l : List (Act V)} {w : V → ℝ}, VP L x c l → w ∈ Att L (fun c => EqS L c ∅) D x l c → (l = [] ∧ w ∈ D) ∨ w = duel L.f c x y := by
    intro D l w hl hw
    rcases (att_iff hl).1 hw with h | h
    · exact Or.inl h
    · exact Or.inr (att_duel hL hf hc hxy hA h.1 hl h.2)
  have at2 : ∀ {D : Set (V → ℝ)} {l : List (Act V)} {w : V → ℝ}, VP L y c l → w ∈ Att L (fun c => EqS L c ∅) D y l c → (l = [] ∧ w ∈ D) ∨ w = duel L.f c x y := by
    intro D l w hl hw
    rcases (att_iff hl).1 hw with h | h
    · exact Or.inl h
    · right; rw [duel_symm hxy]; exact att_duel hL hf hc hxy.symm (by rw [hA, pair_comm]) h.1 hl h.2
  have dx : duel L.f c x y x = win L.f (c.res x) (c.res y) * (c.res x + c.res y) := by simp [duel]
  have dy : duel L.f c x y y = win L.f (c.res y) (c.res x) * (c.res x + c.res y) := by simp [duel, hxy.symm]
  have gain : c.res x ≤ duel L.f c x y x ∧ (duel L.f c x y x = c.res x → duel L.f c x y = c.res) := by
    have sum : duel L.f c x y x + duel L.f c x y y = c.res x + c.res y := by rw [dx, dy, ← fl]; ring
    have ex : duel L.f c x y x = c.res x → duel L.f c x y = c.res := by
      intro e
      funext j
      by_cases e1 : j = x
      · rw [e1, e]
      · by_cases e2 : j = y
        · rw [e2]; linarith
        · rw [hc.zero j (by rw [hA]; simp [e1, e2])]; simp [duel, e1, e2]
    refine ⟨?_, ex⟩
    rcases hr.eq_or_lt with e | e
    · rw [dx, e]
      have := hf.pos _ Y0
      unfold win; field_simp; linarith
    · rw [dx, mul_comm]; exact (hp.poor _ _ X0 e).le
  -- after the poorer one has waited
  have s0 : c.active \ {x, y} = ∅ := by rw [hA, Finset.sdiff_self]
  have sx : c.active \ {y} = {x} := by rw [hA, sdiff_singleton_eq_erase, pair_comm, erase_insert (by simpa using hxy.symm)]
  have sy : c.active \ {x} = {y} := by rw [hA, sdiff_singleton_eq_erase, erase_insert (by simpa using hxy)]
  have e0 : ∀ w ∈ EqS L c {x, y}, w = c.res := fun w hw => (EqS_done s0).1 hw
  have ey : ∀ w ∈ EqS L c {y}, w = duel L.f c x y := by
    intro w hw
    obtain ⟨u, h1, h2⟩ := (EqS_avg (by rw [sx]; simp)).1 hw
    have wu : w = u x := by funext j; rw [h2 j, sx]; simp
    obtain ⟨l, h3, h4, h5⟩ := h1 x hx (by simpa using hxy)
    rw [wu]
    rcases at1 h3 h4 with h | h
    · have r := e0 _ h.2
      obtain ⟨l', h6, h7⟩ := can hxy hA
      obtain ⟨w', h8, h9⟩ := h5 l' h7
      have w2 := (at1 h7 h8).resolve_left fun e => h6 e.1
      rw [r, w2] at h9
      rw [r]; exact (gain.2 (le_antisymm h9 gain.1)).symm
    · exact h
  intro w hw
  have sd : c.active \ ∅ ≠ ∅ := by rw [sdiff_empty, hA]; simp
  obtain ⟨u, h1, h2⟩ := (EqS_avg sd).1 hw
  have ux : u x = duel L.f c x y := by
    obtain ⟨l, h3, h4, h5⟩ := h1 x hx (notMem_empty _)
    rcases at1 h3 h4 with h | h
    · -- he waits: then he gets at least what an attack brings, and the other ruler decides
      obtain ⟨l', h6, h7⟩ := can hxy hA
      obtain ⟨w', h8, h9⟩ := h5 l' h7
      have w2 := (at1 h7 h8).resolve_left fun e => h6 e.1
      have hD : u x ∈ EqS L c {x} := h.2
      obtain ⟨u', g1, g2⟩ := (EqS_avg (by rw [sy]; simp)).1 hD
      have wu : u x = u' y := by funext j; rw [g2 j, sy]; simp
      obtain ⟨l2, g3, g4, -⟩ := g1 y hy (by simpa using hxy.symm)
      rw [wu]
      rcases at2 g3 g4 with g | g
      · have r := e0 _ (by have := g.2; rwa [pair_comm] at this)
        rw [wu, r, w2] at h9
        rw [r]; exact (gain.2 (le_antisymm h9 gain.1)).symm
      · exact g
    · exact h
  have uy : u y = duel L.f c x y := by
    obtain ⟨l, h3, h4, -⟩ := h1 y hy (notMem_empty _)
    rcases at2 h3 h4 with h | h
    · exact ey _ h.2
    · exact h
  funext j
  rw [h2 j, sdiff_empty, hA, sum_pair hxy, ux, uy, card_pair hxy]; push_cast; ring

/-! ### At most three rulers: the rule for the heir does not matter -/

/-- What two rules have in common. -/
structure Both (L L' : LModel V) : Prop where
  g : L.G = L'.G
  f : L.f = L'.f
  l1 : Lott L
  l2 : Lott L'
  reg : Reg L.f
  poor : PoorRewarding L.f
  conn : L.G.Connected
  t1 : ∀ c i a, a.Valid L.G c i → ∃ t, L.tag c i a t
  t2 : ∀ c i a, a.Valid L'.G c i → ∃ t, L'.tag c i a t

theorem Both.symm (B : Both L L') : Both L' L :=
  ⟨B.g.symm, B.f.symm, B.l2, B.l1, B.f ▸ B.reg, B.f ▸ B.poor, B.g ▸ B.conn, B.t2, B.t1⟩

/-- The same attacks can be planned. -/
theorem plan_same (B : Both L L') : ∀ (l : List (Act V)) (c c' : Config V), c.active.card ≤ 3 → Sim L.G c c' → VP L i c l →
    ∃ l' : List (Act V), l'.map Prod.fst = l.map Prod.fst ∧ VP L' i c' l'
  | [], _, _, _, _, _ => ⟨[], rfl, trivial⟩
  | (a, t) :: l, c, c', hc, hs, hv => by
      have v' : a.Valid L'.G c' i := B.g ▸ hs.valid hv.1
      obtain ⟨t', ht'⟩ := B.t2 _ _ _ v'
      have fm := full_mem (i := i) hv.1.nonempty
      obtain ⟨l', h1, h2⟩ := plan_same B l (aft c i a (full i a)) (aft c' i a (full i a)) ((card_aft_lt hv.1 fm).le.trans hc)
        (sim_aft B.conn hc hs hv.1 fm fm rfl) hv.2.2
      exact ⟨(a, t') :: l', by simp [h1], v', ht', h2⟩

theorem prob_same (B : Both L L') (hr : c.res = c'.res) : prob (L.at i) c a W = prob (L'.at i) c' a W := by
  have : L.f = L'.f := B.f
  have e1 : (L.at i).f = (L'.at i).f := this
  unfold prob; rw [hr, e1]

/-- Payoff vectors of the same attacks under two rules. -/
theorem phi_same (B : Both L L') {N : ℕ} (hN : N ≤ 3) (H : ∀ x x', Good x → x.active.card < N → Sim L.G x x' → ∀ w ∈ EqS L x ∅, w ∈ EqS L' x' ∅) :
    ∀ (l l' : List (Act V)) (c c' : Config V), l'.map Prod.fst = l.map Prod.fst → c.active.card ≤ N → (l = [] → c.active.card < N) → Good c → Sim L.G c c' →
      VP L i c l → VP L' i c' l' → ∀ w ∈ Phi L (fun c => EqS L c ∅) i l c, w ∈ Phi L' (fun c => EqS L' c ∅) i l' c'
  | [], l', c, c', hl, _, h2, hc, hs, _, _ => by
      have : l' = [] := by simpa using hl
      subst this; exact H c c' hc (h2 rfl) hs
  | (a, t) :: l, l', c, c', hl, hcN, _, hc, hs, hv, hv' => by
      obtain ⟨⟨a', t'⟩, l', rfl⟩ : ∃ b l2, l' = b :: l2 := by
        cases l' with
        | nil => simp at hl
        | cons b l2 => exact ⟨b, l2, rfl⟩
      simp only [List.map_cons, List.cons.injEq] at hl
      obtain ⟨rfl, hl⟩ := hl
      rintro w ⟨v, h1, h2, h3⟩
      have hc3 : c.active.card ≤ 3 := hcN.trans hN
      have hc' : Good c' := ⟨fun j hj => by rw [← hs.res]; exact hc.pos j (hs.act ▸ hj), fun j hj => by rw [← hs.res]; exact hc.zero j (hs.act ▸ hj)⟩
      have fm := full_mem (i := i) hv.1.nonempty
      have sim := fun {o o' : Out V} (ho : o ∈ outs i a') (ho' : o' ∈ outs i a') (e : o.1 = o'.1) => sim_aft B.conn hc3 hs hv.1 ho ho' e
      -- after a total defeat there is only one vector, whoever inherits
      obtain ⟨u, hu⟩ : ∃ u : V → ℝ, ∀ h ∈ a'.targets, v (∅, h) = u ∧ u ∈ EqS L' (aft c' i a' (∅, h)) ∅ := by
        obtain ⟨h0, hh0⟩ := hv.1.nonempty
        refine ⟨v (∅, h0), fun h hh => ?_⟩
        have oh := outs_lose (i := i) hh; have oh0 := outs_lose (i := i) hh0
        have ne : ∀ {h : V}, ((∅, h) : Out V) ≠ full i a' := fun e => hv.1.nonempty.ne_empty (Prod.mk.inj e).1.symm
        have lt := card_aft_lt hv.1 oh
        have m0 := h1 _ oh0 ne
        have m1 := h1 _ oh ne
        refine ⟨?_, H _ _ (good_aft hc hv.1 oh0) (by have := card_aft_lt hv.1 oh0; omega) (sim oh0 oh rfl) _ m0⟩
        have back := phi_id B hN H _ _ (good_aft hc hv.1 oh0) (by have := card_aft_lt hv.1 oh0; omega) (sim_aft (c' := c) B.conn hc3 Sim.rfl' hv.1 oh0 oh rfl)
        exact back _ m1 _ m0
      refine ⟨fun o => if o.1 = ∅ then u else v o, fun o ho e => ?_, ?_, fun j => ?_⟩
      · by_cases e0 : o.1 = ∅
        · simp only [e0, ite_true]
          have o2 := (mem_outs.1 ho).2; rw [ite_eq_left e0] at o2
          have := (hu o.2 o2).2
          have eo : o = (∅, o.2) := Prod.ext e0 rfl
          rw [eo]; exact this
        · simp only [e0, ite_false]
          exact H _ _ (good_aft hc hv.1 ho) (by have := card_aft_lt hv.1 ho; omega) (sim ho ho rfl) _ (h1 o ho e)
      · have : (full i a').1 ≠ ∅ := hv.1.nonempty.ne_empty
        simp only [this, ite_false]
        have lt := card_aft_lt hv.1 fm
        exact phi_same B hN H l l' _ _ hl (by omega) (fun _ => by omega) (good_aft hc hv.1 fm) (sim fm fm rfl) hv.2.2 hv'.2.2 _ h2
      · rw [h3 j, sum_outs, sum_outs]
        congr 1
        · have e1 : ∀ h ∈ a'.targets, pro L c i (a', t) (∅, h) * v (∅, h) j = L.lot c i (a', t) h * (prob (L.at i) c a' ∅ * u j) := fun h hh => by
            rw [(hu h hh).1]; unfold pro; rw [ite_eq_left rfl]; ring
          have e2 : ∀ h ∈ a'.targets, pro L' c' i (a', t') (∅, h) * (if ((∅, h) : Out V).1 = ∅ then u else v (∅, h)) j =
              L'.lot c' i (a', t') h * (prob (L.at i) c a' ∅ * u j) := fun h hh => by
            unfold pro; rw [ite_eq_left rfl, ite_eq_left rfl, ← prob_same B hs.res]; ring
          show ∑ h ∈ a'.targets, pro L c i (a', t) (∅, h) * v (∅, h) j = ∑ h ∈ a'.targets, _
          rw [sum_congr rfl e1, ← sum_mul, B.l1.one _ _ _ _ hv.1 hv.2.1]
          refine Eq.trans ?_ (sum_congr rfl e2).symm
          rw [← sum_mul, B.l2.one _ _ _ _ hv'.1 hv'.2.1]
        · refine sum_congr rfl fun W hW => ?_
          have : W ≠ ∅ := (mem_erase.1 hW).1
          simp only [this, ite_false]
          unfold pro; rw [ite_eq_right this, ite_eq_right this, prob_same B hs.res]
where
  phi_id (B : Both L L') {N : ℕ} (hN : N ≤ 3) (H : ∀ x x', Good x → x.active.card < N → Sim L.G x x' → ∀ w ∈ EqS L x ∅, w ∈ EqS L' x' ∅) (x x' : Config V)
      (hx : Good x) (hc : x.active.card < N) (hs : Sim L.G x x') : ∀ w' ∈ EqS L x' ∅, ∀ w ∈ EqS L x ∅, w' = w := by
    intro w' hw' w hw
    have hx' : Good x' := ⟨fun j hj => by rw [← hs.res]; exact hx.pos j (hs.act ▸ hj), fun j hj => by rw [← hs.res]; exact hx.zero j (hs.act ▸ hj)⟩
    by_cases h1 : x.active.card ≤ 1
    · rw [eqS_solo h1 _ _ hw, eqS_solo (by rw [← hs.act]; exact h1) _ _ hw', hs.res]
    · obtain ⟨p, q, hpq, hA⟩ := card_eq_two.1 (show x.active.card = 2 by omega)
      rw [eqS_two B.l1 B.reg B.poor B.conn hx hpq hA B.t1 _ hw, eqS_two B.l1 B.reg B.poor B.conn hx' hpq (hs.act ▸ hA) B.t1 _ hw']
      unfold duel; rw [hs.res]

/-- **At most three rulers: the same payoffs under all rules.** -/
theorem eqS_same (B : Both L L') : ∀ c P, c.active.card ≤ 3 → Good c → ∀ c', Sim L.G c c' → ∀ w ∈ EqS L c P, w ∈ EqS L' c' P := by
  suffices key : ∀ c P, c.active.card ≤ 3 → Good c → ∀ c', Sim L.G c c' → (∀ w ∈ EqS L c P, w ∈ EqS L' c' P) ∧ ∀ w ∈ EqS L' c' P, w ∈ EqS L c P from
    fun c P h1 h2 c' h3 => (key c P h1 h2 c' h3).1
  refine state_ind fun c P ih1 ih2 h3 hc c' hs => ?_
  have hc' : Good c' := ⟨fun j hj => by rw [← hs.res]; exact hc.pos j (hs.act ▸ hj), fun j hj => by rw [← hs.res]; exact hc.zero j (hs.act ▸ hj)⟩
  have h3' : c'.active.card ≤ 3 := hs.act ▸ h3
  have ne3 : ∀ x : Config V, x.active.card < c.active.card → x.active.card ≤ 3 := fun x h => by omega
  have H1 : ∀ x x', Good x → x.active.card < c.active.card → Sim L.G x x' → ∀ w ∈ EqS L x ∅, w ∈ EqS L' x' ∅ := fun x x' g lt s =>
    (ih1 x lt ∅ (ne3 x lt) g x' s).1
  have H2 : ∀ x x', Good x → x.active.card < c'.active.card → Sim L'.G x x' → ∀ w ∈ EqS L' x ∅, w ∈ EqS L x' ∅ := fun x x' g lt s => by
    have s' : Sim L.G x' x := B.g ▸ s.symm
    have lt' : x'.active.card < c.active.card := by rw [s'.act, hs.act]; exact lt
    have g' : Good x' := ⟨fun j hj => by rw [s'.res]; exact g.pos j (s'.act ▸ hj), fun j hj => by rw [s'.res]; exact g.zero j (s'.act ▸ hj)⟩
    exact (ih1 x' lt' ∅ (ne3 _ lt') g' x s').2
  -- one direction, for either order of the two rules
  have half : ∀ {L L' : LModel V} {c c' : Config V}, Both L L' → c.active.card ≤ 3 → Good c → Sim L.G c c' →
      (∀ x x', Good x → x.active.card < c.active.card → Sim L.G x x' → ∀ w ∈ EqS L x ∅, w ∈ EqS L' x' ∅) →
      (∀ x x', Good x → x.active.card < c'.active.card → Sim L'.G x x' → ∀ w ∈ EqS L' x ∅, w ∈ EqS L x' ∅) →
      (∀ i ∈ c.active, i ∉ P → ∀ w ∈ EqS L c (insert i P), w ∈ EqS L' c' (insert i P)) →
      (∀ i ∈ c.active, i ∉ P → ∀ w ∈ EqS L' c' (insert i P), w ∈ EqS L c (insert i P)) → ∀ w ∈ EqS L c P, w ∈ EqS L' c' P := by
    intro L L' c c' B h3 hc hs H1 H2 D1 D2 w hw
    have hc' : Good c' := ⟨fun j hj => by rw [← hs.res]; exact hc.pos j (hs.act ▸ hj), fun j hj => by rw [← hs.res]; exact hc.zero j (hs.act ▸ hj)⟩
    have hs' : Sim L'.G c' c := B.g ▸ hs.symm
    by_cases hd : c.active \ P = ∅
    · rw [EqS_done hd] at hw
      rw [EqS_done (hs.act ▸ hd), hw, hs.res]
    · obtain ⟨u, h1, h2⟩ := (EqS_avg hd).1 hw
      refine (EqS_avg (hs.act ▸ hd)).2 ⟨u, fun i hi hiP => ?_, fun j => by rw [h2 j, hs.act]⟩
      have hi' : i ∈ c.active := hs.act ▸ hi
      obtain ⟨l, g1, g2, g3⟩ := h1 i hi' hiP
      obtain ⟨l', e, g4⟩ := plan_same B l c c' h3 hs g1
      refine ⟨l', g4, ?_, fun m hm => ?_⟩
      · rcases (att_iff g1).1 g2 with h | h
        · have : l' = [] := by simpa [h.1] using e
          exact (att_iff g4).2 (Or.inl ⟨this, D1 i hi' hiP _ h.2⟩)
        · refine (att_iff g4).2 (Or.inr ⟨fun e' => h.1 (by simpa [e'] using e.symm), ?_⟩)
          exact phi_same B h3 H1 l l' c c' e le_rfl (fun e => absurd e h.1) hc hs g1 g4 _ h.2
      · obtain ⟨m', e', g5⟩ := plan_same B.symm m c' c (hs.act ▸ h3) hs' hm
        obtain ⟨w', g6, g7⟩ := g3 m' g5
        refine ⟨w', ?_, g7⟩
        rcases (att_iff g5).1 g6 with h | h
        · have : m = [] := by simpa [h.1] using e'.symm
          exact (att_iff hm).2 (Or.inl ⟨this, D1 i hi' hiP _ h.2⟩)
        · refine (att_iff hm).2 (Or.inr ⟨fun e2 => h.1 (by simpa [e2] using e'), ?_⟩)
          exact phi_same B h3 H1 m' m c c' e'.symm le_rfl (fun e => absurd e h.1) hc hs g5 hm _ h.2
  refine ⟨half B h3 hc hs H1 H2 (fun i hi hiP => (ih2 i hi hiP h3 hc c' hs).1) (fun i hi hiP => (ih2 i hi hiP h3 hc c' hs).2), ?_⟩
  exact half B.symm h3' hc' (B.g ▸ hs.symm) H2 H1 (fun i hi hiP => (ih2 i (hs.act ▸ hi) hiP h3 hc c' hs).2)
    (fun i hi hiP => (ih2 i (hs.act ▸ hi) hiP h3 hc c' hs).1)

end SR06
