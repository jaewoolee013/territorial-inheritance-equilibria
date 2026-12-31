/- SP01Rules: the statements on R1 to R6 and R8 for the games of the paper.

In the paper an attack is a pair `(T, x)` with `x` a vector on `T`, every attack has a label, the rule and the scores are used for positive armies
and stakes only, and a history records every possible outcome.  The theorems C08 and C09 are stated in `SP01Statements` for `Model` (one heir, no
labels) and use scores on all real numbers.  Here they are proved for `LModel`:
* `Names h L` says that the rule of the game `L` gives the land for certain to the attacked ruler `h c i a`.  Labels are free, several labels for
  the same attack are allowed, and only states with positive resources and possible attacks matter;
* `UpP`, `DownP`, `UnitP`, `LowP` are the conditions on a score for positive armies and stakes;
* `onT L` (`SP01Twin`) is the game in which nothing is written down for rulers who are not attacked. -/
import SP01Markov
import SP01OneL
import SP01Back
import SP01Statements

open Finset MeasureTheory

namespace SP01

open SR01 SR04 SR06 SR03.Mix
open SR01 (tullock)

section
variable {V : Type} [Fintype V] [DecidableEq V] {L : LModel V} {M : Model V} {c c₀ : Config V} {i : V} {P : Finset V}

/-- **The rule of the game `L` gives the land for certain to `h c i a`**, whatever the label.  Every possible attack can be chosen (up to what is
written down for rulers who are not attacked), and the heir depends on the targets and on the stakes against them only. -/
structure Names (h : Config V → V → Attack V → V) (L : LModel V) : Prop where
  lott : Lott L
  tag : ∀ c i a, Good c → a.Valid L.G c i → ∃ a' t, Same a a' ∧ L.tag c i a' t
  mem : ∀ c i a, Good c → a.Valid L.G c i → h c i a ∈ a.targets
  same : ∀ c i a a', Good c → a.Valid L.G c i → Same a a' → h c i a' = h c i a
  lot : ∀ c i a t, Good c → a.Valid L.G c i → L.tag c i a t → ∀ k ∈ a.targets, L.lot c i (a, t) k = if k = h c i a then 1 else 0

theorem Names.sure {h : Config V → V → Attack V → V} (N : Names h L) (hG : L.G = M.G) (hf : L.f = M.f) (hall : ∀ c i a, M.allow c i a)
    (hh : ∀ c i a, Good c → a.Valid L.G c i → M.heir c i a = h c i a) : Sure L M := by
  refine ⟨hG, hf, fun c i a hc hv => ?_, fun c i b hc hv ht => ⟨hall _ _ _, Same.rfl', fun k hk => ?_⟩, fun c i a hc hv _ => ?_⟩
  · rw [← hG] at hv; rw [hh c i a hc hv]; exact N.mem c i a hc hv
  · rw [← hG] at hv; rw [hh c i _ hc hv]; exact N.lot c i b.1 b.2 hc hv ht k hk
  · rw [← hG] at hv
    obtain ⟨a', t, h1, h2⟩ := N.tag c i a hc hv
    refine ⟨(a', t), h2, h1, fun k hk => ?_⟩
    rw [hh c i a hc hv, ← N.same c i a a' hc hv h1]
    exact N.lot c i a' t hc (h1.valid hv) h2 k (h1.1.symm ▸ hk)

/-- The game with labels for the rule `h`: every label is allowed and none has an effect. -/
def certL (h : Config V → V → Attack V → V) (G : SimpleGraph V) (f : ℝ → ℝ) : LModel V where
  G := G
  f := f
  tag _ _ _ _ := True
  lot c i b k := if k = h c i b.1 then 1 else 0

variable {h : Config V → V → Attack V → V} {G : SimpleGraph V} {f : ℝ → ℝ}

theorem certL_rule (hm : ∀ c i a, a.targets.Nonempty → h c i a ∈ a.targets) : SR06.Rule (certL h G f) where
  lott := ⟨fun c i a t k _ _ _ => by show (0:ℝ) ≤ if k = h c i a then 1 else 0; split_ifs <;> norm_num, fun c i a t hv _ => by
    show ∑ k ∈ a.targets, (if k = h c i a then (1:ℝ) else 0) = 1
    rw [sum_ite_eq' a.targets, ite_eq_left (hm c i a hv.nonempty)]⟩
  tag := fun _ i _ _ => ⟨i, trivial⟩

theorem certL_onTargets (hs : ∀ c i a a', Same a a' → h c i a' = h c i a) : OnTargets (certL h G f) :=
  ⟨fun _ _ _ _ _ _ _ _ _ => trivial, fun c i a a' t _ _ e _ k _ => by show (if k = h c i a' then (1:ℝ) else 0) = if k = h c i a then 1 else 0; rw [hs c i a a' e]⟩

/-- The game of the paper for the rule `h` satisfies `Names`. -/
theorem certL_names (hm : ∀ c i a, a.targets.Nonempty → h c i a ∈ a.targets) (hs : ∀ c i a a', Same a a' → h c i a' = h c i a) : Names h (onT (certL h G f)) :=
  ⟨onT_lott (certL_rule hm).lott, fun _ i a _ _ => ⟨clean a, i, clean_same a, trivial, fun _ hj => ite_eq_right hj⟩, fun c i a _ hv => hm c i a hv.nonempty,
    fun c i a a' _ _ e => hs c i a a' e, fun _ _ _ _ _ _ _ _ _ => rfl⟩

/-- **C07 for the games of the paper**: at most four rulers, any rule, attacks without anything written down outside the targets. -/
theorem C07_paper (R : SR06.Rule L) (T : OnTargets L) (hf : SR06.Reg L.f) (hp : PoorRewarding L.f) (hG : L.G.Connected) (h0 : Good c₀) (h4 : c₀.active.card ≤ 4) :
    ∃ σ, SR06.IsSPE (onT L) (c₀, ∅) σ := (spe_onT T R.lott hf.pos h0).2 (C07_lottery R hf hp hG h0 h4)

/-- **Up to five active rulers the game with one heir and the game with labels have equilibria with memory together.** -/
theorem spe_five (H : Sure L M) (R : SR06.Rule L) (hh : HeirOK M) (hf : SR06.Reg L.f) (hp : PoorRewarding L.f) (hG : L.G.Connected) (hc : Good c) (h5 : c.active.card ≤ 5) :
    (∃ σ, SR06.IsSPE L (c, P) σ) ↔ ∃ σ, SR03.IsSPE M (c, P) σ :=
  spe_sure_iff H hh R.lott (by rw [← H.f]; exact hf.pos) hc fun c' g h => ne_four R hf hp hG c' g (by omega) _ ∅ rfl

end

/-! ### Scores on positive armies and stakes -/

section
variable {γ : ℝ} {n : ℕ} {φ : ℝ → ℝ → ℝ} {τ : Fin n → Fin n → Fin n} {G : SimpleGraph (Fin n)} {f : ℝ → ℝ}
  {h : Config (Fin n) → Fin n → Attack (Fin n) → Fin n} {c : Config (Fin n)} {i j k m : Fin n} {a : Attack (Fin n)}

/-- The score is up, for positive armies `r` and stakes `x`. -/
def UpP (φ : ℝ → ℝ → ℝ) : Prop := (∀ r r' x x', 0 < r' → 0 < x → r' < r → x < x' → φ r' x' < φ r x) ∧ ∀ r r' x x', 0 < r → 0 < x' → r ≤ r' → x' ≤ x → φ r x ≤ φ r' x'

/-- The score is down, for positive armies and stakes. -/
def DownP (φ : ℝ → ℝ → ℝ) : Prop := (∀ r r' x x', 0 < r → 0 < x' → r < r' → x' < x → φ r' x' < φ r x) ∧ ∀ r r' x x', 0 < r' → 0 < x → r' ≤ r → x ≤ x' → φ r x ≤ φ r' x'

/-- The order of the scores does not depend on the unit of measurement, for positive armies and stakes. -/
def UnitP (φ : ℝ → ℝ → ℝ) : Prop := ∀ t > 0, ∀ r r' x x', 0 < r → 0 < r' → 0 < x → 0 < x' → (φ (t * r) (t * x) ≤ φ (t * r') (t * x') ↔ φ r x ≤ φ r' x')

/-- The score falls when army and stake are both larger, for positive armies and stakes. -/
def LowP (φ : ℝ → ℝ → ℝ) : Prop := ∀ r r' x x', 0 < r → 0 < x → r < r' → x < x' → φ r' x' < φ r x

theorem up_pos (h : Up φ) : UpP φ := ⟨fun r r' x x' _ _ => h.1 r r' x x', fun r r' x x' _ _ => h.2 r r' x x'⟩
theorem down_pos (h : Down φ) : DownP φ := ⟨fun r r' x x' _ _ => h.1 r r' x x', fun r r' x x' _ _ => h.2 r r' x x'⟩
theorem unit_pos (h : SR06.Unit φ) : UnitP φ := fun t ht r r' x x' _ _ _ _ => h t ht r r' x x'
theorem low_pos (h : SR06.Low φ) : LowP φ := fun r r' x x' _ _ => h r r' x x'

/-- **The hypotheses of C09 (iii) on the heir `h`**, for positive resources and possible attacks on the map `G`: he has the highest score, a tie between
exactly two attacked rulers is decided by `τ`, and he does not depend on the unit of measurement. -/
structure TopScore (φ : ℝ → ℝ → ℝ) (τ : Fin n → Fin n → Fin n) (G : SimpleGraph (Fin n)) (h : Config (Fin n) → Fin n → Attack (Fin n) → Fin n) : Prop where
  top : ∀ c i a, Good c → a.Valid G c i → ∀ k ∈ a.targets, φ (c.res k) (a.stake k) ≤ φ (c.res (h c i a)) (a.stake (h c i a))
  tie : ∀ c i a x y, Good c → a.Valid G c i → x ≠ y → a.targets = {x, y} → φ (c.res x) (a.stake x) = φ (c.res y) (a.stake y) → h c i a = τ x y
  unit : ∀ t > 0, ∀ c i a, Good c → a.Valid G c i → h (sc t c) i (sa t a) = h c i a

theorem valid_sc_iff {t : ℝ} (ht : 0 < t) : (sa t a).Valid G (sc t c) i ↔ a.Valid G c i := by
  refine ⟨fun hv => ⟨hv.active, hv.nonempty, hv.nbr, fun j hj => pos_of_mul_pos_right (hv.pos j hj) ht.le, ?_⟩,
    fun hv => valid_sc (M := ⟨G, id, fun _ i _ => i, fun _ _ _ => True⟩) ht hv⟩
  have : ∑ j ∈ a.targets, t * a.stake j = t * c.res i := hv.total
  rw [← mul_sum] at this
  exact mul_left_cancel₀ ht.ne' this

theorem good_sc_iff {t : ℝ} (ht : 0 < t) : Good (sc t c) ↔ Good c :=
  ⟨good_sc ht, fun h => ⟨fun j hj => mul_pos ht (h.pos j hj), fun j hj => by show t * c.res j = 0; rw [h.zero j hj, mul_zero]⟩⟩

theorem best_sc {φ0 : ℝ → ℝ → ℝ} (hu : SR06.Unit φ0) {t : ℝ} (ht : 0 < t) : best φ0 (sc t c) (sa t a) = best φ0 c a := by
  show (a.targets.filter fun j => ∀ s ∈ a.targets, φ0 (t * c.res s) (t * a.stake s) ≤ φ0 (t * c.res j) (t * a.stake j)) = _
  simp only [hu t ht]; rfl

/-- An heir for inputs that never occur: the highest score `φ0`, among equals first `m`, then the smallest name. -/
noncomputable def spare (φ0 : ℝ → ℝ → ℝ) (m : Fin n) (c : Config (Fin n)) (i : Fin n) (a : Attack (Fin n)) : Fin n :=
  if m ∈ best φ0 c a then m else if h : (best φ0 c a).Nonempty then (best φ0 c a).min' h else i

open Classical in
/-- The game with one heir that agrees with `h` wherever an attack is possible, and has a harmless heir elsewhere. -/
noncomputable def patch (φ0 : ℝ → ℝ → ℝ) (m : Fin n) (h : Config (Fin n) → Fin n → Attack (Fin n) → Fin n) (G : SimpleGraph (Fin n)) (f : ℝ → ℝ) : Model (Fin n) where
  G := G
  f := f
  heir c i a := if Good c ∧ a.Valid G c i then h c i a else spare φ0 m c i a
  allow _ _ _ := True

variable {φ0 : ℝ → ℝ → ℝ}

theorem patch_legal (hc : Good c) (hv : a.Valid G c i) : (patch φ0 m h G f).heir c i a = h c i a := ite_eq_left ⟨hc, hv⟩

theorem patch_other (hn : ¬ (Good c ∧ a.Valid G c i)) : (patch φ0 m h G f).heir c i a = spare φ0 m c i a := ite_eq_right hn

theorem spare_mem (ha : a.targets.Nonempty) : spare φ0 m c i a ∈ a.targets := by
  unfold spare
  split_ifs with h1 h2
  · exact (mem_filter.1 h1).1
  · exact (mem_filter.1 (min'_mem _ h2)).1
  · exact absurd (best_ne c a ha) h2

theorem patch_ok (hm : ∀ c i a, Good c → a.Valid G c i → h c i a ∈ a.targets) : HeirOK (patch φ0 m h G f) := by
  intro c i a ha
  by_cases e : Good c ∧ a.Valid G c i
  · rw [patch_legal e.1 e.2]; exact hm c i a e.1 e.2
  · rw [patch_other e]; exact spare_mem ha

theorem patch_nice (h0 : 0 < γ) (h1 : γ < 1) (hG : G.Connected) (hm : ∀ c i a, Good c → a.Valid G c i → h c i a ∈ a.targets) : Nice (patch φ0 m h G (tullock γ)) :=
  ⟨patch_ok hm, hG, tullock_poor h0 h1, by show tullock γ 0 = 0; rw [tullock_app]; exact Real.zero_rpow h0.ne', fun _ _ _ => trivial⟩

theorem patch_sp (hu : SR06.Unit φ0) (hs : ∀ t > 0, ∀ c i a, Good c → a.Valid G c i → h (sc t c) i (sa t a) = h c i a) : HeirSp (patch φ0 m h G f) := by
  intro t ht c i a
  by_cases e : Good c ∧ a.Valid G c i
  · rw [patch_legal e.1 e.2, patch_legal ((good_sc_iff ht).2 e.1) ((valid_sc_iff ht).2 e.2)]; exact hs t ht c i a e.1 e.2
  · rw [patch_other e, patch_other fun k => e ⟨(good_sc_iff ht).1 k.1, (valid_sc_iff ht).1 k.2⟩]
    unfold spare; simp only [best_sc hu ht]

/-- Two attacked rulers `k`, `m`, and `m` wins ties. -/
theorem TopScore.two (S : TopScore φ τ G h) (hm : ∀ c i a, Good c → a.Valid G c i → h c i a ∈ a.targets) (km : k ≠ m) (ht : τ k m = m) (hc : Good c) (hv : a.Valid G c j)
    (e : a.targets = {k, m}) : (φ (c.res m) (a.stake m) < φ (c.res k) (a.stake k) → h c j a = k) ∧ (φ (c.res k) (a.stake k) ≤ φ (c.res m) (a.stake m) → h c j a = m) := by
  have hk : k ∈ a.targets := by rw [e]; simp
  have hm' : m ∈ a.targets := by rw [e]; simp
  have h2 := S.top c j a hc hv
  have h3 : h c j a = k ∨ h c j a = m := by have := hm c j a hc hv; rw [e] at this; simpa using this
  constructor
  · intro hlt
    rcases h3 with h3 | h3
    · exact h3
    · have := h2 k hk; rw [h3] at this; linarith
  · intro hle
    rcases hle.eq_or_lt with h' | h'
    · rw [S.tie c j a k m hc hv km e h', ht]
    · rcases h3 with h3 | h3
      · have := h2 m hm'; rw [h3] at this; linarith
      · exact h3

theorem spare_two (km : k ≠ m) (e : a.targets = {k, m}) : (φ0 (c.res m) (a.stake m) < φ0 (c.res k) (a.stake k) → spare φ0 m c j a = k) ∧
    (φ0 (c.res k) (a.stake k) ≤ φ0 (c.res m) (a.stake m) → spare φ0 m c j a = m) := by
  constructor
  · intro hlt
    have : best φ0 c a = {k} := (best_pair e).2.1 hlt
    unfold spare
    rw [ite_eq_right (by rw [this]; simpa using km.symm)]
    simp [this]
  · intro hle
    have : m ∈ best φ0 c a := mem_filter.2 ⟨by rw [e]; simp, fun t ht => by
      rw [e] at ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact hle
      · exact le_rfl⟩
    unfold spare; exact ite_eq_left this

theorem patch_rich (hφ : UpP φ) (S : TopScore φ τ G h) (hm : ∀ c i a, Good c → a.Valid G c i → h c i a ∈ a.targets) (km : k ≠ m) (ht : τ k m = m) (c : Config (Fin n)) :
    RichR (patch (fun r _ => r) m h G f) c i j k m := by
  intro a hv' _ e
  have hv : a.Valid G c j := hv'
  have ka : k ∈ a.targets := by rw [e]; simp
  have ma : m ∈ a.targets := by rw [e]; simp
  have ek : SR04.stk a k = a.stake k := by rw [SR04.stk, ite_eq_left ka]
  have em : SR04.stk a m = a.stake m := by rw [SR04.stk, ite_eq_left ma]
  rw [ek, em]
  by_cases hc : Good c
  · rw [patch_legal hc hv]
    obtain ⟨g1, g2⟩ := S.two hm km ht hc hv e
    have pk := hc.pos k (hv'.targets_active ka); have pm := hc.pos m (hv'.targets_active ma)
    exact ⟨fun x y => g1 (hφ.1 _ _ _ _ pm (hv.pos k ka) x y), fun x y => g2 (hφ.2 _ _ _ _ pk (hv.pos m ma) x y)⟩
  · rw [patch_other fun k => hc k.1]
    obtain ⟨g1, g2⟩ := spare_two (φ0 := fun r _ => r) (c := c) (j := j) km e
    exact ⟨fun x _ => g1 x, fun x _ => g2 x⟩

theorem patch_poor (hφ : DownP φ) (S : TopScore φ τ G h) (hm : ∀ c i a, Good c → a.Valid G c i → h c i a ∈ a.targets) (km : k ≠ m) (ht : τ k m = m) (c : Config (Fin n)) :
    PoorR (patch (fun _ x => x) m h G f) c i j k m := by
  intro a hv' _ e
  have hv : a.Valid G c j := hv'
  have ka : k ∈ a.targets := by rw [e]; simp
  have ma : m ∈ a.targets := by rw [e]; simp
  have ek : SR04.stk a k = a.stake k := by rw [SR04.stk, ite_eq_left ka]
  have em : SR04.stk a m = a.stake m := by rw [SR04.stk, ite_eq_left ma]
  rw [ek, em]
  by_cases hc : Good c
  · rw [patch_legal hc hv]
    obtain ⟨g1, g2⟩ := S.two hm km ht hc hv e
    have pk := hc.pos k (hv'.targets_active ka); have pm := hc.pos m (hv'.targets_active ma)
    exact ⟨fun x y => g1 (hφ.1 _ _ _ _ pk (hv.pos m ma) x y), fun x y => g2 (hφ.2 _ _ _ _ pm (hv.pos k ka) x y)⟩
  · rw [patch_other fun k => hc k.1]
    obtain ⟨g1, g2⟩ := spare_two (φ0 := fun _ x => x) (c := c) (j := j) km e
    exact ⟨fun _ y => g1 y, fun _ y => g2 y⟩

/-- **C09 (iii) for the games of the paper.**  Five or more rulers, `0 < γ < 1`, a score that is up or down for positive armies and stakes, a symmetric choice
`τ` at ties of two.  There are a connected map and a nonempty open set of armies such that no game with labels on this map, whose rule names for certain an heir with the
hypotheses `TopScore`, has an equilibrium of any of the four kinds in `NoEquilibrium`. -/
theorem score_open_labels (h0 : 0 < γ) (h1 : γ < 1) (hn : 5 ≤ n) (hφ : UpP φ ∨ DownP φ) (hτ : ∀ x y, x ≠ y → τ x y = x ∨ τ x y = y) (hs : ∀ x y, τ x y = τ y x) :
    ∃ G : SimpleGraph (Fin n), G.Connected ∧ ∃ O : Set (Fin n → ℝ), IsOpen O ∧ O.Nonempty ∧ ∀ r ∈ O, (∀ v, 0 < r v) ∧
      ∀ (L : LModel (Fin n)) (h : Config (Fin n) → Fin n → Attack (Fin n) → Fin n), L.G = G → L.f = tullock γ → Names h L → TopScore φ τ G h →
        NoEquilibrium L (start r) := by
  have ne : ∀ a b : Fin 5, a ≠ b → Fin.castLE hn a ≠ Fin.castLE hn b := fun a b h h' => h (Fin.castLE_injective hn h')
  obtain ⟨o, u, m, ou, om, um, t1, t2⟩ := two_ties τ hτ hs (ne 0 1 (by decide)) (ne 0 2 (by decide)) (ne 0 3 (by decide)) (ne 1 2 (by decide)) (ne 1 3 (by decide)) (ne 2 3 (by decide))
  obtain ⟨G, e, q, hG, B, hc, hq, rfl, rfl, rfl⟩ := named_fork hn ou om um
  refine ⟨G, hG, ?_⟩
  rcases hφ with hφ | hφ
  · obtain ⟨x0, p0, s0, hN⟩ := rich_none h0 h1
    obtain ⟨O, o1, o2, o3⟩ := open_none B hc hq (R := fun M => ∀ c', RichR M c' (e 2) (e 4) (e 0) (e 3) ∧ RichR M c' (e 2) (e 0) (e 1) (e 3)) p0 s0
      (hN.mono fun x hx sx M N hf hR K c Y F five => hx sx Y F N hf hR five)
    refine ⟨O, o1, o2, fun r hr => ⟨(o3 r hr).1, fun L h hLG hLf N S => ?_⟩⟩
    subst hLG
    have S0 : Sure L (patch (fun r _ => r) (e 3) h L.G (tullock γ)) := N.sure rfl hLf (fun _ _ _ => trivial) fun c i a hc hv => patch_legal hc hv
    have nice := patch_nice (φ0 := fun r _ => r) (m := e 3) h0 h1 hG N.mem
    exact no_equilibrium S0 nice.heir N.lott nice.poor.pos (Good.start (o3 r hr).1) ((o3 r hr).2 _ nice (patch_sp unit_army S.unit) rfl rfl fun c' =>
      ⟨patch_rich hφ S N.mem om t1 c', patch_rich hφ S N.mem um t2 c'⟩)
  · obtain ⟨x0, p0, s0, hN⟩ := poor_none h0 h1
    obtain ⟨O, o1, o2, o3⟩ := open_none B hc hq (R := fun M => ∀ c', PoorR M c' (e 2) (e 4) (e 0) (e 3) ∧ PoorR M c' (e 2) (e 0) (e 1) (e 3)) p0 s0
      (hN.mono fun x hx sx M N hf hR K c Y F five => hx sx Y F N hf hR five)
    refine ⟨O, o1, o2, fun r hr => ⟨(o3 r hr).1, fun L h hLG hLf N S => ?_⟩⟩
    subst hLG
    have S0 : Sure L (patch (fun _ x => x) (e 3) h L.G (tullock γ)) := N.sure rfl hLf (fun _ _ _ => trivial) fun c i a hc hv => patch_legal hc hv
    have nice := patch_nice (φ0 := fun _ x => x) (m := e 3) h0 h1 hG N.mem
    exact no_equilibrium S0 nice.heir N.lott nice.poor.pos (Good.start (o3 r hr).1) ((o3 r hr).2 _ nice (patch_sp unit_stake S.unit) rfl rfl fun c' =>
      ⟨patch_poor hφ S N.mem om t1 c', patch_poor hφ S N.mem um t2 c'⟩)

end

end SP01
