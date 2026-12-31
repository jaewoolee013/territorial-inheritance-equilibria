/- SP01Offer: the theorems for all games of the paper at once, whatever their labels are.

A rule gives the attacker a set of labels, and every label stands for one distribution of the land over the attacked
rulers.  What matters is only which distributions the attacker can choose from.  `Offers Q L` says that in the game `L`, at states with positive
resources and for possible attacks, the labels offer exactly the distributions in `Q c i a`.  Labels without effect, several labels with the same
effect, other names for the labels, and stakes written down for rulers who are not attacked are all covered.

* `offers_spe`: two games that offer the same distributions have equilibria with memory together.
* `sureQ`, `lotQ`, `propQ`, `tieQ`, `pickQ`: the distributions of the rules R1 to R11.
* `extend_up`, `extend_down`, `extend_low`: a score that is given for positive armies and stakes extends to all real numbers. -/
import SP01Rules

open Finset

namespace SP01

open SR01 SR04 SR06 SR03.Mix
open SR01 (tullock)

section
variable {V : Type} [Fintype V] [DecidableEq V] {L L' : LModel V} {c : Config V} {P : Finset V} {Q : Config V → V → Attack V → Set (V → ℝ)}

/-- **The labels of `L` offer the distributions in `Q c i a`**, at states with positive resources and for possible attacks. -/
structure Offers (Q : Config V → V → Attack V → Set (V → ℝ)) (L : LModel V) : Prop where
  lott : Lott L
  ex : ∀ c i a q, Good c → a.Valid L.G c i → q ∈ Q c i a → ∃ a' t, Same a a' ∧ L.tag c i a' t ∧ ∀ k ∈ a.targets, L.lot c i (a', t) k = q k
  all : ∀ c i a t, Good c → a.Valid L.G c i → L.tag c i a t → ∃ q ∈ Q c i a, ∀ k ∈ a.targets, L.lot c i (a, t) k = q k

theorem Offers.into (H : Offers Q L) (H' : Offers Q L') (hG : L'.G = L.G) (hf : L'.f = L.f) : Into L L' :=
  ⟨hG, hf, fun c i b hc hv ht => by
    obtain ⟨q, hq, e⟩ := H.all c i b.1 b.2 hc hv ht
    obtain ⟨a', t, h1, h2, h3⟩ := H'.ex c i b.1 q hc (by rw [hG]; exact hv) hq
    exact ⟨(a', t), h2, h1, fun k hk => (h3 k hk).trans (e k hk).symm⟩⟩

/-- **Two games on the same map that offer the attackers the same distributions have equilibria with memory together.** -/
theorem offers_spe (H : Offers Q L) (H' : Offers Q L') (hG : L'.G = L.G) (hf : L'.f = L.f) (h0 : ∀ x, 0 < x → 0 < L.f x) (hc : Good c) :
    (∃ σ, SR06.IsSPE L (c, P) σ) ↔ ∃ σ, SR06.IsSPE L' (c, P) σ :=
  spe_twin (H.into H' hG hf) (H'.into H hG.symm hf.symm) H.lott H'.lott h0 hc

/-- Leaving out what is written down for rulers who are not attacked does not change what is offered. -/
theorem Offers.onT (H : Offers Q L) (T : OnTargets L) : Offers Q (onT L) where
  lott := onT_lott H.lott
  ex c i a q hc hv hq := by
    obtain ⟨a', t, h1, h2, h3⟩ := H.ex c i a q hc hv hq
    have h4 : Same a (clean a') := ⟨h1.1, fun j hj => (ite_eq_left (h1.1.symm ▸ hj)).trans (h1.2 j hj)⟩
    exact ⟨clean a', t, h4, ⟨T.tag c i a' _ t hc (h1.valid hv) (clean_same _) h2, fun _ hj => ite_eq_right hj⟩, fun k hk =>
      (T.lot c i a' _ t hc (h1.valid hv) (clean_same _) h2 k (h1.1.symm ▸ hk)).trans (h3 k hk)⟩
  all c i a t hc hv ht := H.all c i a t hc hv ht.1

/-! ### The sets of distributions of the rules R1 to R11 -/

/-- One heir for certain (R1 to R6). -/
def sureQ (h : Config V → V → Attack V → V) : Config V → V → Attack V → Set (V → ℝ) := fun c i a => {fun k => if k = h c i a then 1 else 0}

/-- The lottery in proportion to the stakes (R8). -/
noncomputable def propQ : Config V → V → Attack V → Set (V → ℝ) := fun _ _ a => {fun k => a.stake k / ∑ j ∈ a.targets, a.stake j}

variable {h : Config V → V → Attack V → V}

theorem Offers.names (H : Offers (sureQ h) L) (hm : ∀ c i a, Good c → a.Valid L.G c i → h c i a ∈ a.targets)
    (hs : ∀ c i a a', Good c → a.Valid L.G c i → Same a a' → h c i a' = h c i a) : Names h L where
  lott := H.lott
  tag c i a hc hv := by obtain ⟨a', t, h1, h2, -⟩ := H.ex c i a _ hc hv rfl; exact ⟨a', t, h1, h2⟩
  mem := hm
  same := hs
  lot c i a t hc hv ht k hk := by obtain ⟨q, rfl, e⟩ := H.all c i a t hc hv ht; exact e k hk

theorem certL_offers {G : SimpleGraph V} {f : ℝ → ℝ} (hm : ∀ c i a, a.targets.Nonempty → h c i a ∈ a.targets) : Offers (sureQ h) (certL h G f) where
  lott := (certL_rule hm).lott
  ex c i a q _ _ hq := ⟨a, i, Same.rfl', trivial, fun k _ => by rw [show q = _ from hq]; rfl⟩
  all c i a t _ _ _ := ⟨_, rfl, fun _ _ => rfl⟩

theorem propL_offers {G : SimpleGraph V} {f : ℝ → ℝ} : Offers propQ (propL G f) where
  lott := prop_lott
  ex c i a q _ _ hq := ⟨a, i, Same.rfl', rfl, fun k _ => by rw [show q = _ from hq]; rfl⟩
  all c i a t _ _ _ := ⟨_, rfl, fun _ _ => rfl⟩

end

section
variable {n : ℕ} {φ φ' : ℝ → ℝ → ℝ} {G : SimpleGraph (Fin n)} {f : ℝ → ℝ} {γ : ℝ} {c : Config (Fin n)} {i : Fin n} {a a' : Attack (Fin n)}

/-- A lottery that depends on the loser and on the target set only (R9). -/
def lotQ (χ : Fin n → Finset (Fin n) → Fin n → ℝ) : Config (Fin n) → Fin n → Attack (Fin n) → Set (Fin n → ℝ) := fun _ i a => {χ i a.targets}

/-- The highest score, ties by a lottery (R10). -/
noncomputable def tieQ (φ : ℝ → ℝ → ℝ) (χ : Fin n → Finset (Fin n) → Fin n → ℝ) : Config (Fin n) → Fin n → Attack (Fin n) → Set (Fin n → ℝ) :=
  fun c i a => {fun k => if k ∈ best φ c a then χ i (best φ c a) k else 0}

/-- The highest score, the attacker names one of the tied rulers (R7 with the stake as score, R11). -/
noncomputable def pickQ (φ : ℝ → ℝ → ℝ) : Config (Fin n) → Fin n → Attack (Fin n) → Set (Fin n → ℝ) :=
  fun c _ a => {q | ∃ t ∈ best φ c a, q = fun k => if k = t then 1 else 0}

/-- The highest score, ties by the smallest name (R2 to R5). -/
noncomputable def topH (φ : ℝ → ℝ → ℝ) (c : Config (Fin n)) (i : Fin n) (a : Attack (Fin n)) : Fin n :=
  if h : (best φ c a).Nonempty then (best φ c a).min' h else i

/-! ### Scores on positive numbers extend to all numbers -/

/-- The two scores order positive armies and stakes in the same way. -/
def Alike (φ φ' : ℝ → ℝ → ℝ) : Prop := ∀ r r' x x', 0 < r → 0 < r' → 0 < x → 0 < x' → (φ' r x ≤ φ' r' x' ↔ φ r x ≤ φ r' x')

theorem valid_active (hv : a.Valid G c i) {j : Fin n} (hj : j ∈ a.targets) : j ∈ c.active := by
  obtain ⟨-, -, v, -, h, -⟩ := hv.nbr j hj
  exact mem_active.2 ⟨v, h⟩

theorem best_alike (h : Alike φ φ') (hc : Good c) (hv : a.Valid G c i) : best φ' c a = best φ c a :=
  filter_congr fun j hj => forall₂_congr fun t ht =>
    h _ _ _ _ (hc.pos t (valid_active hv ht)) (hc.pos j (valid_active hv hj)) (hv.pos t ht) (hv.pos j hj)

theorem best_same (e : Same a a') : best φ c a' = best φ c a := by
  unfold best
  rw [e.1]
  exact filter_congr fun j hj => forall₂_congr fun t ht => by rw [e.2 j hj, e.2 t ht]

/-- An order-preserving map of all real numbers onto the interval from -1 to 1. -/
noncomputable def squash (x : ℝ) : ℝ := x / (1 + |x|)

theorem squash_strict : StrictMono squash := by
  intro x y h
  show x / (1 + |x|) < y / (1 + |y|)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  rcases abs_cases x with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases abs_cases y with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h1, h3] <;> nlinarith

theorem squash_le {x y : ℝ} : squash x ≤ squash y ↔ x ≤ y := squash_strict.le_iff_le

theorem squash_bd (x : ℝ) : -1 < squash x ∧ squash x < 1 := by
  have h : 0 < 1 + |x| := by positivity
  constructor
  · show -1 < x / (1 + |x|)
    rw [lt_div_iff₀ h]; linarith [neg_abs_le x]
  · show x / (1 + |x|) < 1
    rw [div_lt_one h]; linarith [le_abs_self x]

/-- **A score that is up for positive armies and stakes is there the same as one that is up everywhere.** -/
theorem extend_up (h : UpP φ) : ∃ φ', Up φ' ∧ Alike φ φ' := by
  let g : ℝ → ℝ → ℝ := fun r x => if r ≤ 0 then squash r - squash x - 10 else if x ≤ 0 then squash r - squash x + 10 else squash (φ r x)
  have g1 : ∀ {r x}, r ≤ 0 → g r x = squash r - squash x - 10 := fun h => ite_eq_left h
  have g2 : ∀ {r x}, 0 < r → x ≤ 0 → g r x = squash r - squash x + 10 := fun h h' => (ite_eq_right (not_le.2 h)).trans (ite_eq_left h')
  have g3 : ∀ {r x}, 0 < r → 0 < x → g r x = squash (φ r x) := fun h h' => (ite_eq_right (not_le.2 h)).trans (ite_eq_right (not_le.2 h'))
  refine ⟨g, ⟨fun r r' x x' hr hx => ?_, fun r r' x x' hr hx => ?_⟩, fun r r' x x' hr hr' hx hx' => by rw [g3 hr hx, g3 hr' hx', squash_le]⟩
  · have b1 := squash_bd r; have b2 := squash_bd r'; have b3 := squash_bd x; have b4 := squash_bd x'
    have b5 := squash_bd (φ r x); have b6 := squash_bd (φ r' x')
    have m1 := squash_strict hr; have m2 := squash_strict hx
    rcases le_or_gt r' 0 with e1 | e1
    · rw [g1 e1]
      rcases le_or_gt r 0 with e2 | e2
      · rw [g1 e2]; linarith
      · rcases le_or_gt x 0 with e3 | e3
        · rw [g2 e2 e3]; linarith
        · rw [g3 e2 e3]; linarith
    · have e2 := e1.trans hr
      rcases le_or_gt x 0 with e3 | e3
      · rw [g2 e2 e3]
        rcases le_or_gt x' 0 with e4 | e4
        · rw [g2 e1 e4]; linarith
        · rw [g3 e1 e4]; linarith
      · rw [g3 e2 e3, g3 e1 (e3.trans hx)]; exact squash_strict (h.1 _ _ _ _ e1 e3 hr hx)
  · have b1 := squash_bd r; have b2 := squash_bd r'; have b3 := squash_bd x; have b4 := squash_bd x'
    have b5 := squash_bd (φ r x); have b6 := squash_bd (φ r' x')
    have m1 := squash_le.2 hr; have m2 := squash_le.2 hx
    rcases le_or_gt r 0 with e1 | e1
    · rw [g1 e1]
      rcases le_or_gt r' 0 with e2 | e2
      · rw [g1 e2]; linarith
      · rcases le_or_gt x' 0 with e3 | e3
        · rw [g2 e2 e3]; linarith
        · rw [g3 e2 e3]; linarith
    · have e2 := e1.trans_le hr
      rcases le_or_gt x' 0 with e3 | e3
      · rw [g2 e2 e3]
        rcases le_or_gt x 0 with e4 | e4
        · rw [g2 e1 e4]; linarith
        · rw [g3 e1 e4]; linarith
      · rw [g3 e2 e3, g3 e1 (e3.trans_le hx)]; exact squash_le.2 (h.2 _ _ _ _ e1 e3 hr hx)

/-- The same for a score that is down. -/
theorem extend_down (h : DownP φ) : ∃ φ', Down φ' ∧ Alike φ φ' := by
  obtain ⟨g, g1, g2⟩ := extend_up (φ := fun r x => -φ r x)
    ⟨fun r r' x x' h1 h2 h3 h4 => neg_lt_neg (h.1 r' r x' x h1 h2 h3 h4), fun r r' x x' h1 h2 h3 h4 => neg_le_neg (h.2 r' r x' x h1 h2 h3 h4)⟩
  exact ⟨fun r x => -g r x, ⟨fun r r' x x' h1 h2 => neg_lt_neg (g1.1 r' r x' x h1 h2), fun r r' x x' h1 h2 => neg_le_neg (g1.2 r' r x' x h1 h2)⟩,
    fun r r' x x' h1 h2 h3 h4 => neg_le_neg_iff.trans ((g2 r' r x' x h2 h1 h4 h3).trans neg_le_neg_iff)⟩

/-- The same for a score that is low. -/
theorem extend_low (h : LowP φ) : ∃ φ', SR06.Low φ' ∧ Alike φ φ' := by
  let g : ℝ → ℝ → ℝ := fun r x => if 0 < r ∧ 0 < x then squash (φ r x) else 10 - squash r - squash x
  have g1 : ∀ {r x}, 0 < r ∧ 0 < x → g r x = squash (φ r x) := fun h => ite_eq_left h
  have g2 : ∀ {r x}, ¬ (0 < r ∧ 0 < x) → g r x = 10 - squash r - squash x := fun h => ite_eq_right h
  refine ⟨g, fun r r' x x' hr hx => ?_, fun r r' x x' hr hr' hx hx' => by rw [g1 ⟨hr, hx⟩, g1 ⟨hr', hx'⟩, squash_le]⟩
  have b1 := squash_bd r; have b3 := squash_bd x; have b6 := squash_bd (φ r' x')
  have m1 := squash_strict hr; have m2 := squash_strict hx
  by_cases e : 0 < r ∧ 0 < x
  · rw [g1 e, g1 ⟨e.1.trans hr, e.2.trans hx⟩]; exact squash_strict (h _ _ _ _ e.1 e.2 hr hx)
  · rw [g2 e]
    by_cases e' : 0 < r' ∧ 0 < x'
    · rw [g1 e']; linarith
    · rw [g2 e']; linarith

/-! ### The games of the formalisation offer these distributions -/

theorem alike_refl : Alike φ φ := fun _ _ _ _ _ _ _ _ => Iff.rfl

theorem lotS_offers {χ : Fin n → Finset (Fin n) → Fin n → ℝ} (hχ : Dist χ) : Offers (lotQ χ) (lotS χ G f) where
  lott := (lotS_rule hχ).lott
  ex c i a q _ _ hq := ⟨a, i, Same.rfl', trivial, fun k _ => by rw [show q = _ from hq]; rfl⟩
  all c i a t _ _ _ := ⟨_, rfl, fun _ _ => rfl⟩

theorem gameC_offers {χ : Fin n → Finset (Fin n) → Fin n → ℝ} (hχ : Dist χ) (e : Alike φ φ') : Offers (tieQ φ χ) (gameC φ' χ G f) where
  lott := (gameC_rule hχ).lott
  ex c i a q hc hv hq := ⟨a, i, Same.rfl', trivial, fun k _ => by
    rw [show q = _ from hq]; show (if k ∈ best φ' c a then χ i (best φ' c a) k else 0) = _; rw [best_alike e hc hv]⟩
  all c i a t hc hv _ := ⟨_, rfl, fun k _ => by show (if k ∈ best φ' c a then χ i (best φ' c a) k else 0) = _; rw [best_alike e hc hv]⟩

theorem gameA_offers (e : Alike φ φ') : Offers (pickQ φ) (gameA φ' G f) where
  lott := gameA_rule.lott
  ex c i a q hc hv hq := by
    obtain ⟨t, ht, rfl⟩ := hq
    rw [← best_alike e hc hv] at ht
    exact ⟨a, t, Same.rfl', ht, fun k _ => ite_eq_left ht⟩
  all c i a t hc hv ht := by
    have ht : t ∈ best φ' c a := ht
    exact ⟨_, ⟨t, best_alike e hc hv ▸ ht, rfl⟩, fun k _ => ite_eq_left ht⟩

theorem maxL_offers : Offers (pickQ fun _ x => x) (maxL G f) where
  lott := max_lott
  ex c i a q _ _ hq := by
    obtain ⟨t, ht, rfl⟩ := hq
    exact ⟨a, t, Same.rfl', mem_filter.1 ht, fun _ _ => rfl⟩
  all c i a t _ _ ht := ⟨_, ⟨t, mem_filter.2 ht, rfl⟩, fun _ _ => rfl⟩

theorem topH_mem (c : Config (Fin n)) (i : Fin n) (a : Attack (Fin n)) (ha : a.targets.Nonempty) : topH φ c i a ∈ best φ c a := by
  unfold topH; rw [dite_eq_left (best_ne c a ha)]; exact min'_mem _ _

theorem topH_same (c : Config (Fin n)) (i : Fin n) (a a' : Attack (Fin n)) (e : Same a a') : topH φ c i a' = topH φ c i a := by
  unfold topH; simp only [best_same e]

/-- R2 to R6 with ties by the smallest name satisfy the hypotheses of C09 (iii), with `τ = min`. -/
theorem topH_score (hu : UnitP φ) : TopScore φ min G (topH φ) where
  top c i a _ hv := (mem_filter.1 (topH_mem c i a hv.nonempty)).2
  tie c i a x y hc hv hxy e hs := (gameB_score (φ := φ) (G := G) (f := id)).tie c i a x y hxy e hs
  unit t ht c i a hc hv := by
    have : best φ (sc t c) (sa t a) = best φ c a := by
      refine filter_congr fun j hj => forall₂_congr fun s hs => ?_
      exact hu t ht _ _ _ _ (hc.pos s (valid_active hv hs)) (hc.pos j (valid_active hv hj)) (hv.pos s hs) (hv.pos j hj)
    unfold topH; simp only [this]

end

end SP01
