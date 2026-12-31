/- SP01Paper: C08, C09, C10, C17 and the rules R7 and R8 of C11 for the games of the paper.

The theorems in `SP01Statements` are about one game for each rule and each map.  Here the same results are stated for every game with the rule:
any labels, with or without entries for rulers who are not attacked (`Offers`, `SP01Offer`), scores on positive armies and stakes only.
`Guarantee`, `FailsOpen` and `FailsSimplex` are the three properties in the summary of the results.
Nothing in `SP01Statements` is changed; all proofs go back to it or to `SR06RX.open_none`. -/
import SP01Offer

open Finset

namespace SP01

open SR01 SR04 SR06 SR03.Mix
open SR01 (tullock)

section
variable {n : ℕ} {γ : ℝ} {f : ℝ → ℝ} {Q : Config (Fin n) → Fin n → Attack (Fin n) → Set (Fin n → ℝ)} {φ : ℝ → ℝ → ℝ}

/-- **The rule guarantees equilibrium for `n` rulers**: every game with the rule, on every connected map and for all positive armies, has a pure subgame
perfect equilibrium with memory. -/
def Guarantee (n : ℕ) (Q : Config (Fin n) → Fin n → Attack (Fin n) → Set (Fin n → ℝ)) (f : ℝ → ℝ) : Prop :=
  ∀ (L : LModel (Fin n)) (r : Fin n → ℝ), Offers Q L → L.f = f → L.G.Connected → (∀ v, 0 < r v) → ∃ σ, SR06.IsSPE L (start r, ∅) σ

/-- **The failure is open in full dimension**, and on the open set there is no Markov perfect equilibrium either, pure or mixed. -/
def FailsOpen (n : ℕ) (Q : Config (Fin n) → Fin n → Attack (Fin n) → Set (Fin n → ℝ)) (f : ℝ → ℝ) : Prop :=
  ∃ G : SimpleGraph (Fin n), G.Connected ∧ ∃ O : Set (Fin n → ℝ), IsOpen O ∧ O.Nonempty ∧ ∀ r ∈ O, (∀ v, 0 < r v) ∧
    ∀ L : LModel (Fin n), Offers Q L → L.G = G → L.f = f →
      NoEquilibrium L (start r)

/-- **The failure is open in the simplex** of armies with total 1. -/
def FailsSimplex (n : ℕ) (Q : Config (Fin n) → Fin n → Attack (Fin n) → Set (Fin n → ℝ)) (f : ℝ → ℝ) : Prop :=
  ∃ G : SimpleGraph (Fin n), G.Connected ∧ ∃ O : Set (Fin n → ℝ), IsOpen O ∧ (∃ r ∈ O, (∀ v, 0 < r v) ∧ ∑ v, r v = 1) ∧
    ∀ r ∈ O, (∀ v, 0 < r v) → ∑ v, r v = 1 → ∀ L : LModel (Fin n), Offers Q L → L.G = G → L.f = f → ¬ ∃ σ, SR06.IsSPE L (start r, ∅) σ

theorem tullock_pos (x : ℝ) (hx : 0 < x) : 0 < tullock γ x := by rw [tullock_app]; exact Real.rpow_pos_of_pos hx _

/-- One game for each map decides for all games with the rule. -/
theorem guarantee_iff (K : SimpleGraph (Fin n) → LModel (Fin n)) (hK : ∀ G, Offers Q (K G)) (hG : ∀ G, (K G).G = G) (hf : ∀ G, (K G).f = f) (h0 : ∀ x, 0 < x → 0 < f x) :
    Guarantee n Q f ↔ ∀ (G : SimpleGraph (Fin n)) (r : Fin n → ℝ), G.Connected → (∀ v, 0 < r v) → ∃ σ, SR06.IsSPE (K G) (start r, ∅) σ := by
  refine ⟨fun H G r h1 h2 => H (K G) r (hK G) (hf G) ((hG G).symm ▸ h1) h2, fun H L r h1 h2 h3 h4 => ?_⟩
  exact (offers_spe h1 (hK L.G) (hG L.G) ((hf L.G).trans h2.symm) (by rw [h2]; exact h0) (Good.start h4)).2 (H L.G r h3 h4)

theorem fails_simplex (K : SimpleGraph (Fin n) → LModel (Fin n)) (hK : ∀ G, Offers Q (K G)) (hG : ∀ G, (K G).G = G) (hf : ∀ G, (K G).f = f) (h0 : ∀ x, 0 < x → 0 < f x)
    (H : ∃ G : SimpleGraph (Fin n), G.Connected ∧ ∃ O : Set (Fin n → ℝ), IsOpen O ∧ (∃ r ∈ O, (∀ v, 0 < r v) ∧ ∑ v, r v = 1) ∧
      ∀ r ∈ O, (∀ v, 0 < r v) → ∑ v, r v = 1 → ¬ ∃ σ, SR06.IsSPE (K G) (start r, ∅) σ) : FailsSimplex n Q f := by
  obtain ⟨G, h1, O, h2, h3, h4⟩ := H
  refine ⟨G, h1, O, h2, h3, fun r a b c L e1 e2 e3 k => h4 r a b c ?_⟩
  exact (offers_spe e1 (hK G) ((hG G).trans e2.symm) ((hf G).trans e3.symm) (by rw [e3]; exact h0) (Good.start b)).1 k

/-- A rule that fails somewhere for `n` rulers gives no guarantee. -/
theorem FailsOpen.not (H : FailsOpen n Q f) (K : SimpleGraph (Fin n) → LModel (Fin n)) (hK : ∀ G, Offers Q (K G)) (hG : ∀ G, (K G).G = G) (hf : ∀ G, (K G).f = f) :
    ¬ Guarantee n Q f := by
  obtain ⟨G, h1, O, -, ⟨r, hr⟩, h4⟩ := H
  obtain ⟨a, b⟩ := h4 r hr
  exact fun g => (b (K G) (hK G) (hG G) (hf G)).spe (g (K G) r (hK G) (hf G) ((hG G).symm ▸ h1) a)

/-- Four rulers or fewer: every rule (C07). -/
theorem le_four {L : LModel (Fin n)} {r : Fin n → ℝ} (h0 : 0 < γ) (h1 : γ < 1) (hn : n ≤ 4) (R : SR06.Rule L) (hf : L.f = tullock γ) (hG : L.G.Connected) (hr : ∀ v, 0 < r v) :
    ∃ σ, SR06.IsSPE L (start r, ∅) σ :=
  C07_lottery R (hf ▸ ((⟨lotS_rule unif_dist, rfl, hG⟩ : Lx γ (lotS unif L.G (tullock γ))).reg h0 h1)) (hf ▸ tullock_poor h0 h1) hG (Good.start hr)
    ((card_le_univ _).trans (by simpa using hn))

/-! ### Rule R1: the heir depends on the loser and on the target set -/

variable {χ : Fin n → Finset (Fin n) → Fin n} {ξ : Fin n → Finset (Fin n) → Fin n → ℝ}

theorem nameH_offers (hχ : Choice χ) (G : SimpleGraph (Fin n)) : Offers (sureQ fun _ i a => χ i a.targets) (certL (fun _ i a => χ i a.targets) G f) :=
  certL_offers fun _ i a h => hχ i a.targets h

/-- C08 (ii) from a statement about the game with one heir. -/
theorem names_open (h0 : 0 < γ) (h1 : γ < 1) (hχ : Choice χ)
    (H : ∃ G : SimpleGraph (Fin n), G.Connected ∧ ∃ O : Set (Fin n → ℝ), IsOpen O ∧ O.Nonempty ∧ ∀ r ∈ O, (∀ v, 0 < r v) ∧ (¬ ∃ σ, SR03.IsSPE (gameS χ G (tullock γ)) (start r, ∅) σ) ∧
      (¬ ∃ σ, IsMixMPE (gameS χ G (tullock γ)) (start r) σ) ∧ ¬ ∃ s, IsMPE (gameS χ G (tullock γ)) (start r) s) : FailsOpen n (sureQ fun _ i a => χ i a.targets) (tullock γ) := by
  obtain ⟨G, hG, O, o1, o2, o3⟩ := H
  refine ⟨G, hG, O, o1, o2, fun r hr => ⟨(o3 r hr).1, fun L hL e1 e2 => ?_⟩⟩
  subst e1
  have N := hL.names (fun c i a _ hv => hχ i a.targets hv.nonempty) (fun c i a a' _ _ e => by show χ i a'.targets = χ i a.targets; rw [e.1])
  have nice := gameS_nice h0 h1 hχ hG
  have S : Sure L (gameS χ L.G (tullock γ)) := N.sure rfl e2 (fun _ _ _ => trivial) fun _ _ _ _ _ => rfl
  exact no_equilibrium S nice.heir N.lott nice.poor.pos (Good.start (o3 r hr).1) (o3 r hr).2

/-- **C08 (ii), rule R1.** -/
theorem R1_open (h0 : 0 < γ) (h1 : γ < 1) (hn : 5 ≤ n ∧ 1 / 2 ≤ γ ∨ 6 ≤ n) (hχ : Choice χ) : FailsOpen n (sureQ fun _ i a => χ i a.targets) (tullock γ) := by
  rcases hn with ⟨hn, h2⟩ | hn
  · exact names_open h0 h1 hχ (C08_open_half h0 h1 h2 hn hχ)
  · exact names_open h0 h1 hχ (C08_open_six h0 h1 hn hχ)

/-! ### Rule R9: a lottery that depends on the loser and on the target set -/

/-- **C10, rule R9: the equivalence.** -/
theorem R9_boundary (h0 : 0 < γ) (h1 : γ < 1) (hξ : Dist ξ) : Guarantee n (lotQ ξ) (tullock γ) ↔ n ≤ 4 :=
  (guarantee_iff (fun G => lotS ξ G (tullock γ)) (fun _ => lotS_offers hξ) (fun _ => rfl) (fun _ => rfl) tullock_pos).trans (C10_boundary h0 h1 hξ)

/-- **C10, rule R9: failure open in the simplex.** -/
theorem R9_open (h0 : 0 < γ) (h1 : γ < 1) (hn : 5 ≤ n ∧ 1 / 2 ≤ γ ∨ 6 ≤ n) (hξ : Dist ξ) : FailsSimplex n (lotQ ξ) (tullock γ) :=
  fails_simplex (fun G => lotS ξ G (tullock γ)) (fun _ => lotS_offers hξ) (fun _ => rfl) (fun _ => rfl) tullock_pos
    (by rcases hn with ⟨hn, h2⟩ | hn; exacts [C10_open_half h0 h1 h2 hn hξ, C10_open_six h0 h1 hn hξ])

/-- **C08 (i), rule R1: the equivalence** (R1 is R9 with probabilities 0 and 1). -/
theorem R1_boundary (h0 : 0 < γ) (h1 : γ < 1) (hχ : Choice χ) : Guarantee n (sureQ fun _ i a => χ i a.targets) (tullock γ) ↔ n ≤ 4 :=
  R9_boundary (ξ := fun i T k => if k = χ i T then 1 else 0) h0 h1
    ⟨fun i T k _ _ => by show (0:ℝ) ≤ if k = χ i T then 1 else 0; split_ifs <;> norm_num, fun i T hT => by
      show ∑ k ∈ T, (if k = χ i T then (1:ℝ) else 0) = 1; rw [sum_ite_eq' T, ite_eq_left (hχ i T hT)]⟩

/-! ### Rules R2 to R6: the highest score, one heir for certain -/

/-- **C09 (iii).**  `h` is any rule for one certain heir that satisfies `TopScore`. -/
theorem score_open_offers (h0 : 0 < γ) (h1 : γ < 1) (hn : 5 ≤ n) (hφ : UpP φ ∨ DownP φ) {τ : Fin n → Fin n → Fin n} (hτ : ∀ x y, x ≠ y → τ x y = x ∨ τ x y = y)
    (hs : ∀ x y, τ x y = τ y x) {h : Config (Fin n) → Fin n → Attack (Fin n) → Fin n} (S : ∀ G : SimpleGraph (Fin n), G.Connected → TopScore φ τ G h)
    (hm : ∀ (G : SimpleGraph (Fin n)) c i a, Good c → a.Valid G c i → h c i a ∈ a.targets)
    (hh : ∀ (G : SimpleGraph (Fin n)) c i a a', Good c → a.Valid G c i → Same a a' → h c i a' = h c i a) : FailsOpen n (sureQ h) (tullock γ) := by
  obtain ⟨G, hG, O, o1, o2, o3⟩ := score_open_labels h0 h1 hn hφ hτ hs
  exact ⟨G, hG, O, o1, o2, fun r hr => ⟨(o3 r hr).1, fun L hL e1 e2 => (o3 r hr).2 L h e1 e2 (hL.names (hm _) (hh _)) (S G hG)⟩⟩

/-- **R6 with any fixed symmetric choice at ties of two: the equivalence.**  With three or more tied rulers any fixed choice of one of them is allowed. -/
theorem R6_boundary (h0 : 0 < γ) (h1 : γ < 1) (hφ : UpP φ ∨ DownP φ) {τ : Fin n → Fin n → Fin n} (hτ : ∀ x y, x ≠ y → τ x y = x ∨ τ x y = y) (hs : ∀ x y, τ x y = τ y x)
    {h : Config (Fin n) → Fin n → Attack (Fin n) → Fin n} (S : ∀ G : SimpleGraph (Fin n), G.Connected → TopScore φ τ G h)
    (hm : ∀ (c : Config (Fin n)) (i : Fin n) (a : Attack (Fin n)), a.targets.Nonempty → h c i a ∈ a.targets)
    (hh : ∀ (G : SimpleGraph (Fin n)) c i a a', Good c → a.Valid G c i → Same a a' → h c i a' = h c i a) : Guarantee n (sureQ h) (tullock γ) ↔ n ≤ 4 := by
  constructor
  · intro H
    by_contra hn
    exact (score_open_offers h0 h1 (by omega) hφ hτ hs S (fun _ c i a _ hv => hm c i a hv.nonempty) hh).not (fun G => certL h G (tullock γ)) (fun _ => certL_offers hm)
      (fun _ => rfl) (fun _ => rfl) H
  · exact fun hn => (guarantee_iff (fun G => certL h G (tullock γ)) (fun _ => certL_offers hm) (fun _ => rfl) (fun _ => rfl) tullock_pos).2
      fun G r hG hr => le_four h0 h1 hn (certL_rule hm) rfl hG hr

/-- **C09 (iii) for ties by the smallest name**: rules R2 to R5, and R6 with this order. -/
theorem R2_R6_open (h0 : 0 < γ) (h1 : γ < 1) (hn : 5 ≤ n) (hφ : UpP φ ∨ DownP φ) (hu : UnitP φ) : FailsOpen n (sureQ (topH φ)) (tullock γ) := by
  have hm : ∀ (G : SimpleGraph (Fin n)) c i a, Good c → a.Valid G c i → topH φ c i a ∈ a.targets := fun _ c i a _ hv => (mem_filter.1 (topH_mem c i a hv.nonempty)).1
  exact score_open_offers h0 h1 hn hφ (τ := min) (fun x y _ => min_choice x y) min_comm (fun _ _ => topH_score hu) hm fun _ c i a a' _ _ e => topH_same c i a a' e

/-- **C09 (i): the equivalence** for unit-free opposed scores with ties by the smallest name. -/
theorem R2_R6_boundary (h0 : 0 < γ) (h1 : γ < 1) (hφ : UpP φ ∨ DownP φ) (hu : UnitP φ) : Guarantee n (sureQ (topH φ)) (tullock γ) ↔ n ≤ 4 :=
  R6_boundary h0 h1 hφ (τ := min) (fun x y _ => min_choice x y) min_comm (fun _ _ => topH_score hu) (fun c i a ha => (mem_filter.1 (topH_mem c i a ha)).1)
    fun _ c i a a' _ _ e => topH_same c i a a' e

/-- **The four rules R2 to R5**: the richest, the poorest, the largest stake, the smallest stake. -/
theorem R2_R5 (n : ℕ) (h0 : 0 < γ) (h1 : γ < 1) : ∀ φ ∈ ({fun r _ => r, fun r _ => -r, fun _ x => x, fun _ x => -x} : Set (ℝ → ℝ → ℝ)),
    (Guarantee n (sureQ (topH φ)) (tullock γ) ↔ n ≤ 4) ∧ (5 ≤ n → FailsOpen n (sureQ (topH φ)) (tullock γ)) := by
  rintro φ (rfl | rfl | rfl | rfl)
  · exact ⟨R2_R6_boundary h0 h1 (Or.inl (up_pos up_rich)) (unit_pos unit_army), fun hn => R2_R6_open h0 h1 hn (Or.inl (up_pos up_rich)) (unit_pos unit_army)⟩
  · exact ⟨R2_R6_boundary h0 h1 (Or.inr (down_pos down_poor)) (unit_pos unit_army'), fun hn => R2_R6_open h0 h1 hn (Or.inr (down_pos down_poor)) (unit_pos unit_army')⟩
  · exact ⟨R2_R6_boundary h0 h1 (Or.inr (down_pos down_large)) (unit_pos unit_stake), fun hn => R2_R6_open h0 h1 hn (Or.inr (down_pos down_large)) (unit_pos unit_stake)⟩
  · exact ⟨R2_R6_boundary h0 h1 (Or.inl (up_pos up_small)) (unit_pos unit_stake'), fun hn => R2_R6_open h0 h1 hn (Or.inl (up_pos up_small)) (unit_pos unit_stake')⟩

/-! ### Rules R7, R8, R10, R11 -/

theorem extend (hφ : UpP φ ∨ DownP φ) : ∃ φ', (Up φ' ∨ Down φ') ∧ Alike φ φ' := by
  rcases hφ with h | h
  · obtain ⟨g, g1, g2⟩ := extend_up h; exact ⟨g, Or.inl g1, g2⟩
  · obtain ⟨g, g1, g2⟩ := extend_down h; exact ⟨g, Or.inr g1, g2⟩

/-- **C09 (ii), rule R10: the equivalence.** -/
theorem R10_boundary (h0 : 0 < γ) (h1 : γ < 1) (hξ : Dist ξ) (hφ : UpP φ ∨ DownP φ) : Guarantee n (tieQ φ ξ) (tullock γ) ↔ n ≤ 4 := by
  obtain ⟨g, g1, g2⟩ := extend hφ
  exact (guarantee_iff (fun G => gameC g ξ G (tullock γ)) (fun _ => gameC_offers hξ g2) (fun _ => rfl) (fun _ => rfl) tullock_pos).trans (C09_draw h0 h1 hξ g1)

/-- **C09 (ii), rule R10: failure open in the simplex.** -/
theorem R10_open (h0 : 0 < γ) (h1 : γ < 1) (hn : 5 ≤ n) (hξ : Dist ξ) (hφ : UpP φ ∨ DownP φ) : FailsSimplex n (tieQ φ ξ) (tullock γ) := by
  obtain ⟨g, g1, g2⟩ := extend hφ
  exact fails_simplex (fun G => gameC g ξ G (tullock γ)) (fun _ => gameC_offers hξ g2) (fun _ => rfl) (fun _ => rfl) tullock_pos (C09_draw_open h0 h1 hn hξ g1)

/-- **C17 (i), rule R11: the equivalence.** -/
theorem R11_boundary (h0 : 0 < γ) (h1 : γ < 1) (hφ : LowP φ) : Guarantee n (pickQ φ) (tullock γ) ↔ n ≤ 4 := by
  obtain ⟨g, g1, g2⟩ := extend_low hφ
  exact (guarantee_iff (fun G => gameA g G (tullock γ)) (fun _ => gameA_offers g2) (fun _ => rfl) (fun _ => rfl) tullock_pos).trans (C17_boundary h0 h1 g1)

/-- **C17 (ii), rule R11: failure open in the simplex.** -/
theorem R11_open (h0 : 0 < γ) (h1 : γ < 1) (hn : 5 ≤ n) (h : 1 / 2 ≤ γ ∨ 6 ≤ n) (hφ : LowP φ) : FailsSimplex n (pickQ φ) (tullock γ) := by
  obtain ⟨g, g1, g2⟩ := extend_low hφ
  exact fails_simplex (fun G => gameA g G (tullock γ)) (fun _ => gameA_offers g2) (fun _ => rfl) (fun _ => rfl) tullock_pos (C17_open h0 h1 hn h g1)

/-- **Rule R8**, the lottery in proportion to the stakes, with any labels: every `n`, every map (connected or not), every regular contest function. -/
theorem R8_exists {L : LModel (Fin n)} {r : Fin n → ℝ} (H : Offers propQ L) (hf : SR06.Reg L.f) (hr : ∀ v, 0 < r v) : ∃ σ, SR06.IsSPE L (start r, ∅) σ :=
  (offers_spe H (propL_offers (G := L.G) (f := L.f)) rfl rfl hf.pos (Good.start hr)).2 (C11_proportional L.G hf hr)

/-- **Rule R7**, the largest stake inherits and the attacker names one of the largest: every `n`, every map, every regular contest function. -/
theorem R7_exists {L : LModel (Fin n)} {r : Fin n → ℝ} (H : Offers (pickQ fun _ x => x) L) (hf : SR06.Reg L.f) (hr : ∀ v, 0 < r v) : ∃ σ, SR06.IsSPE L (start r, ∅) σ :=
  (offers_spe H (maxL_offers (G := L.G) (f := L.f)) rfl rfl hf.pos (Good.start hr)).2 (C11_largest_named L.G hf hr)

end

end SP01
