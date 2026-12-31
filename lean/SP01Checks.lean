/- SP01Checks: the hypotheses of the theorems in `SP01Paper` can be met, and they are weaker than those in `SP01Statements`.

* `paper_*`: for every rule and every map the game of the paper, with nothing written down for rulers who are not attacked, offers what the
  rule says.  So `Guarantee`, `FailsOpen` and `FailsSimplex` are never statements about an empty class of games.
* `markov_ok`: the definitions of Markov perfect equilibrium with labels are not empty.
* `partial_score`: a score that is up and unit-free for positive armies and stakes, and up but not unit-free on all real numbers. -/
import SP01Paper

open Finset

namespace SP01

open SR01 SR04 SR06 SR03.Mix
open SR01 (tullock)

section
variable {n : ℕ} {φ : ℝ → ℝ → ℝ} {G : SimpleGraph (Fin n)} {f : ℝ → ℝ} {χ : Fin n → Finset (Fin n) → Fin n} {ξ : Fin n → Finset (Fin n) → Fin n → ℝ}

theorem paper_R1 (hχ : Choice χ) : Offers (sureQ fun _ i a => χ i a.targets) (onT (certL (fun _ i a => χ i a.targets) G f)) :=
  (nameH_offers hχ G).onT (certL_onTargets fun _ i a a' e => by show χ i a'.targets = χ i a.targets; rw [e.1])

theorem paper_R2_R6 : Offers (sureQ (topH φ)) (onT (certL (topH φ) G f)) :=
  (certL_offers fun c i a h => (mem_filter.1 (topH_mem c i a h)).1).onT (certL_onTargets topH_same)

theorem paper_R7 : Offers (pickQ fun _ x => x) (onT (maxL G f)) :=
  maxL_offers.onT ⟨fun _ _ a a' t _ _ e ht => ⟨e.1.symm ▸ ht.1, fun k hk => by
    have hk : k ∈ a.targets := e.1 ▸ hk
    rw [e.2 k hk, e.2 t ht.1]; exact ht.2 k hk⟩, fun _ _ _ _ _ _ _ _ _ _ _ => rfl⟩

theorem paper_R8 : Offers propQ (onT (propL G f)) :=
  propL_offers.onT ⟨fun _ _ _ _ _ _ _ _ ht => ht, fun _ _ a a' _ _ _ e _ k hk => by
    show a'.stake k / ∑ j ∈ a'.targets, a'.stake j = a.stake k / ∑ j ∈ a.targets, a.stake j
    rw [e.1, e.2 k hk, sum_congr rfl e.2]⟩

theorem paper_R9 (hξ : Dist ξ) : Offers (lotQ ξ) (onT (lotS ξ G f)) :=
  (lotS_offers hξ).onT ⟨fun _ _ _ _ _ _ _ _ _ => trivial, fun _ i a a' _ _ _ e _ k _ => by show ξ i a'.targets k = ξ i a.targets k; rw [e.1]⟩

theorem paper_R10 (hξ : Dist ξ) : Offers (tieQ φ ξ) (onT (gameC φ ξ G f)) :=
  (gameC_offers hξ alike_refl).onT ⟨fun _ _ _ _ _ _ _ _ _ => trivial, fun c i a a' _ _ _ e _ k _ => by
    show (if k ∈ best φ c a' then ξ i (best φ c a') k else 0) = if k ∈ best φ c a then ξ i (best φ c a) k else 0; rw [best_same e]⟩

theorem paper_R11 : Offers (pickQ φ) (onT (gameA φ G f)) :=
  (gameA_offers alike_refl).onT ⟨fun c _ a a' t _ _ e ht => by show t ∈ best φ c a'; rw [best_same e]; exact ht, fun c _ a a' t _ _ e _ k _ => by
    show (if t ∈ best φ c a' then (if k = t then (1:ℝ) else 0) else if H : (best φ c a').Nonempty then (if k = H.choose then 1 else 0) else 0) =
      if t ∈ best φ c a then (if k = t then (1:ℝ) else 0) else if H : (best φ c a).Nonempty then (if k = H.choose then 1 else 0) else 0
    simp only [best_same e]⟩

/-- **A score with a definition for negative armies that spoils the unit of measurement there.**  It is up on all real numbers, and unit-free
for positive armies and stakes, but not on all real numbers.  `C09_score` does not apply to it; `R2_R6_boundary` does. -/
theorem partial_score : ∃ φ : ℝ → ℝ → ℝ, Up φ ∧ UpP φ ∧ UnitP φ ∧ ¬ SR06.Unit φ := by
  let g : ℝ → ℝ := fun r => if 0 < r then r else r ^ 3 + r
  have g1 : ∀ {r}, 0 < r → g r = r := fun h => ite_eq_left h
  have g2 : ∀ {r}, r ≤ 0 → g r = r ^ 3 + r := fun h => ite_eq_right (not_lt.2 h)
  have hg : StrictMono g := by
    intro r r' h
    rcases le_or_gt r' 0 with e | e
    · rw [g2 e, g2 (h.le.trans e)]
      nlinarith [sq_nonneg (r + r'), sq_nonneg r, sq_nonneg r', mul_pos (sub_pos.2 h) (sub_pos.2 h)]
    · rw [g1 e]
      rcases le_or_gt r 0 with e' | e'
      · rw [g2 e']; nlinarith [sq_nonneg r, mul_nonneg_of_nonpos_of_nonpos e' e']
      · rw [g1 e']; exact h
  have hu : Up fun r x => g r - x := ⟨fun r r' x x' h h' => by have := hg h; linarith, fun r r' x x' h h' => by have := hg.monotone h; linarith⟩
  refine ⟨fun r x => g r - x, hu, up_pos hu, fun t ht r r' x x' h1 h2 _ _ => ?_, fun h => ?_⟩
  · show g (t * r) - t * x ≤ g (t * r') - t * x' ↔ g r - x ≤ g r' - x'
    rw [g1 h1, g1 h2, g1 (mul_pos ht h1), g1 (mul_pos ht h2), ← mul_sub, ← mul_sub, mul_le_mul_iff_right₀ ht]
  · have := (h (1 / 2) (by norm_num) (-1) 0 0 (3 / 2)).2
    have e1 : g (-1) = -2 := by rw [g2 (by norm_num)]; norm_num
    have e2 : g 0 = 0 := by rw [g2 le_rfl]; norm_num
    have e3 : g (1 / 2 * -1) = -5 / 8 := by rw [g2 (by norm_num)]; norm_num
    have e4 : g (1 / 2 * 0) = 0 := by rw [mul_zero, e2]
    simp only [e1, e2, e3, e4] at this
    norm_num at this

/-- **The notions of Markov perfect equilibrium with labels can be met**: with one ruler, waiting is an equilibrium of each kind. -/
theorem markov_ok (L : LModel (Fin 1)) (r : Fin 1 → ℝ) : ∃ s, IsMPEA L (start r) s ∧ NoBetterPlan L (start r) (pur s) := by
  have nil : ∀ (c : Config (Fin 1)) (i : Fin 1) (l : List (Act (Fin 1))), VP L i c l → l = [] := by
    intro c i l h
    cases l with
    | nil => rfl
    | cons b l =>
      obtain ⟨j, hj⟩ := h.1.nonempty
      exact absurd (Subsingleton.elim i j) (h.1.nbr j hj).1
  have em : ∀ (s s' : ProfA (Fin 1)), FeasA L (start r) s → FeasA L (start r) s' → ∀ φ c P, ReachA L (start r) c → EmA L (pur s) φ c P = EmA L (pur s') φ c P := by
    intro s s' f f' φ
    refine state_ind fun c P _ ih hr => ?_
    by_cases hd : c.active \ P = ∅
    · rw [EmA_done hd, EmA_done hd]
    · rw [EmA_avg (fun i hi hiP => pur_feas f c hr P i hi hiP) hd, EmA_avg (fun i hi hiP => pur_feas f' c hr P i hi hiP) hd]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      obtain ⟨hi, hiP⟩ := mem_sdiff.1 hi
      show (LotA.sure _).mean _ = (LotA.sure _).mean _
      rw [LotA.sure_mean, LotA.sure_mean, nil c i _ (f c hr P i hi hiP), nil c i _ (f' c hr P i hi hiP)]
      show (if [] = [] then _ else _) = if [] = [] then _ else _
      rw [ite_eq_left rfl, ite_eq_left rfl]; exact ih i hi hiP hr
  have f : FeasA L (start r) fun _ _ _ => [] := fun _ _ _ _ _ _ => trivial
  refine ⟨fun _ _ _ => [], ⟨f, fun i s' f' _ c hr P _ _ _ => (em _ _ f' f _ c P hr).le⟩, one_pure.2 ⟨f, fun c _ P _ i _ _ l hl => ?_⟩⟩
  rw [nil c i l hl]

end

end SP01
