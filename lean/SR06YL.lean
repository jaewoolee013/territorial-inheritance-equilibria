/- SR06YL: six or more rulers, **every** exponent: an earlier attack makes the two leaves equal, so the failure holds on an open set of armies. -/
import SR06YK

open Finset Filter Topology

namespace SR06

open Real SR01 SR03 SR03.Mix SR04 SR05

variable {γ : ℝ} {n : ℕ} {G : SimpleGraph (Fin n)} {e : Fin 5 → Fin n} {q : Fin n → Fin 5}

/-- Every ruler without a name belongs to the block of the centre and is a neighbour of the centre itself. -/
def Extra (G : SimpleGraph (Fin n)) (e : Fin 5 → Fin n) (q : Fin n → Fin 5) : Prop := G.Adj (e 4) (e 2) ∧ ∀ v, v ∉ univ.image e → q v = 4 ∧ G.Adj (e 4) v

theorem reach_mg (B : Blocks e q) {M : Model (Fin n)} (hall : ∀ c i a, M.allow c i a) (hx : Extra M.G e q) {r : Fin n → ℝ} (hr : ∀ v, 0 < r v) (E : Finset (Fin n)) :
    Disjoint E (univ.image e) → Reach M (start r) (mg e q (univ.image e ∪ E) r) := by
  induction E using Finset.induction_on with
  | empty => intro _; rw [union_empty, mg_start B r]; exact Reach.refl
  | insert v E hv ih =>
    intro hd
    rw [disjoint_insert_left] at hd
    obtain ⟨h1, h2⟩ := hx.2 v hd.1
    have := mg_step (D := univ.image e ∪ E) B hall hr subset_union_left (u := e 4) (v := v) (mem_union_left _ (mem_image_of_mem _ (mem_univ _)))
      (by rw [mem_union]; push Not; exact ⟨hd.1, hv⟩) (by rw [B.id, h1]) h2
    rw [union_insert]
    exact (ih hd.2).trans this

/-- **Tilting.** The centre attacks an extra ruler and the leaf `e 2`; he beats the first and loses the stake `δ` to the second. -/
theorem tilt (B : Blocks e q) {M : Model (Fin n)} (hall : ∀ c i a, M.allow c i a) (hx : Extra M.G e q) {r : Fin n → ℝ} (hr : ∀ v, 0 < r v) {z : Fin n} (hz : z ∉ univ.image e) {δ : ℝ}
    (d0 : 0 < δ) (d1 : δ < r (e 4)) : Reach M (start r) (up e q (start fun u => bsum q r u + (if u = 2 then δ else if u = 4 then -δ else 0))) := by
  obtain ⟨qz, az⟩ := hx.2 z hz
  have hD : univ.image e ∪ ((univ.erase z) \ univ.image e) = univ.erase z := by
    rw [union_sdiff_of_subset]
    intro v hv; exact mem_erase.2 ⟨fun h => hz (h ▸ hv), mem_univ _⟩
  have h1 := reach_mg B hall hx hr ((univ.erase z) \ univ.image e) sdiff_disjoint
  rw [hD] at h1
  refine h1.trans ?_
  set c1 := mg e q (univ.erase z) r with hc1
  have mz : ∀ v, v ∈ (univ.erase z : Finset (Fin n)) ↔ v ≠ z := fun v => by simp
  have nz : ∀ u, e u ≠ z := fun u h => hz (h ▸ mem_image_of_mem _ (mem_univ _))
  have ow : ∀ v, c1.owner v = if v = z then z else e (q v) := by
    intro v
    show (if v ∈ univ.erase z then e (q v) else v) = _
    by_cases h : v = z
    · rw [ite_eq_left h, ite_eq_right (by rw [mz]; exact fun k => k h), h]
    · rw [ite_eq_right h, ite_eq_left ((mz v).2 h)]
  set S : Fin 5 → ℝ := fun u => ∑ w ∈ univ.erase z with q w = u, r w with hS
  have rs : ∀ w, c1.res w = if w = z then r z else if e (q w) = w then S (q w) else 0 := by
    intro w
    show (if w ∈ univ.erase z then (if e (q w) = w then ∑ v ∈ univ.erase z with q v = q w, r v else 0) else r w) = _
    by_cases h : w = z
    · rw [ite_eq_left h, ite_eq_right (by rw [mz]; exact fun k => k h), h]
    · rw [ite_eq_right h, ite_eq_left ((mz w).2 h)]
  have bS : ∀ u, bsum q r u = S u + if u = 4 then r z else 0 := by
    intro u
    have : (univ.filter fun v => q v = u) = if u = 4 then insert z ((univ.erase z).filter fun v => q v = u) else (univ.erase z).filter fun v => q v = u := by
      split_ifs with h
      · ext v; by_cases k : v = z
        · simp [k, qz, h]
        · simp [k]
      · ext v; by_cases k : v = z
        · simp [k, qz]; exact fun h' => h h'.symm
        · simp [k]
    unfold bsum; rw [this]
    split_ifs with h
    · rw [sum_insert (by simp), add_comm]
    · rw [add_zero]
  have S4 : r (e 4) ≤ S 4 := by
    refine single_le_sum (f := r) (fun w _ => (hr w).le) ?_
    simp [nz, B.id]
  have re : ∀ u, c1.res (e u) = S u := fun u => by rw [rs, ite_eq_right (nz u), B.id, ite_eq_left rfl]
  have oe : ∀ u, c1.owner (e u) = e u := fun u => by rw [ow, ite_eq_right (nz u), B.id]
  have oz : c1.owner z = z := by rw [ow, ite_eq_left rfl]
  have n42 : e 4 ≠ e 2 := fun h => absurd (B.inj h) (by decide)
  let a : Attack (Fin n) := ⟨{z, e 2}, fun w => if w = z then S 4 - δ else δ⟩
  have va : a.Valid M.G c1 (e 4) := by
    refine ⟨mem_image.2 ⟨e 4, mem_univ _, oe 4⟩, ⟨z, by simp [a]⟩, fun j hj => ?_, fun j hj => ?_, ?_⟩
    · simp only [a, mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact ⟨nz 4, e 4, _, oe 4, oz, az⟩
      · exact ⟨n42, e 4, e 2, oe 4, oe 2, hx.1⟩
    · show 0 < (if j = z then S 4 - δ else δ)
      split_ifs <;> linarith
    · show ∑ w ∈ ({z, e 2} : Finset (Fin n)), (if w = z then S 4 - δ else δ) = c1.res (e 4)
      rw [sum_pair (nz 2).symm, ite_eq_left rfl, ite_eq_right (nz 2), re]; ring
  have key : after M c1 (e 4) a {z} = up e q (start fun u => bsum q r u + (if u = 2 then δ else if u = 4 then -δ else 0)) := by
    apply Config.ext
    · funext x
      show (if c1.owner x ∈ ({z} : Finset (Fin n)) then e 4 else if ({z} : Finset (Fin n)) = ∅ ∧ _ then _ else c1.owner x) = e (q x)
      by_cases h : x = z
      · rw [h, oz, ite_eq_left (mem_singleton_self _), qz]
      · have o : c1.owner x = e (q x) := by rw [ow, ite_eq_right h]
        rw [ite_eq_right (by rw [o, mem_singleton]; exact nz _), ite_eq_right (fun h => (singleton_nonempty z).ne_empty h.1), o]
    · funext w
      show (if w = e 4 then ∑ k ∈ ({z} : Finset (Fin n)), (a.stake k + c1.res k) else if w ∈ ({z} : Finset (Fin n)) then 0
        else if w ∈ ({z, e 2} : Finset (Fin n)) then c1.res w + a.stake w else c1.res w)
        = if e (q w) = w then bsum q r (q w) + (if q w = 2 then δ else if q w = 4 then -δ else 0) else 0
      by_cases h4 : w = e 4
      · rw [ite_eq_left h4, sum_singleton, h4, B.id, ite_eq_left rfl, ite_eq_right (by decide), ite_eq_left rfl, bS, ite_eq_left rfl, rs, ite_eq_left rfl]
        show (if z = z then S 4 - δ else δ) + r z = _
        rw [ite_eq_left rfl]; ring
      rw [ite_eq_right h4]
      by_cases hwz : w = z
      · rw [hwz, ite_eq_left (mem_singleton_self _), ite_eq_right (nz _)]
      rw [ite_eq_right (by rw [mem_singleton]; exact hwz), rs, ite_eq_right hwz]
      by_cases h2 : w = e 2
      · rw [ite_eq_left (by rw [h2]; simp), h2, B.id, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, bS, ite_eq_right (by decide)]
        show S 2 + (if e 2 = z then S 4 - δ else δ) = _
        rw [ite_eq_right (nz 2)]; ring
      rw [ite_eq_right (by simp [hwz, h2])]
      by_cases hw : e (q w) = w
      · have n4 : q w ≠ 4 := fun h => h4 (by rw [← hw, h])
        have n2 : q w ≠ 2 := fun h => h2 (by rw [← hw, h])
        rw [ite_eq_left hw, ite_eq_left hw, ite_eq_right n2, ite_eq_right n4, bS, ite_eq_right n4]; ring
      · rw [ite_eq_right hw, ite_eq_right hw]
  rw [← key]
  exact Reach.step Reach.refl va (hall _ _ _) (by simp [a])

end SR06
