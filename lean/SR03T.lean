/- SR03T: from five blocks to maps with any number of vertices. -/
import SR02Fav
import SR02Four
import SR01Claims
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import SR01Line
import SR02Exist4
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Order.IntermediateValue
import SR02Lift

open Finset Filter Topology

namespace SR03

open SR01
variable {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] {e : U → V} {q : V → U} {M : Model V}

/-- The state in which the vertices of `D` are already united in their blocks. -/
noncomputable def mg (e : U → V) (q : V → U) (D : Finset V) (r : V → ℝ) : Config V :=
  ⟨fun v => if v ∈ D then e (q v) else v,
    fun w => if w ∈ D then (if e (q w) = w then ∑ v ∈ D with q v = q w, r v else 0) else r w⟩

/-- Resources of the blocks. -/
def bsum (q : V → U) (r : V → ℝ) (u : U) : ℝ := ∑ v with q v = u, r v

theorem mg_start (B : Blocks e q) (r : V → ℝ) : mg e q (univ.image e) r = start r := by
  have h : ∀ v ∈ univ.image e, e (q v) = v := by
    intro v hv
    obtain ⟨u, -, rfl⟩ := mem_image.1 hv
    rw [B.id]
  apply Config.ext
  · funext v
    show (if v ∈ univ.image e then e (q v) else v) = v
    split_ifs with hv
    · exact h v hv
    · rfl
  · funext w
    show (if w ∈ univ.image e then (if e (q w) = w then ∑ v ∈ univ.image e with q v = q w, r v else 0) else r w) = r w
    split_ifs with hw hw'
    · have : (univ.image e).filter (fun v => q v = q w) = {w} := by
        ext v
        simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hv, h2⟩; rw [← h v hv, h2, hw']
        · rintro rfl; exact ⟨hw, rfl⟩
      rw [this, sum_singleton]
    · exact absurd (h w hw) hw'
    · rfl

theorem mg_univ (r : V → ℝ) : mg e q univ r = up e q (start (bsum q r)) := by
  apply Config.ext
  · funext v; simp only [mg, up, start, mem_univ, ite_true, id]
  · funext w; simp only [mg, up, start, mem_univ, ite_true, bsum]

/-- One conquest inside a block. -/
theorem mg_step (B : Blocks e q) (hall : ∀ c i a, M.allow c i a) {r : V → ℝ} (hr : ∀ v, 0 < r v) {D : Finset V}
    (hD : univ.image e ⊆ D) {u v : V} (hu : u ∈ D) (hv : v ∉ D) (huv : q u = q v) (hadj : M.G.Adj u v) :
    Reach M (mg e q D r) (mg e q (insert v D) r) := by
  set i := e (q v) with hi
  have iD : i ∈ D := hD (mem_image_of_mem _ (mem_univ _))
  have iv : i ≠ v := fun h => hv (h ▸ iD)
  have qi : q i = q v := B.id _
  have ei : e (q i) = i := by rw [qi]
  have ri : (mg e q D r).res i = ∑ w ∈ D with q w = q v, r w := by
    show (if i ∈ D then (if e (q i) = i then ∑ w ∈ D with q w = q i, r w else 0) else r i) = _
    rw [ite_eq_left iD, ite_eq_left ei, qi]
  have rv : (mg e q D r).res v = r v := by show (if v ∈ D then _ else r v) = _; rw [ite_eq_right hv]
  have pos : 0 < ∑ w ∈ D with q w = q v, r w :=
    sum_pos (fun w _ => hr w) ⟨u, mem_filter.2 ⟨hu, huv⟩⟩
  have ou : (mg e q D r).owner u = i := by show (if u ∈ D then _ else u) = _; rw [ite_eq_left hu, huv]
  have ov : (mg e q D r).owner v = v := by show (if v ∈ D then _ else v) = _; rw [ite_eq_right hv]
  let a : Attack V := ⟨{v}, fun _ => ∑ w ∈ D with q w = q v, r w⟩
  have va : a.Valid M.G (mg e q D r) i := by
    refine ⟨mem_image.2 ⟨u, mem_univ _, ou⟩, singleton_nonempty _, fun j hj => ?_, fun j _ => pos, ?_⟩
    · rw [mem_singleton.1 hj]; exact ⟨iv, u, v, ou, ov, hadj⟩
    · show ∑ _j ∈ ({v} : Finset V), (∑ w ∈ D with q w = q v, r w) = _
      rw [sum_singleton, ri]
  have key : after M (mg e q D r) i a {v} = mg e q (insert v D) r := by
    have own : ∀ x, (mg e q D r).owner x = v ↔ x = v := by
      intro x
      show (if x ∈ D then e (q x) else x) = v ↔ _
      split_ifs with hx
      · refine ⟨fun h => absurd (h ▸ hD (mem_image_of_mem _ (mem_univ _))) hv, fun h => absurd (h ▸ hx) hv⟩
      · rfl
    apply Config.ext
    · funext x
      show (if (mg e q D r).owner x ∈ ({v} : Finset V) then i else if ({v} : Finset V) = ∅ ∧ _ then _ else (mg e q D r).owner x)
        = if x ∈ insert v D then e (q x) else x
      by_cases hx : x = v
      · subst hx
        rw [ite_eq_left (by rw [ov]; exact mem_singleton_self _), ite_eq_left (mem_insert_self _ _)]
      · rw [ite_eq_right (by rw [mem_singleton, own]; exact hx), ite_eq_right (fun h => (singleton_nonempty v).ne_empty h.1)]
        show (if x ∈ D then e (q x) else x) = _
        by_cases h2 : x ∈ D
        · rw [ite_eq_left h2, ite_eq_left (mem_insert_of_mem h2)]
        · rw [ite_eq_right h2, ite_eq_right (by rw [mem_insert]; push Not; exact ⟨hx, h2⟩)]
    · funext w
      show (if w = i then ∑ k ∈ ({v} : Finset V), (a.stake k + (mg e q D r).res k) else if w ∈ ({v} : Finset V) then 0
        else if w ∈ ({v} : Finset V) then (mg e q D r).res w + a.stake w else (mg e q D r).res w)
        = if w ∈ insert v D then (if e (q w) = w then ∑ x ∈ insert v D with q x = q w, r x else 0) else r w
      have ins : ∀ z, q z = q v → ∑ x ∈ insert v D with q x = q z, r x = r v + ∑ x ∈ D with q x = q v, r x := by
        intro z hz
        rw [hz, filter_insert, ite_eq_left rfl, sum_insert (fun h => hv (mem_filter.1 h).1)]
      by_cases hwi : w = i
      · rw [hwi, ite_eq_left rfl, sum_singleton, rv, ite_eq_left (mem_insert_of_mem iD), ite_eq_left ei, ins i qi, add_comm]
      · rw [ite_eq_right hwi]
        by_cases hwv : w = v
        · rw [hwv, ite_eq_left (mem_singleton_self _), ite_eq_left (mem_insert_self _ _), ite_eq_right iv]
        · rw [ite_eq_right (by rw [mem_singleton]; exact hwv), ite_eq_right (by rw [mem_singleton]; exact hwv)]
          show (if w ∈ D then (if e (q w) = w then ∑ x ∈ D with q x = q w, r x else 0) else r w) = _
          by_cases h2 : w ∈ D
          · rw [ite_eq_left h2, ite_eq_left (mem_insert_of_mem h2)]
            by_cases h3 : e (q w) = w
            · have h4 : q v ≠ q w := fun h => hwi (by rw [← h3, ← h])
              rw [ite_eq_left h3, ite_eq_left h3, filter_insert, ite_eq_right h4]
            · rw [ite_eq_right h3, ite_eq_right h3]
          · rw [ite_eq_right h2, ite_eq_right (by rw [mem_insert]; push Not; exact ⟨hwv, h2⟩)]
  rw [← key]
  exact Reach.step Reach.refl va (hall _ _ _) (Subset.refl _)

/-- **Blocks form.**  If the blocks are connected, the state with united blocks is reached from the start. -/
theorem reach_blocks (B : Blocks e q) (hall : ∀ c i a, M.allow c i a)
    (hc : ∀ u, (M.G.induce {v | q v = u}).Preconnected) {r : V → ℝ} (hr : ∀ v, 0 < r v) :
    Reach M (start r) (up e q (start (bsum q r))) := by
  rw [← mg_start B r, ← mg_univ]
  have H : ∀ k : ℕ, ∀ D : Finset V, univ.image e ⊆ D → Dᶜ.card = k → Reach M (mg e q D r) (mg e q univ r) := by
    intro k
    induction k with
    | zero =>
      intro D _ h
      have : D = univ := by rw [← compl_eq_empty_iff, ← card_eq_zero]; exact h
      rw [this]; exact Reach.refl
    | succ k ih =>
      intro D hD h
      obtain ⟨z, hz⟩ : (Dᶜ).Nonempty := card_pos.1 (by omega)
      have hz' : z ∉ D := by simpa using hz
      obtain ⟨p⟩ := hc (q z) ⟨e (q z), B.id _⟩ ⟨z, rfl⟩
      obtain ⟨d, -, d1, d2⟩ := p.exists_boundary_dart {x | x.1 ∈ D} (hD (mem_image_of_mem _ (mem_univ _))) hz'
      have ad : M.G.Adj d.fst.1 d.snd.1 := d.adj
      have qq : q d.fst.1 = q d.snd.1 := d.fst.2.trans d.snd.2.symm
      refine (mg_step B hall hr hD d1 d2 qq ad).trans (ih _ (hD.trans (subset_insert _ _)) ?_)
      rw [compl_insert, card_erase_of_mem (mem_compl.2 d2), h]; rfl
  exact H _ _ (Subset.refl _) rfl

end SR03
