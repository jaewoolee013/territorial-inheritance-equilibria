/- SR06CH: scaling for rules of inheritance that do not depend on the positive unit of measurement (as SR04CH, where every real factor was allowed). -/
import SR04CH

open Real Finset

namespace SR06

open SR01 SR03 SR03.Mix SR04
variable {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c c₀ : Config V} {i : V} {a : Attack V} {t γ : ℝ} {K : Config V → Finset V → Set (V → ℝ)}

/-- The heir does not depend on the (positive) unit of measurement. -/
def HeirSp (M : Model V) : Prop := ∀ t > 0, ∀ c i a, M.heir (sc t c) i (sa t a) = M.heir c i a

theorem after_sp (hs : HeirSp M) (ht : 0 < t) (W : Finset V) : after M (sc t c) i (sa t a) W = sc t (after M c i a W) := by
  refine Config.ext (funext fun v => ?_) (funext fun j => ?_)
  · show (if c.owner v ∈ W then i else if W = ∅ ∧ c.owner v = i then M.heir (sc t c) i (sa t a) else c.owner v) = _
    rw [hs t ht]; rfl
  · show (if j = i then ∑ k ∈ W, (t * a.stake k + t * c.res k) else if j ∈ W then 0 else if j ∈ a.targets then t * c.res j + t * a.stake j else t * c.res j) =
      t * (if j = i then ∑ k ∈ W, (a.stake k + c.res k) else if j ∈ W then 0 else if j ∈ a.targets then c.res j + a.stake j else c.res j)
    split_ifs
    · rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    · ring
    · ring
    · rfl

theorem plan_sp (hs : HeirSp M) (hall : ∀ c i a, M.allow c i a) (ht : 0 < t) : ∀ (l : List (Attack V)) (c : Config V), ValidPlan M i c l →
    ValidPlan M i (sc t c) (l.map (sa t))
  | [], _, _ => trivial
  | a :: l, c, h => ⟨valid_sc ht h.1, hall _ _ _, by
      show ValidPlan M i (after M (sc t c) i (sa t a) a.targets) (l.map (sa t))
      rw [after_sp hs ht]; exact plan_sp hs hall ht l _ h.2.2⟩

theorem phi_sp (hh : HeirOK M) (hs : HeirSp M) (hf : M.f = tullock γ) (ht : 0 < t) : ∀ (l : List (Attack V)) (c : Config V) (w : V → ℝ), Good c → ValidPlan M i c l →
    (fun j => t * w j) ∈ Phi M (fun c' => K c' ∅) i (l.map (sa t)) (sc t c) → w ∈ Phi M (fun c' => Ks t K c' ∅) i l c
  | [], _, _, _, _, h => h
  | a :: l, c, w, hc, hl, h => by
      obtain ⟨v, v1, v2, v3⟩ := h
      have e : ∀ W, (fun j => t * (t⁻¹ * v W j)) = v W := fun W => funext fun j => mul_inv_cancel_left₀ ht.ne' _
      refine ⟨fun W j => t⁻¹ * v W j, fun W h1 h2 => ?_, ?_, fun j => ?_⟩
      · show (fun j => t * (t⁻¹ * v W j)) ∈ K (sc t (after M c i a W)) ∅
        rw [e, ← after_sp hs ht]; exact v1 W h1 h2
      · refine phi_sp hh hs hf ht l _ _ (hc.after hh hl.1 subset_rfl) hl.2.2 ?_
        rw [e, ← after_sp hs ht]; exact v2
      · have h3 : t * w j = ∑ W ∈ a.targets.powerset, prob M (sc t c) (sa t a) W * v W j := v3 j
        have h4 : ∑ W ∈ a.targets.powerset, prob M (sc t c) (sa t a) W * v W j = t * ∑ W ∈ a.targets.powerset, prob M c a W * (t⁻¹ * v W j) := by
          rw [mul_sum]
          refine sum_congr rfl fun W hW => ?_
          rw [prob_sc hf ht hc hl.1 (mem_powerset.1 hW)]
          field_simp
        rw [h4] at h3
        exact mul_left_cancel₀ ht.ne' h3

theorem ask_sp (hh : HeirOK M) (hs : HeirSp M) (hall : ∀ c i a, M.allow c i a) (hf : M.f = tullock γ) (ht : 0 < t) (hc : Good c) {P : Finset V} {d : V → ℝ}
    (h : Ask M (fun c' => K c' ∅) (K (sc t c) P) i (sc t c) d) : Ask M (fun c' => Ks t K c' ∅) (Ks t K c P) i c (fun j => t⁻¹ * d j) := by
  obtain ⟨A, a1, a2, ⟨l0, b1, b2⟩, a4, a5⟩ := h
  have ti : 0 < t⁻¹ := inv_pos.2 ht
  have e : ∀ x : ℝ, t * (t⁻¹ * x) = x := fun x => mul_inv_cancel_left₀ ht.ne' _
  have back : ∀ l : List (Attack V), (l.map (sa t⁻¹)).map (sa t) = l := fun l => by
    rw [List.map_map]
    exact (List.map_congr_left fun x _ => sa_inv ht.ne' x).trans (List.map_id l)
  have vb : ∀ l, ValidPlan M i (sc t c) l → ValidPlan M i c (l.map (sa t⁻¹)) := fun l hl => by
    have := plan_sp hs hall ti l _ hl
    rwa [sc_inv' ht.ne'] at this
  have bk : ∀ (l : List (Attack V)) (j : V), t⁻¹ * A ((l.map (sa t⁻¹)).map (sa t)) j = t⁻¹ * A l j := fun l j => by rw [back]
  refine ⟨fun l j => t⁻¹ * A (l.map (sa t)) j, fun l hl => ?_, fun l hl => ?_, ⟨l0.map (sa t⁻¹), vb _ b1, (bk l0 i).trans (by rw [b2])⟩, fun j k hk => ?_, fun j k hk => ?_⟩
  · have := att_iff.1 (a1 _ (plan_sp hs hall ht l c hl))
    refine att_iff.2 ?_
    rcases this with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · refine Or.inl ⟨List.map_eq_nil_iff.1 e1, ?_⟩
      show (fun j => t * (t⁻¹ * A (l.map (sa t)) j)) ∈ K (sc t c) P
      simp only [e]; exact e2
    · refine Or.inr ⟨fun h => e1 (by rw [h]; rfl), phi_sp hh hs hf ht l c _ hc hl ?_⟩
      simp only [e]; exact e2
  · exact mul_le_mul_of_nonneg_left (a2 _ (plan_sp hs hall ht l c hl)) ti.le
  · have := a4 j (t * k) fun l hl hd => by
      have := hk (l.map (sa t⁻¹)) (vb l hl) ((bk l i).trans (by rw [hd]))
      change t⁻¹ * A ((l.map (sa t⁻¹)).map (sa t)) j ≤ k at this
      rw [bk] at this
      have := mul_le_mul_of_nonneg_left this ht.le
      rwa [e] at this
    have := mul_le_mul_of_nonneg_left this ti.le
    rwa [inv_mul_cancel_left₀ ht.ne'] at this
  · have := a5 j (t * k) fun l hl hd => by
      have := hk (l.map (sa t⁻¹)) (vb l hl) ((bk l i).trans (by rw [hd]))
      change k ≤ t⁻¹ * A ((l.map (sa t⁻¹)).map (sa t)) j at this
      rw [bk] at this
      have := mul_le_mul_of_nonneg_left this ht.le
      rwa [e] at this
    have := mul_le_mul_of_nonneg_left this ti.le
    rwa [inv_mul_cancel_left₀ ht.ne'] at this

end SR06
