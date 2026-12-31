/- SR06WB: no equilibrium of any kind when a state with bad armies can be reached. -/
import SR06W

open Finset Filter Topology

namespace SR06

open Real SR01 SR03 SR03.Mix SR04 SR05

variable {γ : ℝ} {n : ℕ} {G : SimpleGraph (Fin n)} {e : Fin 5 → Fin n} {q : Fin n → Fin 5}

/-- **No equilibrium of any kind** when a state in which the blocks have armies proportional to `x` can be reached. -/
theorem none_of_reach (B : Blocks e q) (hq : Fork5 (quo G q)) {M : Model (Fin n)} (N : Nice M) (hs : HeirSp M)
    (hG : M.G = G) (hf : M.f = tullock γ) {x : P5} (N5 : None5 M e x) {r : Fin n → ℝ} (hr : ∀ v, 0 < r v) {T : ℝ} (hT : 0 < T) (hre : Reach M (start r) (up e q (start (fun u => T * vec x u)))) :
    (¬ ∃ σ, SR03.IsSPE M (start r, ∅) σ) ∧ (¬ ∃ σ, IsMixMPE M (start r) σ) ∧ ¬ ∃ s, IsMPE M (start r) s := by
  subst hG
  have g0 := Good.start hr
  set c0 := up e q (start (fun u => T * vec x u)) with hc0
  have ec : sc T (up e q (start (vec x))) = c0 := by
    refine Config.ext rfl (funext fun v => ?_)
    show T * (if e (q v) = v then vec x (q v) else 0) = if e (q v) = v then T * vec x (q v) else 0
    split_ifs <;> simp
  have five := five_gen B hq x
  have act : c0.active = (up e q (start (vec x))).active := by
    rw [hc0, up_active B, up_active B]; rfl
  have sub : ({e 1, e 4, e 2, e 3} : Finset (Fin n)) ⊆ c0.active := by
    rw [act, five.act]; exact subset_insert _ _
  have E : ∀ {K : Config (Fin n) → Finset (Fin n) → Set (Fin n → ℝ)}, Sys M K → SR05.Full K → K c0 {e 1, e 4, e 2, e 3} = ∅ := by
    intro K Y F
    have := N5 (Sys.scale N.heir hs N.all hf hT Y) (full_scale hT F) five
    rw [Set.eq_empty_iff_forall_notMem] at this ⊢
    intro w hw
    refine this (fun j => T⁻¹ * w j) ?_
    show (fun j => T * (T⁻¹ * w j)) ∈ K (sc T (up e q (start (vec x)))) _
    rw [ec]; simp only [mul_inv_cancel_left₀ hT.ne']; exact hw
  have spe : ¬ ∃ σ, SR03.IsSPE M (start r, ∅) σ := by
    rintro ⟨σ, hs⟩
    have := E (spe_sys N.heir (z := (start r, ∅)) g0 hs) (KH_full N.heir hs)
    obtain ⟨h1, a1, a2⟩ := reach_legal hre
    obtain ⟨h2, b1, b2⟩ := peace_legal (M := M) _ _ sub
    have hv : (fun j => EH M (fun c => c.res j) c0 {e 1, e 4, e 2, e 3} (shifts (h1 ++ h2) σ)) ∈ KH M (start r, ∅) σ c0 {e 1, e 4, e 2, e 3} :=
      ⟨h1 ++ h2, (legal_append _ _ _).2 ⟨a1, by rw [a2]; exact b1⟩, by rw [cur_append, a2, b2], fun _ => rfl⟩
    rw [this] at hv; exact hv
  refine ⟨spe, ?_, ?_⟩
  · rintro ⟨σ, hs⟩
    have := E (mix_sys N.heir g0 hs) (KM_full N.heir g0 hs)
    have hv : (fun j => mpay M σ j c0 {e 1, e 4, e 2, e 3}) ∈
        {v | Reach M (start r) c0 ∧ ({e 1, e 4, e 2, e 3} : Finset (Fin n)) ⊆ c0.active ∧ ∀ j, v j = mpay M σ j c0 {e 1, e 4, e 2, e 3}} := ⟨hre, sub, fun _ => rfl⟩
    exact (Set.eq_empty_iff_forall_notMem.1 this _) hv
  · rintro ⟨s, hs⟩
    exact spe ⟨_, mpe_spe N.heir N.poor.pos g0 hs _ ∅ Reach.refl (empty_subset _)⟩

end SR06
