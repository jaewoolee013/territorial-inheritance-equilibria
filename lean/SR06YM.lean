/- SR06YM: six or more rulers, **every** exponent: no equilibrium of any kind on an open set of armies, for every land rule that satisfies `Takes`. -/
import SR06YL
import SR06WB

open Finset Filter Topology

namespace SR06

open Real SR01 SR03 SR03.Mix SR04 SR05

variable {γ : ℝ} {n : ℕ} {G : SimpleGraph (Fin n)} {e : Fin 5 → Fin n} {q : Fin n → Fin 5}

/-- The armies after the leaves have been made equal. -/
def lev (x : P5) : P5 := (x.1, x.2.1, x.2.2.1 - (x.2.2.2.2 - x.2.2.2.1), x.2.2.2.2, x.2.2.2.2)

/-- **Every exponent, an extra ruler next to the centre: no equilibrium on an open set of armies.** -/
theorem takes_open_all (h0 : 0 < γ) (h1 : γ < 1) (B : Blocks e q) (hx : Extra G e q) (hz : ∃ z, z ∉ univ.image e) (hq : Fork5 (quo G q)) :
    ∃ O : Set (Fin n → ℝ), IsOpen O ∧ O.Nonempty ∧ ∀ r ∈ O, (∀ v, 0 < r v) ∧ ∀ M : Model (Fin n), Nice M → HeirSp M → M.G = G → M.f = tullock γ → Takes M (e 4) (e 0) (e 2) (e 3) →
      (¬ ∃ σ, SR03.IsSPE M (start r, ∅) σ) ∧ (¬ ∃ σ, IsMixMPE M (start r) σ) ∧ ¬ ∃ s, IsMPE M (start r) s := by
  obtain ⟨x0, p0, s0, e0, hN⟩ := jump_none h0 h1
  obtain ⟨N', hN', oN, mN⟩ := mem_nhds_iff.1 hN
  let F : (Fin n → ℝ) → P5 := fun r => (bsum q r 0 / ∑ v, r v, bsum q r 1 / ∑ v, r v, bsum q r 4 / ∑ v, r v, bsum q r 2 / ∑ v, r v, bsum q r 3 / ∑ v, r v)
  have ne : (univ : Finset (Fin n)).Nonempty := ⟨e 0, mem_univ _⟩
  have fib : ∀ r : Fin n → ℝ, bsum q r 0 + bsum q r 1 + bsum q r 4 + bsum q r 2 + bsum q r 3 = ∑ v, r v := fun r => by
    rw [← sum_fiberwise univ q r, Fin.sum_univ_five]; unfold bsum; ring
  have cb : ∀ u, Continuous fun r : Fin n → ℝ => bsum q r u := fun u => by unfold bsum; fun_prop
  have cs : Continuous fun r : Fin n → ℝ => ∑ v, r v := by fun_prop
  have oP : IsOpen {r : Fin n → ℝ | ∀ v, 0 < r v} := by
    have : {r : Fin n → ℝ | ∀ v, 0 < r v} = ⋂ v, {r | 0 < r v} := by ext; simp
    rw [this]; exact isOpen_iInter_of_finite fun v => isOpen_lt continuous_const (continuous_apply v)
  have sp : ∀ r : Fin n → ℝ, (∀ v, 0 < r v) → 0 < ∑ v, r v := fun r hr => sum_pos (fun v _ => hr v) ne
  have cF : ContinuousOn F {r : Fin n → ℝ | ∀ v, 0 < r v} := by
    have : ∀ u, ContinuousOn (fun r : Fin n → ℝ => bsum q r u / ∑ v, r v) {r : Fin n → ℝ | ∀ v, 0 < r v} := fun u =>
      (cb u).continuousOn.div cs.continuousOn fun r hr => (sp r hr).ne'
    exact (this 0).prodMk ((this 1).prodMk ((this 4).prodMk ((this 2).prodMk (this 3))))
  have cl : Continuous lev := by unfold lev; fun_prop
  have cg : ContinuousOn (fun r => lev (F r)) {r : Fin n → ℝ | ∀ v, 0 < r v} := cl.comp_continuousOn cF
  have o2 : IsOpen {r : Fin n → ℝ | bsum q r 2 < bsum q r 3} := isOpen_lt (cb 2) (cb 3)
  have o3 : IsOpen {r : Fin n → ℝ | bsum q r 3 - bsum q r 2 < r (e 4)} := isOpen_lt ((cb 3).sub (cb 2)) (continuous_apply _)
  refine ⟨({r | ∀ v, 0 < r v} ∩ (fun r => lev (F r)) ⁻¹' N') ∩ ({r | bsum q r 2 < bsum q r 3} ∩ {r | bsum q r 3 - bsum q r 2 < r (e 4)}),
    (cg.isOpen_inter_preimage oP oN).inter (o2.inter o3), ?_, ?_⟩
  · obtain ⟨p1, p2, p3, p4, p5⟩ := p0
    obtain ⟨r, hr, hb⟩ := split_res (r0 := vec x0) B (by intro u; fin_cases u <;> simpa [vec])
    let ρ : ℝ → Fin n → ℝ := fun τ w => r w + (if w = e 2 then -τ else 0) + (if w = e 4 then τ else 0)
    have n42 : e 4 ≠ e 2 := fun h => absurd (B.inj h) (by decide)
    have cρ : Continuous ρ := by
      refine continuous_pi fun w => ?_
      show Continuous fun τ : ℝ => r w + (if w = e 2 then -τ else 0) + (if w = e 4 then τ else 0)
      split_ifs <;> fun_prop
    have ρ0 : ρ 0 = r := by funext w; simp [ρ]
    have bρ : ∀ τ u, bsum q (ρ τ) u = vec x0 u + (if u = 2 then -τ else 0) + (if u = 4 then τ else 0) := by
      intro τ u
      rw [← hb]
      unfold bsum
      simp only [ρ, sum_add_distrib]
      congr 1
      · congr 1
        rw [sum_ite_eq' (univ.filter fun v => q v = u) (e 2) (fun _ => -τ)]
        simp [B.id, eq_comm]
      · rw [sum_ite_eq' (univ.filter fun v => q v = u) (e 4) (fun _ => τ)]
        simp [B.id, eq_comm]
    have mem0 : r ∈ {r : Fin n → ℝ | ∀ v, 0 < r v} ∩ (fun r => lev (F r)) ⁻¹' N' := by
      refine ⟨hr, ?_⟩
      have S1 : ∑ v, r v = 1 := by rw [← fib r, hb]; simp only [vec]; simpa using s0
      have : lev (F r) = x0 := by
        have h1 : lev (F r) = (x0.1, x0.2.1, x0.2.2.1 - (x0.2.2.2.2 - x0.2.2.2.1), x0.2.2.2.2, x0.2.2.2.2) := by
          simp only [F, S1, hb, div_one, lev]; simp [vec]
        rw [h1, ← e0, sub_self, sub_zero]
        exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl e0)))
      show lev (F r) ∈ N'
      rw [this]; exact mN
    have ev1 : ∀ᶠ τ in 𝓝 (0:ℝ), ρ τ ∈ {r : Fin n → ℝ | ∀ v, 0 < r v} ∩ (fun r => lev (F r)) ⁻¹' N' :=
      cρ.continuousAt.eventually ((cg.isOpen_inter_preimage oP oN).mem_nhds (by rw [ρ0]; exact mem0))
    have ev2 : ∀ᶠ τ in 𝓝[>] (0:ℝ), τ ∈ Set.Ioo 0 (r (e 4)) := Ioo_mem_nhdsGT (hr _)
    obtain ⟨τ, t1, t2, t3⟩ := ((ev1.filter_mono nhdsWithin_le_nhds).and ev2).exists
    refine ⟨ρ τ, t1, ?_, ?_⟩
    · show bsum q (ρ τ) 2 < bsum q (ρ τ) 3
      rw [bρ, bρ]; simp [vec, e0, t2]
    · show bsum q (ρ τ) 3 - bsum q (ρ τ) 2 < ρ τ (e 4)
      rw [bρ, bρ]; simp [vec, e0, ρ, n42]; linarith
  · rintro r ⟨⟨hr, hF⟩, h2, h3⟩
    have h2 : bsum q r 2 < bsum q r 3 := h2
    have h3 : bsum q r 3 - bsum q r 2 < r (e 4) := h3
    have S := sp r hr
    refine ⟨hr, fun M N hs hG hf hR => ?_⟩
    obtain ⟨z, hz⟩ := hz
    subst hG
    have T := tilt B N.all hx hr hz (sub_pos.2 h2) h3
    have sm : (lev (F r)).1 + (lev (F r)).2.1 + (lev (F r)).2.2.1 + (lev (F r)).2.2.2.1 + (lev (F r)).2.2.2.2 = 1 := by
      have f1 := fib r
      show bsum q r 0 / _ + bsum q r 1 / _ + (bsum q r 4 / _ - (bsum q r 3 / _ - bsum q r 2 / _)) + bsum q r 3 / _ + bsum q r 3 / _ = 1
      field_simp; linarith
    refine none_of_reach (x := lev (F r)) (T := ∑ v, r v) B hq N hs rfl hf (fun Y Fu five => hN' hF (Or.inr rfl) sm Y Fu N hf hR five) hr S ?_
    have : (fun u => bsum q r u + (if u = 2 then bsum q r 3 - bsum q r 2 else if u = 4 then -(bsum q r 3 - bsum q r 2) else 0)) = fun u => (∑ v, r v) * vec (lev (F r)) u := by
      funext u
      fin_cases u <;> simp [vec, lev, F] <;> field_simp; ring
    rw [← this]; exact T

end SR06
