/- SR06ZK: a lottery of nature for the land, **six or more rulers, every exponent below one**: no equilibrium with memory on a relatively open set of armies with total 1 (compare SR06YM). -/
import SR06ZJ
import SR06YN

open Finset Filter Topology

namespace SR06

open Real SR01 SR03 SR04 SR05

variable {γ : ℝ} {n : ℕ} {χ : Fin n → Finset (Fin n) → Fin n → ℝ}

theorem lotS_open_all (h0 : 0 < γ) (h1 : γ < 1) (hn : 6 ≤ n) (hχ : Dist χ) : ∃ G : SimpleGraph (Fin n), G.Connected ∧
    ∃ O : Set (Fin n → ℝ), IsOpen O ∧ (∃ r ∈ O, (∀ v, 0 < r v) ∧ ∑ v, r v = 1) ∧ ∀ r ∈ O, (∀ v, 0 < r v) → ∑ v, r v = 1 → ¬ ∃ σ, IsSPE (lotS χ G (tullock γ)) (start r, ∅) σ := by
  obtain ⟨e, he, hh⟩ := lot_names (by omega : 5 ≤ n) hχ
  obtain ⟨G, q, hG, B, hx, hq⟩ := fork_named' e he
  have n02 : e 0 ≠ e 2 := he.ne (by decide)
  have n03 : e 0 ≠ e 3 := he.ne (by decide)
  have n23 : e 2 ≠ e 3 := he.ne (by decide)
  have ne : ({e 0, e 2, e 3} : Finset (Fin n)).Nonempty := ⟨e 0, by simp⟩
  have s1 := hχ.one (e 4) _ ne
  rw [sum_insert (by simp [n02, n03]), sum_pair n23, ← add_assoc] at s1
  obtain ⟨x0, p0, s0, e0, hN⟩ := jump_noneL h0 h1 hh (hχ.nn (e 4) _ (e 2) ne (by simp)) (hχ.nn (e 4) _ (e 3) ne (by simp)) s1
  obtain ⟨N', hN', oN, mN⟩ := mem_nhds_iff.1 hN
  let F : (Fin n → ℝ) → P5 := fun r => (bsum q r 0, bsum q r 1, bsum q r 4, bsum q r 2, bsum q r 3)
  have fib : ∀ r : Fin n → ℝ, bsum q r 0 + bsum q r 1 + bsum q r 4 + bsum q r 2 + bsum q r 3 = ∑ v, r v := fun r => by
    rw [← sum_fiberwise univ q r, Fin.sum_univ_five]; unfold bsum; ring
  have cb : ∀ u, Continuous fun r : Fin n → ℝ => bsum q r u := fun u => by unfold bsum; fun_prop
  have cF : Continuous F := (cb 0).prodMk ((cb 1).prodMk ((cb 4).prodMk ((cb 2).prodMk (cb 3))))
  have cl : Continuous lev := by unfold lev; fun_prop
  have cg : Continuous (fun r => lev (F r)) := cl.comp cF
  have oP : IsOpen {r : Fin n → ℝ | ∀ v, 0 < r v} := by
    have : {r : Fin n → ℝ | ∀ v, 0 < r v} = ⋂ v, {r | 0 < r v} := by ext; simp
    rw [this]; exact isOpen_iInter_of_finite fun v => isOpen_lt continuous_const (continuous_apply v)
  have o2 : IsOpen {r : Fin n → ℝ | bsum q r 2 < bsum q r 3} := isOpen_lt (cb 2) (cb 3)
  have o3 : IsOpen {r : Fin n → ℝ | bsum q r 3 - bsum q r 2 < r (e 4)} := isOpen_lt ((cb 3).sub (cb 2)) (continuous_apply _)
  refine ⟨G, hG, (fun r => lev (F r)) ⁻¹' N' ∩ ({r | bsum q r 2 < bsum q r 3} ∩ {r | bsum q r 3 - bsum q r 2 < r (e 4)}), (oN.preimage cg).inter (o2.inter o3), ?_, ?_⟩
  · obtain ⟨p1, p2, p3, p4, p5⟩ := p0
    obtain ⟨r, hr, hb⟩ := split_res (r0 := vec x0) B (by intro u; fin_cases u <;> simpa [vec])
    let ρ : ℝ → Fin n → ℝ := fun τ w => r w + (if w = e 2 then -τ else 0) + (if w = e 4 then τ else 0)
    have n42 : e 4 ≠ e 2 := he.ne (by decide)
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
    have S1 : ∑ v, r v = 1 := by rw [← fib r, hb]; simp only [vec]; simpa using s0
    have mem0 : r ∈ {r : Fin n → ℝ | ∀ v, 0 < r v} ∩ (fun r => lev (F r)) ⁻¹' N' := by
      refine ⟨hr, ?_⟩
      have : lev (F r) = x0 := by
        have h1 : lev (F r) = (x0.1, x0.2.1, x0.2.2.1 - (x0.2.2.2.2 - x0.2.2.2.1), x0.2.2.2.2, x0.2.2.2.2) := by
          simp only [F, hb, lev]; simp [vec]
        rw [h1, ← e0, sub_self, sub_zero]
        exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl e0)))
      show lev (F r) ∈ N'
      rw [this]; exact mN
    have ev1 : ∀ᶠ τ in 𝓝 (0:ℝ), ρ τ ∈ {r : Fin n → ℝ | ∀ v, 0 < r v} ∩ (fun r => lev (F r)) ⁻¹' N' :=
      cρ.continuousAt.eventually ((oP.inter (oN.preimage cg)).mem_nhds (by rw [ρ0]; exact mem0))
    have ev2 : ∀ᶠ τ in 𝓝[>] (0:ℝ), τ ∈ Set.Ioo 0 (r (e 4)) := Ioo_mem_nhdsGT (hr _)
    obtain ⟨τ, t1, t2, t3⟩ := ((ev1.filter_mono nhdsWithin_le_nhds).and ev2).exists
    refine ⟨ρ τ, ⟨t1.2, ?_, ?_⟩, t1.1, ?_⟩
    · show bsum q (ρ τ) 2 < bsum q (ρ τ) 3
      rw [bρ, bρ]; simp [vec, e0, t2]
    · show bsum q (ρ τ) 3 - bsum q (ρ τ) 2 < ρ τ (e 4)
      rw [bρ, bρ]; simp [vec, e0, ρ, n42]; linarith
    · simp only [ρ, sum_add_distrib, S1, sum_ite_eq', mem_univ, ite_true]; ring
  · rintro r ⟨hF, h2, h3⟩ hr S
    have h2 : bsum q r 2 < bsum q r 3 := h2
    have h3 : bsum q r 3 - bsum q r 2 < r (e 4) := h3
    obtain ⟨z, hz⟩ := extra_ex hn e
    have T := tilt (M := (lotS χ G (tullock γ)).at (e 0)) B (fun _ _ _ => trivial) hx hr hz (sub_pos.2 h2) h3
    have sm : (lev (F r)).1 + (lev (F r)).2.1 + (lev (F r)).2.2.1 + (lev (F r)).2.2.2.1 + (lev (F r)).2.2.2.2 = 1 := by
      have f1 := fib r
      show bsum q r 0 + bsum q r 1 + (bsum q r 4 - (bsum q r 3 - bsum q r 2)) + bsum q r 3 + bsum q r 3 = 1
      linarith
    refine none_of_reachL (x := lev (F r)) B hq (lotS_rule hχ) (tullock_poor h0 h1).pos rfl (fun gc five => ?_) hr ?_
    · exact hN' hF (Or.inr rfl) sm (lotS_lx hχ hG) gc (fun c' b _ ht _ _ _ _ => by refine ⟨?_, ?_, ?_⟩ <;> show χ (e 4) b.1.targets _ = _ <;> rw [ht]) five
    · have : (fun u => bsum q r u + (if u = 2 then bsum q r 3 - bsum q r 2 else if u = 4 then -(bsum q r 3 - bsum q r 2) else 0)) = vec (lev (F r)) := by
        funext u
        fin_cases u <;> simp [vec, lev, F]; ring
      rw [← this]; exact T

end SR06
