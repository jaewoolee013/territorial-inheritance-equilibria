/- SR06YN: **six or more rulers, every exponent below one**: a connected map without any equilibrium on an open set of armies, for every rule that depends on the loser and on the set of attacked rulers. -/
import SR06YM

open Finset Filter Topology

namespace SR06

open Real SR01 SR03 SR03.Mix SR04 SR05

variable {γ : ℝ} {n : ℕ}

theorem forkT_extra (hn : 5 ≤ n) : Extra (forkT n) (Fin.castLE hn) fr := by
  refine ⟨Or.inr (Or.inl (by show ((2:ℕ), (4:ℕ)) ∈ ({(1, 0), (0, 4), (2, 4), (3, 4)} : Finset (ℕ × ℕ)); decide)), fun v hv => ?_⟩
  have h5 : 5 ≤ v.val := by
    by_contra h
    exact hv (mem_image.2 ⟨⟨v.val, by omega⟩, mem_univ _, by ext; rfl⟩)
  refine ⟨?_, Or.inr (Or.inr (Or.inl ⟨rfl, h5⟩))⟩
  show (if h : v.val < 5 then ⟨v.val, h⟩ else 4) = (4 : Fin 5)
  rw [dite_eq_right (by omega)]

theorem extra_ex (hn : 6 ≤ n) (e : Fin 5 → Fin n) : ∃ z, z ∉ univ.image e := by
  by_contra h
  push Not at h
  have h1 : (univ : Finset (Fin n)) ⊆ univ.image e := fun z _ => h z
  have := (card_le_card h1).trans card_image_le
  simp at this; omega

/-- The fork with given names and with the extra rulers around the centre. -/
theorem fork_named' (e : Fin 5 → Fin n) (he : Function.Injective e) : ∃ (G : SimpleGraph (Fin n)) (q : Fin n → Fin 5), G.Connected ∧ Blocks e q ∧ Extra G e q ∧ Fork5 (quo G q) := by
  have hn : 5 ≤ n := by simpa using Fintype.card_le_of_injective e he
  let c : Fin 5 → Fin n := Fin.castLE hn
  have B0 : Blocks c (fr (n := n)) := fr_blocks hn
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Equiv.Perm (Fin n), ∀ a, ψ (c a) = e a := by
    let f : Fin n → Fin n := fun x => e (fr x)
    have fc : ∀ a, f (c a) = e a := fun a => by show e (fr (c a)) = e a; rw [B0.id]
    have fi : Set.InjOn f ((univ.image c : Finset (Fin n)) : Set (Fin n)) := by
      intro x hx y hy hxy
      simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range] at hx hy
      obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
      rw [fc, fc] at hxy; rw [he hxy]
    obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (t := (univ : Finset (Fin n))) (by simp) (subset_univ ((univ.image c : Finset (Fin n)).image f)) fi
    exact ⟨g.trans (Equiv.subtypeUnivEquiv fun x => mem_univ x), fun a => (hg _ (by simp)).trans (fc a)⟩
  let H := (forkT n).comap ψ.symm
  let I : H ≃g forkT n := { toEquiv := ψ.symm, map_rel_iff' := Iff.rfl }
  have quo_eq : quo H (fr ∘ ψ.symm) = quo (forkT n) fr := by
    ext a b
    constructor
    · rintro ⟨h, x, y, h1, h2, h3⟩; exact ⟨h, ψ.symm x, ψ.symm y, h1, h2, h3⟩
    · rintro ⟨h, x, y, h1, h2, h3⟩
      exact ⟨h, ψ x, ψ y, by simpa using h1, by simpa using h2, by show (forkT n).Adj (ψ.symm (ψ x)) (ψ.symm (ψ y)); simpa using h3⟩
  have es : ∀ a, ψ.symm (e a) = c a := fun a => by rw [← hψ, Equiv.symm_apply_apply]
  obtain ⟨x1, x2⟩ := forkT_extra hn
  refine ⟨H, fr ∘ ψ.symm, (SimpleGraph.Iso.connected_iff I).2 (forkT_conn hn), ⟨fun w => ?_⟩, ⟨?_, fun v hv => ?_⟩, by rw [quo_eq]; exact forkT_fork hn⟩
  · show fr (ψ.symm (e w)) = w
    rw [es]; exact B0.id w
  · show (forkT n).Adj (ψ.symm (e 4)) (ψ.symm (e 2))
    rw [es, es]; exact x1
  · have h : ψ.symm v ∉ univ.image c := by
      intro k
      obtain ⟨a, -, ha⟩ := mem_image.1 k
      exact hv (mem_image.2 ⟨a, mem_univ _, by rw [← hψ, ha, Equiv.apply_symm_apply]⟩)
    refine ⟨(x2 _ h).1, ?_⟩
    show (forkT n).Adj (ψ.symm (e 4)) (ψ.symm v)
    rw [es]; exact (x2 _ h).2

/-- **Six or more rulers, every exponent below one, every rule that depends on the loser and on the set of attacked rulers**: a connected map without any equilibrium on an open set of armies. -/
theorem gameS_open_all (h0 : 0 < γ) (h1 : γ < 1) (hn : 6 ≤ n) {χ : Fin n → Finset (Fin n) → Fin n} (hχ : Choice χ) : ∃ G : SimpleGraph (Fin n), G.Connected ∧
    ∃ O : Set (Fin n → ℝ), IsOpen O ∧ O.Nonempty ∧ ∀ r ∈ O, (∀ v, 0 < r v) ∧ (¬ ∃ σ, SR03.IsSPE (gameS χ G (tullock γ)) (start r, ∅) σ) ∧
      (¬ ∃ σ, IsMixMPE (gameS χ G (tullock γ)) (start r) σ) ∧ ¬ ∃ s, IsMPE (gameS χ G (tullock γ)) (start r) s := by
  obtain ⟨e, he, hh⟩ := choice_names (by omega : 5 ≤ n) hχ
  obtain ⟨G, q, hG, B, hx, hq⟩ := fork_named' e he
  obtain ⟨O, o1, o2, o3⟩ := takes_open_all h0 h1 B hx (extra_ex hn e) hq
  refine ⟨G, hG, O, o1, o2, fun r hr => ⟨(o3 r hr).1, (o3 r hr).2 _ (gameS_nice h0 h1 hχ hG) gameS_sp rfl rfl fun c a _ ht _ _ _ _ => ?_⟩⟩
  show χ (e 4) a.targets = e 0; rw [ht]; exact hh

end SR06
