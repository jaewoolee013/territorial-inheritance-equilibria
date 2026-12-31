/- SR06YK: **which land rules guarantee an equilibrium with memory**: every rule that depends only on the loser and on the set of attacked rulers, and more. -/
import SR06YJ
import SR06X

open Finset Filter Topology

namespace SR06

open Real SR01 SR03 SR03.Mix SR04 SR05

variable {γ : ℝ} {n : ℕ}

/-- The ruler `s` leaves his land to `o` when he has attacked exactly `o`, `k`, `m` and lost everywhere, `o` having the smallest army of the three and the smallest stake against him. -/
def Takes (M : Model (Fin n)) (s o k m : Fin n) : Prop :=
  ∀ c (a : Attack (Fin n)), a.Valid M.G c s → a.targets = {o, k, m} → c.res o < c.res k → c.res o < c.res m → a.stake o < a.stake k → a.stake o < a.stake m → M.heir c s a = o

/-- The fork with given names. -/
theorem fork_named (e : Fin 5 → Fin n) (he : Function.Injective e) : ∃ (G : SimpleGraph (Fin n)) (q : Fin n → Fin 5), G.Connected ∧ Blocks e q ∧
    (∀ w, (G.induce {v | q v = w}).Preconnected) ∧ Fork5 (quo G q) := by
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
  refine ⟨H, fr ∘ ψ.symm, (SimpleGraph.Iso.connected_iff I).2 (forkT_conn hn), ⟨fun w => ?_⟩, fun w => ?_, by rw [quo_eq]; exact forkT_fork hn⟩
  · show fr (ψ.symm (e w)) = w
    rw [← hψ, Equiv.symm_apply_apply]; exact B0.id w
  · intro a b
    have := forkT_pre hn w ⟨ψ.symm a.1, a.2⟩ ⟨ψ.symm b.1, b.2⟩
    let φ : (forkT n).induce {v | fr v = w} →g H.induce {v | (fr ∘ ψ.symm) v = w} :=
      { toFun := fun v => ⟨ψ v.1, by show fr (ψ.symm (ψ v.1)) = w; rw [Equiv.symm_apply_apply]; exact v.2⟩
        map_rel' := fun {x y} h => by
          show (forkT n).Adj (ψ.symm (ψ x.1)) (ψ.symm (ψ y.1))
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; exact h }
    have := this.map φ
    simpa [φ] using this

/-- **`γ ≥ 1/2`: no equilibrium of any kind on an open set of armies.** The rule need not be known except in the event `Takes`. -/
theorem takes_open (h0 : 0 < γ) (h1 : γ < 1) (h2 : 1 / 2 ≤ γ) {G : SimpleGraph (Fin n)} {e : Fin 5 → Fin n} {q : Fin n → Fin 5} (B : Blocks e q)
    (hc : ∀ u, (G.induce {v | q v = u}).Preconnected) (hq : Fork5 (quo G q)) :
    ∃ O : Set (Fin n → ℝ), IsOpen O ∧ O.Nonempty ∧ ∀ r ∈ O, (∀ v, 0 < r v) ∧ ∀ M : Model (Fin n), Nice M → HeirSp M → M.G = G → M.f = tullock γ → Takes M (e 4) (e 0) (e 2) (e 3) →
      (¬ ∃ σ, SR03.IsSPE M (start r, ∅) σ) ∧ (¬ ∃ σ, IsMixMPE M (start r) σ) ∧ ¬ ∃ s, IsMPE M (start r) s := by
  obtain ⟨x0, p0, s0, -, hN⟩ := jump_none h0 h1
  exact open_none B hc hq (R := fun M => Takes M (e 4) (e 0) (e 2) (e 3)) p0 s0 (hN.mono fun x hx sx M N hf hR K c Y F five => hx (Or.inl h2) sx Y F N hf hR five)

/-- **Every `γ`: no equilibrium of any kind for some armies** (with two equal leaves). -/
theorem takes_none (h0 : 0 < γ) (h1 : γ < 1) {G : SimpleGraph (Fin n)} {e : Fin 5 → Fin n} {q : Fin n → Fin 5} (B : Blocks e q)
    (hc : ∀ u, (G.induce {v | q v = u}).Preconnected) (hq : Fork5 (quo G q)) :
    ∃ r : Fin n → ℝ, (∀ v, 0 < r v) ∧ ∀ M : Model (Fin n), Nice M → HeirSp M → M.G = G → M.f = tullock γ → Takes M (e 4) (e 0) (e 2) (e 3) →
      (¬ ∃ σ, SR03.IsSPE M (start r, ∅) σ) ∧ (¬ ∃ σ, IsMixMPE M (start r) σ) ∧ ¬ ∃ s, IsMPE M (start r) s := by
  obtain ⟨x0, p0, s0, e0, hN⟩ := jump_none h0 h1
  obtain ⟨r, hr, hb⟩ := split_res (r0 := vec x0) B (by obtain ⟨p1, p2, p3, p4, p5⟩ := p0; intro u; fin_cases u <;> simpa [vec])
  exact ⟨r, hr, fun M N hs hG hf hR => none_of_five (x := x0) B hc hq N hs hG hf (fun Y F five => hN.self_of_nhds (Or.inr e0) s0 Y F N hf hR five) hr one_pos (by simpa using hb)⟩

/-! ### Rules that depend on the loser and on the set of attacked rulers -/

/-- The game with the land rule `χ`: loser, set of attacked rulers. -/
noncomputable def gameS (χ : Fin n → Finset (Fin n) → Fin n) (G : SimpleGraph (Fin n)) (f : ℝ → ℝ) : Model (Fin n) where
  G := G
  f := f
  heir _ i a := χ i a.targets
  allow _ _ _ := True

/-- A choice of an attacked ruler. -/
def Choice (χ : Fin n → Finset (Fin n) → Fin n) : Prop := ∀ i (T : Finset (Fin n)), T.Nonempty → χ i T ∈ T

theorem gameS_nice (h0 : 0 < γ) (h1 : γ < 1) {χ : Fin n → Finset (Fin n) → Fin n} (hχ : Choice χ) {G : SimpleGraph (Fin n)} (hG : G.Connected) : Nice (gameS χ G (tullock γ)) :=
  ⟨fun _ i a h => hχ i a.targets h, hG, tullock_poor h0 h1, by show tullock γ 0 = 0; rw [tullock_app]; exact zero_rpow h0.ne', fun _ _ _ => trivial⟩

theorem gameS_sp {χ : Fin n → Finset (Fin n) → Fin n} {G : SimpleGraph (Fin n)} {f : ℝ → ℝ} : HeirSp (gameS χ G f) := fun _ _ _ _ _ => rfl

/-- Names for the fork that suit the rule. -/
theorem choice_names (hn : 5 ≤ n) {χ : Fin n → Finset (Fin n) → Fin n} (hχ : Choice χ) : ∃ e : Fin 5 → Fin n, Function.Injective e ∧ χ (e 4) {e 0, e 2, e 3} = e 0 := by
  let c : Fin 5 → Fin n := Fin.castLE hn
  have ci : Function.Injective c := Fin.castLE_injective hn
  have key : ∀ p : Equiv.Perm (Fin 5), Function.Injective (c ∘ p) := fun p => ci.comp p.injective
  have h := hχ (c 4) {c 0, c 2, c 3} ⟨c 0, by simp⟩
  simp only [mem_insert, mem_singleton] at h
  rcases h with h | h | h
  · exact ⟨c, ci, h⟩
  · refine ⟨c ∘ Equiv.swap 0 2, key _, ?_⟩
    show χ (c (Equiv.swap 0 2 4)) {c (Equiv.swap 0 2 0), c (Equiv.swap 0 2 2), c (Equiv.swap 0 2 3)} = c (Equiv.swap 0 2 0)
    rw [show Equiv.swap (0 : Fin 5) 2 4 = 4 by decide, show Equiv.swap (0 : Fin 5) 2 0 = 2 by decide, show Equiv.swap (0 : Fin 5) 2 2 = 0 by decide, show Equiv.swap (0 : Fin 5) 2 3 = 3 by decide,
      show ({c 2, c 0, c 3} : Finset (Fin n)) = {c 0, c 2, c 3} by ext; simp; tauto]
    exact h
  · refine ⟨c ∘ Equiv.swap 0 3, key _, ?_⟩
    show χ (c (Equiv.swap 0 3 4)) {c (Equiv.swap 0 3 0), c (Equiv.swap 0 3 2), c (Equiv.swap 0 3 3)} = c (Equiv.swap 0 3 0)
    rw [show Equiv.swap (0 : Fin 5) 3 4 = 4 by decide, show Equiv.swap (0 : Fin 5) 3 0 = 3 by decide, show Equiv.swap (0 : Fin 5) 3 2 = 2 by decide, show Equiv.swap (0 : Fin 5) 3 3 = 0 by decide,
      show ({c 3, c 2, c 0} : Finset (Fin n)) = {c 0, c 2, c 3} by ext; simp; tauto]
    exact h

theorem gameS_none (h0 : 0 < γ) (h1 : γ < 1) (hn : 5 ≤ n) {χ : Fin n → Finset (Fin n) → Fin n} (hχ : Choice χ) : ∃ (G : SimpleGraph (Fin n)) (r : Fin n → ℝ), G.Connected ∧ (∀ v, 0 < r v) ∧
    (¬ ∃ σ, SR03.IsSPE (gameS χ G (tullock γ)) (start r, ∅) σ) ∧ (¬ ∃ σ, IsMixMPE (gameS χ G (tullock γ)) (start r) σ) ∧ ¬ ∃ s, IsMPE (gameS χ G (tullock γ)) (start r) s := by
  obtain ⟨e, he, hh⟩ := choice_names hn hχ
  obtain ⟨G, q, hG, B, hc, hq⟩ := fork_named e he
  obtain ⟨r, hr, H⟩ := takes_none h0 h1 B hc hq
  exact ⟨G, r, hG, hr, H _ (gameS_nice h0 h1 hχ hG) gameS_sp rfl rfl fun c a _ ht _ _ _ _ => by show χ (e 4) a.targets = e 0; rw [ht]; exact hh⟩

/-- **`γ ≥ 1/2`, five or more rulers, every rule of this kind**: a connected map without any equilibrium on an open set of armies. -/
theorem gameS_open (h0 : 0 < γ) (h1 : γ < 1) (h2 : 1 / 2 ≤ γ) (hn : 5 ≤ n) {χ : Fin n → Finset (Fin n) → Fin n} (hχ : Choice χ) : ∃ G : SimpleGraph (Fin n), G.Connected ∧
    ∃ O : Set (Fin n → ℝ), IsOpen O ∧ O.Nonempty ∧ ∀ r ∈ O, (∀ v, 0 < r v) ∧ (¬ ∃ σ, SR03.IsSPE (gameS χ G (tullock γ)) (start r, ∅) σ) ∧
      (¬ ∃ σ, IsMixMPE (gameS χ G (tullock γ)) (start r) σ) ∧ ¬ ∃ s, IsMPE (gameS χ G (tullock γ)) (start r) s := by
  obtain ⟨e, he, hh⟩ := choice_names hn hχ
  obtain ⟨G, q, hG, B, hc, hq⟩ := fork_named e he
  obtain ⟨O, o1, o2, o3⟩ := takes_open h0 h1 h2 B hc hq
  refine ⟨G, hG, O, o1, o2, fun r hr => ⟨(o3 r hr).1, (o3 r hr).2 _ (gameS_nice h0 h1 hχ hG) gameS_sp rfl rfl fun c a _ ht _ _ _ _ => ?_⟩⟩
  show χ (e 4) a.targets = e 0; rw [ht]; exact hh

/-- **Every rule that depends on the loser and on the set of attacked rulers has the same boundary**: an equilibrium with memory exists on every connected map with `n` rulers and for all positive armies if and only
if `n ≤ 4`. -/
theorem gameS_exists_spe_iff (h0 : 0 < γ) (h1 : γ < 1) {χ : Fin n → Finset (Fin n) → Fin n} (hχ : Choice χ) :
    (∀ (G : SimpleGraph (Fin n)) (r : Fin n → ℝ), G.Connected → (∀ v, 0 < r v) → ∃ σ, SR03.IsSPE (gameS χ G (tullock γ)) (start r, ∅) σ) ↔ n ≤ 4 := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨G, r, hG, hr, b, -⟩ := gameS_none h0 h1 (by omega : 5 ≤ n) hχ
    exact b (h G r hG hr)
  · intro hn G r hG hr
    refine exists_spe_le_four' (gameS_nice h0 h1 hχ hG) ?_ (Good.start hr) ((card_le_univ _).trans (by simpa using hn))
    show ContinuousOn (tullock γ) (Set.Ici 0)
    exact fun x hx => (Real.continuousAt_rpow_const _ _ (Or.inr h0.le)).continuousWithinAt

end SR06
