/- SR06X: **the largest stake inherits: a subgame perfect equilibrium is guaranteed exactly up to four rulers.** -/
import SR06W
import SR06F

open Finset Filter Topology

namespace SR06

open Real SR01 SR03 SR03.Mix SR04 SR05

variable {γ : ℝ} {n : ℕ}

/-- After a total defeat the land goes to an attacked ruler against whom the largest army was sent; when two rulers were attacked with equal armies, `τ` decides. -/
structure Largest (τ : Fin n → Fin n → Fin n) (M : Model (Fin n)) : Prop where
  top : ∀ c i a, a.targets.Nonempty → M.heir c i a ∈ a.targets ∧ ∀ t ∈ a.targets, a.stake t ≤ a.stake (M.heir c i a)
  tie : ∀ c i a x y, x ≠ y → a.targets = {x, y} → a.stake x = a.stake y → M.heir c i a = τ x y

/-- Among four rulers one wins ties against two others. -/
theorem two_ties {V : Type} (τ : V → V → V) (h : ∀ x y, x ≠ y → τ x y = x ∨ τ x y = y) (hs : ∀ x y, τ x y = τ y x) {a b c d : V} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c)
    (bd : b ≠ d) (cd : c ≠ d) : ∃ o u m : V, o ≠ u ∧ o ≠ m ∧ u ≠ m ∧ τ o m = m ∧ τ u m = m := by
  rcases h a d ad with h1 | h1
  · rcases h a b ab with h2 | h2
    · exact ⟨d, b, a, bd.symm, ad.symm, ab.symm, by rw [hs]; exact h1, by rw [hs]; exact h2⟩
    · rcases h a c ac with h3 | h3
      · exact ⟨d, c, a, cd.symm, ad.symm, ac.symm, by rw [hs]; exact h1, by rw [hs]; exact h3⟩
      · rcases h b c bc with h4 | h4
        · exact ⟨a, c, b, ac, ab, bc.symm, h2, by rw [hs]; exact h4⟩
        · exact ⟨a, b, c, ab, ac, bc, h3, h4⟩
  · rcases h b d bd with h2 | h2
    · rcases h a b ab with h3 | h3
      · rcases h b c bc with h4 | h4
        · exact ⟨d, c, b, cd.symm, bd.symm, bc.symm, by rw [hs]; exact h2, by rw [hs]; exact h4⟩
        · rcases h c d cd with h5 | h5
          · exact ⟨b, d, c, bd, bc, cd.symm, h4, by rw [hs]; exact h5⟩
          · exact ⟨a, c, d, ac, ad, cd, h1, h5⟩
      · exact ⟨a, d, b, ad, ab, bd.symm, h3, by rw [hs]; exact h2⟩
    · exact ⟨a, b, d, ab, ad, bd, h1, h2⟩

/-- The largest stake decides between two rulers. -/
theorem Largest.big {τ : Fin n → Fin n → Fin n} {M : Model (Fin n)} (L : Largest τ M) {i j k m : Fin n} (km : k ≠ m) (ht : τ k m = m) (c' : Config (Fin n)) : BigR M c' i j k m := by
  intro a _ _ e
  have hk : k ∈ a.targets := by rw [e]; simp
  have hm : m ∈ a.targets := by rw [e]; simp
  have ek : SR04.stk a k = a.stake k := by rw [SR04.stk, ite_eq_left hk]
  have em : SR04.stk a m = a.stake m := by rw [SR04.stk, ite_eq_left hm]
  obtain ⟨h1, h2⟩ := L.top c' j a ⟨k, hk⟩
  rw [ek, em]
  have h3 : M.heir c' j a = k ∨ M.heir c' j a = m := by rw [e] at h1; simpa using h1
  constructor
  · intro hlt
    rcases h3 with h3 | h3
    · exact h3
    · have := h2 k hk; rw [h3] at this; linarith
  · intro hle
    rcases hle.eq_or_lt with h | h
    · rw [L.tie c' j a k m km e h, ht]
    · rcases h3 with h3 | h3
      · have := h2 m hm; rw [h3] at this; linarith
      · exact h3

/-- A fork with the names of the rulers prescribed. -/
theorem named_fork (hn : 5 ≤ n) {o u m : Fin n} (ou : o ≠ u) (om : o ≠ m) (um : u ≠ m) : ∃ (G : SimpleGraph (Fin n)) (e : Fin 5 → Fin n) (q : Fin n → Fin 5), G.Connected ∧ Blocks e q ∧
    (∀ w, (G.induce {v | q v = w}).Preconnected) ∧ Fork5 (quo G q) ∧ e 0 = o ∧ e 1 = u ∧ e 3 = m := by
  -- a permutation with the right values
  let c : Fin 5 → Fin n := Fin.castLE hn
  have ci : Function.Injective c := Fin.castLE_injective hn
  obtain ⟨ψ, h0, h1, h3⟩ : ∃ ψ : Equiv.Perm (Fin n), ψ (c 0) = o ∧ ψ (c 1) = u ∧ ψ (c 3) = m := by
    let f : Fin n → Fin n := fun x => if x = c 0 then o else if x = c 1 then u else m
    have c01 : c 0 ≠ c 1 := fun h => absurd (ci h) (by decide)
    have c03 : c 0 ≠ c 3 := fun h => absurd (ci h) (by decide)
    have c13 : c 1 ≠ c 3 := fun h => absurd (ci h) (by decide)
    have f0 : f (c 0) = o := by simp [f]
    have f1 : f (c 1) = u := by simp [f, c01.symm]
    have f3 : f (c 3) = m := by simp [f, c03.symm, c13.symm]
    have fi : Set.InjOn f (({c 0, c 1, c 3} : Finset (Fin n)) : Set (Fin n)) := by
      intro x hx y hy hxy
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> first | rfl | (simp only [f0, f1, f3] at hxy; first | exact absurd hxy ou | exact absurd hxy om | exact absurd hxy um | exact absurd hxy ou.symm | exact absurd hxy om.symm | exact absurd hxy um.symm)
    obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (t := (univ : Finset (Fin n))) (by simp) (subset_univ (({c 0, c 1, c 3} : Finset (Fin n)).image f)) fi
    let ψ : Equiv.Perm (Fin n) := g.trans (Equiv.subtypeUnivEquiv fun x => mem_univ x)
    exact ⟨ψ, (hg _ (by simp)).trans f0, (hg _ (by simp)).trans f1, (hg _ (by simp)).trans f3⟩
  let H := (forkT n).comap ψ.symm
  let I : H ≃g forkT n := { toEquiv := ψ.symm, map_rel_iff' := Iff.rfl }
  have B0 := fr_blocks hn
  have quo_eq : quo H (fr ∘ ψ.symm) = quo (forkT n) fr := by
    ext a b
    constructor
    · rintro ⟨h, x, y, h1, h2, h3⟩; exact ⟨h, ψ.symm x, ψ.symm y, h1, h2, h3⟩
    · rintro ⟨h, x, y, h1, h2, h3⟩
      exact ⟨h, ψ x, ψ y, by simpa using h1, by simpa using h2, by show (forkT n).Adj (ψ.symm (ψ x)) (ψ.symm (ψ y)); simpa using h3⟩
  refine ⟨H, ψ ∘ c, fr ∘ ψ.symm, (SimpleGraph.Iso.connected_iff I).2 (forkT_conn hn), ⟨fun w => by simpa using B0.id w⟩, fun w => ?_, by rw [quo_eq]; exact forkT_fork hn, h0, h1, h3⟩
  intro a b
  have := forkT_pre hn w ⟨ψ.symm a.1, a.2⟩ ⟨ψ.symm b.1, b.2⟩
  let φ : (forkT n).induce {v | fr v = w} →g H.induce {v | (fr ∘ ψ.symm) v = w} :=
    { toFun := fun v => ⟨ψ v.1, by show fr (ψ.symm (ψ v.1)) = w; rw [Equiv.symm_apply_apply]; exact v.2⟩
      map_rel' := fun {x y} h => by
        show (forkT n).Adj (ψ.symm (ψ x.1)) (ψ.symm (ψ y.1))
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; exact h }
  have := this.map φ
  simpa [φ] using this

/-- **The largest stake inherits: no guarantee for five or more rulers**, whatever decides ties, for every exponent below one and on an open set of armies. -/
theorem largest_open (h0 : 0 < γ) (h1 : γ < 1) (hn : 5 ≤ n) (τ : Fin n → Fin n → Fin n) (hτ : ∀ x y, x ≠ y → τ x y = x ∨ τ x y = y) (hs : ∀ x y, τ x y = τ y x) :
    ∃ G : SimpleGraph (Fin n), G.Connected ∧ ∃ O : Set (Fin n → ℝ), IsOpen O ∧ O.Nonempty ∧ ∀ r ∈ O, (∀ v, 0 < r v) ∧ ∀ M : Model (Fin n), Nice M → HeirSp M → M.G = G → M.f = tullock γ →
      Largest τ M → (¬ ∃ σ, SR03.IsSPE M (start r, ∅) σ) ∧ (¬ ∃ σ, IsMixMPE M (start r) σ) ∧ ¬ ∃ s, IsMPE M (start r) s := by
  have ne : ∀ a b : Fin 5, a ≠ b → Fin.castLE hn a ≠ Fin.castLE hn b := fun a b h h' => h (Fin.castLE_injective hn h')
  obtain ⟨o, u, m, ou, om, um, t1, t2⟩ := two_ties τ hτ hs (ne 0 1 (by decide)) (ne 0 2 (by decide)) (ne 0 3 (by decide)) (ne 1 2 (by decide)) (ne 1 3 (by decide)) (ne 2 3 (by decide))
  obtain ⟨G, e, q, hG, B, hc, hq, rfl, rfl, rfl⟩ := named_fork hn ou om um
  obtain ⟨x0, p0, s0, hN⟩ := big_none h0 h1
  refine ⟨G, hG, open_none B hc hq (R := Largest τ) p0 s0 (hN.mono fun x hx sx M N hf hR K c Y F five => ?_)⟩
  exact hx sx Y F N hf (fun c' => ⟨hR.big om t1 c', hR.big um t2 c'⟩) five

/-- The game with the rule "the largest stake inherits, the smallest number among equals". -/
noncomputable def gameL (G : SimpleGraph (Fin n)) (f : ℝ → ℝ) : Model (Fin n) where
  G := G
  f := f
  heir _ i a := if h : (a.targets.filter fun j => ∀ t ∈ a.targets, a.stake t ≤ a.stake j).Nonempty then (a.targets.filter fun j => ∀ t ∈ a.targets, a.stake t ≤ a.stake j).min' h else i
  allow _ _ _ := True

theorem gameL_mem {G : SimpleGraph (Fin n)} {f : ℝ → ℝ} (c : Config (Fin n)) (i : Fin n) (a : Attack (Fin n)) (h : a.targets.Nonempty) :
    (gameL G f).heir c i a ∈ a.targets ∧ ∀ t ∈ a.targets, a.stake t ≤ a.stake ((gameL G f).heir c i a) := by
  have ne : (a.targets.filter fun j => ∀ t ∈ a.targets, a.stake t ≤ a.stake j).Nonempty := by
    obtain ⟨j, h1, h2⟩ := exists_max_image a.targets a.stake h
    exact ⟨j, mem_filter.2 ⟨h1, h2⟩⟩
  have e : (gameL G f).heir c i a = (a.targets.filter fun j => ∀ t ∈ a.targets, a.stake t ≤ a.stake j).min' ne := by
    show (if h : _ then _ else _) = _
    rw [dite_eq_left ne]
  rw [e]
  exact mem_filter.1 (min'_mem _ ne)

theorem gameL_largest {G : SimpleGraph (Fin n)} {f : ℝ → ℝ} : Largest min (gameL G f) := by
  refine ⟨gameL_mem, fun c i a x y hxy e hs => ?_⟩
  have key : (a.targets.filter fun j => ∀ t ∈ a.targets, a.stake t ≤ a.stake j) = {x, y} := by
    rw [e]; ext j
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · exact fun h => h.1
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, by rintro t (rfl | rfl); exacts [le_rfl, hs.ge]⟩
      · exact ⟨Or.inr rfl, by rintro t (rfl | rfl); exacts [hs.le, le_rfl]⟩
  have ne : (a.targets.filter fun j => ∀ t ∈ a.targets, a.stake t ≤ a.stake j).Nonempty := by rw [key]; simp
  show (if h : _ then _ else _) = _
  rw [dite_eq_left ne]
  have : ∀ (S : Finset (Fin n)) (hS : S.Nonempty), S = {x, y} → S.min' hS = min x y := by
    rintro S hS rfl
    refine le_antisymm (le_min (min'_le _ _ (by simp)) (min'_le _ _ (by simp))) (le_min' _ _ _ fun t ht => ?_)
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _
  exact this _ ne key

theorem gameL_nice (h0 : 0 < γ) (h1 : γ < 1) {G : SimpleGraph (Fin n)} (hG : G.Connected) : Nice (gameL G (tullock γ)) :=
  ⟨fun c i a h => (gameL_mem c i a h).1, hG, tullock_poor h0 h1, by show tullock γ 0 = 0; rw [tullock_app]; exact zero_rpow h0.ne', fun _ _ _ => trivial⟩

theorem gameL_sc {G : SimpleGraph (Fin n)} {f : ℝ → ℝ} : HeirSp (gameL G f) := by
  intro t ht c i a
  have : ((sa t a).targets.filter fun j => ∀ s ∈ (sa t a).targets, (sa t a).stake s ≤ (sa t a).stake j) = a.targets.filter fun j => ∀ s ∈ a.targets, a.stake s ≤ a.stake j := by
    show (a.targets.filter fun j => ∀ s ∈ a.targets, t * a.stake s ≤ t * a.stake j) = _
    simp only [mul_le_mul_iff_right₀ ht]
  show (if h : _ then _ else _) = (if h : _ then _ else _)
  simp only [this]

/-- The rule "the largest stake inherits, the smallest number among equals", for five or more rulers. -/
theorem gameL_open (h0 : 0 < γ) (h1 : γ < 1) (hn : 5 ≤ n) : ∃ G : SimpleGraph (Fin n), G.Connected ∧ ∃ O : Set (Fin n → ℝ), IsOpen O ∧ O.Nonempty ∧ ∀ r ∈ O, (∀ v, 0 < r v) ∧
    (¬ ∃ σ, SR03.IsSPE (gameL G (tullock γ)) (start r, ∅) σ) ∧ (¬ ∃ σ, IsMixMPE (gameL G (tullock γ)) (start r) σ) ∧ ¬ ∃ s, IsMPE (gameL G (tullock γ)) (start r) s := by
  obtain ⟨G, hG, O, o1, o2, o3⟩ := largest_open h0 h1 hn min (fun x y _ => min_choice x y) min_comm
  exact ⟨G, hG, O, o1, o2, fun r hr => ⟨(o3 r hr).1, (o3 r hr).2 _ (gameL_nice h0 h1 hG) gameL_sc rfl rfl gameL_largest⟩⟩

/-- **The largest stake inherits: a pure subgame perfect equilibrium with memory exists on every connected map with `n` rulers and for all positive armies if and only if `n ≤ 4`.** -/
theorem gameL_exists_spe_iff (n : ℕ) (h0 : 0 < γ) (h1 : γ < 1) :
    (∀ (G : SimpleGraph (Fin n)) (r : Fin n → ℝ), G.Connected → (∀ v, 0 < r v) → ∃ σ, SR03.IsSPE (gameL G (tullock γ)) (start r, ∅) σ) ↔ n ≤ 4 := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨G, hG, O, -, ⟨r, hr⟩, o3⟩ := gameL_open (n := n) h0 h1 (by omega)
    obtain ⟨a, b, -⟩ := o3 r hr
    exact b (h G r hG a)
  · intro hn G r hG hr
    refine exists_spe_le_four' (gameL_nice h0 h1 hG) ?_ (Good.start hr) ((card_le_univ _).trans (by simpa using hn))
    show ContinuousOn (tullock γ) (Set.Ici 0)
    exact fun x hx => (Real.continuousAt_rpow_const _ _ (Or.inr h0.le)).continuousWithinAt

end SR06
