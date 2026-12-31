/- SR06ZS: **ties decided by the attacker**: after a total defeat the land goes to an attacked ruler with the highest score, and among equals the attacker himself chooses. For scores that fall in the army and in
the stake of the attacked ruler (the poorest ruler inherits, the smallest stake inherits) an equilibrium with memory exists on every connected map with `n` rulers and for all positive armies if and only if
`n ≤ 4`: the choice at ties does not help, because the ruler whose inheritance jumps is the only one with the highest score. (For the largest stake the choice helps, `max_exists`.) -/
import SR06ZK
import SR06ZQ

open Finset Filter Topology

namespace SR06

open Real SR01 SR03 SR03.Mix SR04 SR05

variable {γ : ℝ} {n : ℕ}

/-- For every map `G` a game `F G`, in which `e 0` inherits for sure when `e 4` has attacked exactly `e 0`, `e 2`, `e 3` and lost everywhere, `e 0` having the smallest army and the smallest stake against him. -/
structure Drops (γ : ℝ) (F : SimpleGraph (Fin n) → LModel (Fin n)) (e : Fin 5 → Fin n) : Prop where
  inj : Function.Injective e
  G : ∀ G, (F G).G = G
  lx : ∀ G, G.Connected → Lx γ (F G)
  drop : ∀ G, G.Connected → ∀ c (b : Act (Fin n)), b.1.Valid (F G).G c (e 4) → b.1.targets = {e 0, e 2, e 3} → c.res (e 0) < c.res (e 2) → c.res (e 0) < c.res (e 3) →
    b.1.stake (e 0) < b.1.stake (e 2) → b.1.stake (e 0) < b.1.stake (e 3) → (F G).lot c (e 4) b (e 0) = 1 ∧ (F G).lot c (e 4) b (e 2) = 0 ∧ (F G).lot c (e 4) b (e 3) = 0

section
variable {F : SimpleGraph (Fin n) → LModel (Fin n)} {e : Fin 5 → Fin n}

/-- Everything that is needed for the fork. -/
theorem drop_core (h0 : 0 < γ) (h1 : γ < 1) (D : Drops γ F e) : ∃ (G : SimpleGraph (Fin n)) (q : Fin n → Fin 5) (r0 : Fin n → ℝ) (x0 : P5), G.Connected ∧ (∀ v, 0 < r0 v) ∧ bsum q r0 = vec x0 ∧
    Sum5 x0 ∧ x0.2.2.2.1 = x0.2.2.2.2 ∧ ∀ᶠ x in 𝓝 x0, (1 / 2 ≤ γ ∨ x.2.2.2.1 = x.2.2.2.2) → Sum5 x → ∀ r : Fin n → ℝ, (∀ v, 0 < r v) → bsum q r = vec x →
      ¬ ∃ σ, IsSPE (F G) (start r, ∅) σ := by
  have he := D.inj
  obtain ⟨G, q, hG, B, hc, hq⟩ := fork_named e he
  obtain ⟨x0, p0, s0, e0, hN⟩ := jump_noneL h0 h1 (p0 := 1) (pk := 0) (pm := 0) one_pos le_rfl le_rfl (by norm_num)
  obtain ⟨r0, hr0, hb0⟩ := split_res (r0 := vec x0) B (by obtain ⟨p1, p2, p3, p4, p5⟩ := p0; intro u; fin_cases u <;> simpa [vec])
  refine ⟨G, q, r0, x0, hG, hr0, hb0, s0, e0, hN.mono fun x hx h2 sx r hr hb => ?_⟩
  refine none_of_fiveL B hc hq (D.lx G hG).rule (by rw [(D.lx G hG).f]; exact (tullock_poor h0 h1).pos) (D.G G) (fun gc five => ?_) hr hb
  exact hx h2 sx (D.lx G hG) gc (D.drop G hG) five

/-- **No equilibrium with memory** for some connected map and some positive armies, for every `γ`. -/
theorem drop_none (h0 : 0 < γ) (h1 : γ < 1) (D : Drops γ F e) : ∃ (G : SimpleGraph (Fin n)) (r : Fin n → ℝ), G.Connected ∧ (∀ v, 0 < r v) ∧ ¬ ∃ σ, IsSPE (F G) (start r, ∅) σ := by
  obtain ⟨G, q, r0, x0, hG, hr0, hb0, s0, e0, hN⟩ := drop_core h0 h1 D
  exact ⟨G, r0, hG, hr0, hN.self_of_nhds (Or.inr e0) s0 r0 hr0 hb0⟩

/-- **`γ ≥ 1/2`: the failure holds on a relatively open set of the simplex of armies with total 1.** -/
theorem drop_open (h0 : 0 < γ) (h1 : γ < 1) (h2 : 1 / 2 ≤ γ) (D : Drops γ F e) : ∃ G : SimpleGraph (Fin n), G.Connected ∧
    ∃ O : Set (Fin n → ℝ), IsOpen O ∧ (∃ r ∈ O, (∀ v, 0 < r v) ∧ ∑ v, r v = 1) ∧ ∀ r ∈ O, (∀ v, 0 < r v) → ∑ v, r v = 1 → ¬ ∃ σ, IsSPE (F G) (start r, ∅) σ := by
  obtain ⟨G, q, r0, x0, hG, hr0, hb0, s0, e0, hN⟩ := drop_core h0 h1 D
  let f : (Fin n → ℝ) → P5 := fun r => (bsum q r 0, bsum q r 1, bsum q r 4, bsum q r 2, bsum q r 3)
  have fib : ∀ r : Fin n → ℝ, bsum q r 0 + bsum q r 1 + bsum q r 4 + bsum q r 2 + bsum q r 3 = ∑ v, r v := fun r => by
    rw [← sum_fiberwise univ q r, Fin.sum_univ_five]; unfold bsum; ring
  have cf : Continuous f := by
    have cb : ∀ u, Continuous fun r : Fin n → ℝ => bsum q r u := fun u => by unfold bsum; fun_prop
    exact (cb 0).prodMk ((cb 1).prodMk ((cb 4).prodMk ((cb 2).prodMk (cb 3))))
  have vf : ∀ r, vec (f r) = bsum q r := fun r => by funext u; fin_cases u <;> simp [vec, f]
  have f0 : f r0 = x0 := by simp only [f, hb0]; simp [vec]
  have N1 := (cf.tendsto r0).eventually (by rw [f0]; exact hN)
  obtain ⟨O, hO, oO, mO⟩ := eventually_nhds_iff.1 N1
  refine ⟨G, hG, O, oO, ⟨r0, mO, hr0, ?_⟩, fun r hr hp h1' => hO r hr (Or.inl h2) (by show bsum q r 0 + bsum q r 1 + bsum q r 4 + bsum q r 2 + bsum q r 3 = 1; rw [fib, h1']) r hp (vf r).symm⟩
  rw [← fib r0, hb0]; unfold Sum5 at s0; simp only [vec]; simpa using s0

/-- **Six or more rulers: the same for every `γ`.** -/
theorem drop_open_all (h0 : 0 < γ) (h1 : γ < 1) (hn : 6 ≤ n) (D : Drops γ F e) : ∃ G : SimpleGraph (Fin n), G.Connected ∧
    ∃ O : Set (Fin n → ℝ), IsOpen O ∧ (∃ r ∈ O, (∀ v, 0 < r v) ∧ ∑ v, r v = 1) ∧ ∀ r ∈ O, (∀ v, 0 < r v) → ∑ v, r v = 1 → ¬ ∃ σ, IsSPE (F G) (start r, ∅) σ := by
  have he := D.inj
  obtain ⟨G, q, hG, B, hx, hq⟩ := fork_named' e he
  obtain ⟨x0, p0, s0, e0, hN⟩ := jump_noneL h0 h1 (p0 := 1) (pk := 0) (pm := 0) one_pos le_rfl le_rfl (by norm_num)
  obtain ⟨N', hN', oN, mN⟩ := mem_nhds_iff.1 hN
  let Fv : (Fin n → ℝ) → P5 := fun r => (bsum q r 0, bsum q r 1, bsum q r 4, bsum q r 2, bsum q r 3)
  have fib : ∀ r : Fin n → ℝ, bsum q r 0 + bsum q r 1 + bsum q r 4 + bsum q r 2 + bsum q r 3 = ∑ v, r v := fun r => by
    rw [← sum_fiberwise univ q r, Fin.sum_univ_five]; unfold bsum; ring
  have cb : ∀ u, Continuous fun r : Fin n → ℝ => bsum q r u := fun u => by unfold bsum; fun_prop
  have cF : Continuous Fv := (cb 0).prodMk ((cb 1).prodMk ((cb 4).prodMk ((cb 2).prodMk (cb 3))))
  have cl : Continuous lev := by unfold lev; fun_prop
  have cg : Continuous (fun r => lev (Fv r)) := cl.comp cF
  have oP : IsOpen {r : Fin n → ℝ | ∀ v, 0 < r v} := by
    have : {r : Fin n → ℝ | ∀ v, 0 < r v} = ⋂ v, {r | 0 < r v} := by ext; simp
    rw [this]; exact isOpen_iInter_of_finite fun v => isOpen_lt continuous_const (continuous_apply v)
  have o2 : IsOpen {r : Fin n → ℝ | bsum q r 2 < bsum q r 3} := isOpen_lt (cb 2) (cb 3)
  have o3 : IsOpen {r : Fin n → ℝ | bsum q r 3 - bsum q r 2 < r (e 4)} := isOpen_lt ((cb 3).sub (cb 2)) (continuous_apply _)
  refine ⟨G, hG, (fun r => lev (Fv r)) ⁻¹' N' ∩ ({r | bsum q r 2 < bsum q r 3} ∩ {r | bsum q r 3 - bsum q r 2 < r (e 4)}), (oN.preimage cg).inter (o2.inter o3), ?_, ?_⟩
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
    have mem0 : r ∈ {r : Fin n → ℝ | ∀ v, 0 < r v} ∩ (fun r => lev (Fv r)) ⁻¹' N' := by
      refine ⟨hr, ?_⟩
      have : lev (Fv r) = x0 := by
        have h1 : lev (Fv r) = (x0.1, x0.2.1, x0.2.2.1 - (x0.2.2.2.2 - x0.2.2.2.1), x0.2.2.2.2, x0.2.2.2.2) := by
          simp only [Fv, hb, lev]; simp [vec]
        rw [h1, ← e0, sub_self, sub_zero]
        exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl e0)))
      show lev (Fv r) ∈ N'
      rw [this]; exact mN
    have ev1 : ∀ᶠ τ in 𝓝 (0:ℝ), ρ τ ∈ {r : Fin n → ℝ | ∀ v, 0 < r v} ∩ (fun r => lev (Fv r)) ⁻¹' N' :=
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
    have GG : (F G).G = G := D.G G
    have T := tilt (M := (F G).at (e 0)) B (fun _ _ _ => trivial) (by show Extra (F G).G e q; rw [GG]; exact hx) hr hz (sub_pos.2 h2) h3
    have sm : (lev (Fv r)).1 + (lev (Fv r)).2.1 + (lev (Fv r)).2.2.1 + (lev (Fv r)).2.2.2.1 + (lev (Fv r)).2.2.2.2 = 1 := by
      have f1 := fib r
      show bsum q r 0 + bsum q r 1 + (bsum q r 4 - (bsum q r 3 - bsum q r 2)) + bsum q r 3 + bsum q r 3 = 1
      linarith
    refine none_of_reachL (x := lev (Fv r)) B hq (D.lx G hG).rule (by rw [(D.lx G hG).f]; exact (tullock_poor h0 h1).pos) (D.G G) (fun gc five => ?_) hr ?_
    · exact hN' hF (Or.inr rfl) sm (D.lx G hG) gc (D.drop G hG) five
    · have : (fun u => bsum q r u + (if u = 2 then bsum q r 3 - bsum q r 2 else if u = 4 then -(bsum q r 3 - bsum q r 2) else 0)) = vec (lev (Fv r)) := by
        funext u
        fin_cases u <;> simp [vec, lev, Fv]; ring
      rw [← this]; exact T

end

/-! ### The rules -/

/-- The game with the rule "the highest score inherits, among equals the attacker chooses": he writes the name of the heir on his plan. (For a name that is not allowed the entry of the table does not matter.) -/
noncomputable def gameA (φ : ℝ → ℝ → ℝ) (G : SimpleGraph (Fin n)) (f : ℝ → ℝ) : LModel (Fin n) where
  G := G
  f := f
  tag c _ a t := t ∈ best φ c a
  lot c _ b h := if b.2 ∈ best φ c b.1 then (if h = b.2 then 1 else 0) else if H : (best φ c b.1).Nonempty then (if h = H.choose then 1 else 0) else 0

/-- The score falls when the attacked ruler is richer and has met a larger stake. -/
def Low (φ : ℝ → ℝ → ℝ) : Prop := ∀ r r' x x', r < r' → x < x' → φ r' x' < φ r x

variable {φ : ℝ → ℝ → ℝ} {G : SimpleGraph (Fin n)} {f : ℝ → ℝ}

theorem gameA_rule : Rule (gameA φ G f) where
  lott := ⟨fun c i a t h _ _ _ => by
      show 0 ≤ if t ∈ best φ c a then (if h = t then (1:ℝ) else 0) else if H : (best φ c a).Nonempty then (if h = H.choose then 1 else 0) else 0
      split_ifs <;> norm_num, fun c i a t _ ht => by
      have ht : t ∈ best φ c a := ht
      show ∑ h ∈ a.targets, (if t ∈ best φ c a then (if h = t then (1:ℝ) else 0) else if H : (best φ c a).Nonempty then (if h = H.choose then 1 else 0) else 0) = 1
      simp only [ht, ite_true]
      rw [sum_ite_eq' a.targets t (fun _ => (1:ℝ)), ite_eq_left ((filter_subset _ _ : best φ c a ⊆ a.targets) ht)]⟩
  tag := fun c _ a ha => best_ne c a ha.nonempty

theorem best_low (hφ : Low φ) {c : Config (Fin n)} {a : Attack (Fin n)} {o k m : Fin n} (e : a.targets = {o, k, m}) (r1 : c.res o < c.res k) (r2 : c.res o < c.res m)
    (s1 : a.stake o < a.stake k) (s2 : a.stake o < a.stake m) : best φ c a = {o} := by
  have h1 : φ (c.res k) (a.stake k) < φ (c.res o) (a.stake o) := hφ _ _ _ _ r1 s1
  have h2 : φ (c.res m) (a.stake m) < φ (c.res o) (a.stake o) := hφ _ _ _ _ r2 s2
  unfold best
  rw [e]
  ext j; simp only [mem_filter, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
  constructor
  · rintro ⟨rfl | rfl | rfl, a1, a2, a3⟩
    · rfl
    · exact absurd a1 (not_le.2 h1)
    · exact absurd a1 (not_le.2 h2)
  · rintro rfl; exact ⟨Or.inl rfl, le_rfl, h1.le, h2.le⟩

theorem gameA_drops (hφ : Low φ) {e : Fin 5 → Fin n} (he : Function.Injective e) : Drops γ (fun G => gameA φ G (tullock γ)) e where
  inj := he
  G _ := rfl
  lx _ hG := ⟨gameA_rule, rfl, hG⟩
  drop G _ c b _ ht r1 r2 s1 s2 := by
    have B := best_low hφ ht r1 r2 s1 s2
    have key : ∀ h, (gameA φ G (tullock γ)).lot c (e 4) b h = if h = e 0 then 1 else 0 := by
      intro h
      show (if b.2 ∈ best φ c b.1 then (if h = b.2 then (1:ℝ) else 0) else if H : (best φ c b.1).Nonempty then (if h = H.choose then 1 else 0) else 0) = _
      by_cases h2 : b.2 ∈ best φ c b.1
      · have : b.2 = e 0 := by rw [B] at h2; exact mem_singleton.1 h2
        rw [ite_eq_left h2, this]
      · have H : (best φ c b.1).Nonempty := by rw [B]; exact singleton_nonempty _
        have : H.choose = e 0 := mem_singleton.1 (B ▸ H.choose_spec : H.choose ∈ ({e 0} : Finset (Fin n)))
        rw [ite_eq_right h2, dite_eq_left H, this]
    rw [key, key, key]
    simp [he.ne (by decide : (2 : Fin 5) ≠ 0), he.ne (by decide : (3 : Fin 5) ≠ 0)]

/-- **The poorest or least attacked ruler inherits, ties decided by the attacker: the boundary is `n ≤ 4`.** -/
theorem gameA_exists_spe_iff (h0 : 0 < γ) (h1 : γ < 1) (hφ : Low φ) :
    (∀ (G : SimpleGraph (Fin n)) (r : Fin n → ℝ), G.Connected → (∀ v, 0 < r v) → ∃ σ, IsSPE (gameA φ G (tullock γ)) (start r, ∅) σ) ↔ n ≤ 4 := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨G, r, hG, hr, b⟩ := drop_none h0 h1 (gameA_drops hφ (Fin.castLE_injective (by omega : 5 ≤ n)))
    exact b (h G r hG hr)
  · intro hn G r hG hr
    exact exists_spe_le_four gameA_rule ((⟨gameA_rule, rfl, hG⟩ : Lx γ (gameA φ G (tullock γ))).reg h0 h1) (tullock_poor h0 h1) hG (Good.start hr) ((card_le_univ _).trans (by simpa using hn))

/-- The failure holds on relatively open sets: for five rulers if `γ ≥ 1/2`, for six or more rulers for every `γ`. -/
theorem gameA_open (h0 : 0 < γ) (h1 : γ < 1) (hn : 5 ≤ n) (h : 1 / 2 ≤ γ ∨ 6 ≤ n) (hφ : Low φ) : ∃ G : SimpleGraph (Fin n), G.Connected ∧
    ∃ O : Set (Fin n → ℝ), IsOpen O ∧ (∃ r ∈ O, (∀ v, 0 < r v) ∧ ∑ v, r v = 1) ∧ ∀ r ∈ O, (∀ v, 0 < r v) → ∑ v, r v = 1 → ¬ ∃ σ, IsSPE (gameA φ G (tullock γ)) (start r, ∅) σ := by
  have D := gameA_drops (γ := γ) (n := n) hφ (Fin.castLE_injective hn)
  rcases h with h | h
  · exact drop_open h0 h1 h D
  · exact drop_open_all h0 h1 h D

/-- The two rules: the poorest attacked ruler, the attacked ruler with the smallest stake. -/
theorem two_choices (n : ℕ) (h0 : 0 < γ) (h1 : γ < 1) : ∀ φ ∈ ({fun r _ => -r, fun _ x => -x} : Set (ℝ → ℝ → ℝ)),
    ((∀ (G : SimpleGraph (Fin n)) (r : Fin n → ℝ), G.Connected → (∀ v, 0 < r v) → ∃ σ, IsSPE (gameA φ G (tullock γ)) (start r, ∅) σ) ↔ n ≤ 4) := by
  intro φ hφ
  refine gameA_exists_spe_iff h0 h1 ?_
  rcases hφ with rfl | rfl
  · exact fun r r' x x' h _ => neg_lt_neg h
  · exact fun r r' x x' _ h => neg_lt_neg h

end SR06
