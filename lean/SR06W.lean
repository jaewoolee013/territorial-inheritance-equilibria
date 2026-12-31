/- SR06W: from five blocks to open sets of armies for any number of rulers and any unit of measurement. -/
import SR05ZA
import SR06CH
import SR06V

open Finset Filter Topology

namespace SR06

open Real SR01 SR03 SR03.Mix SR04 SR05

variable {γ : ℝ} {n : ℕ} {G : SimpleGraph (Fin n)} {e : Fin 5 → Fin n} {q : Fin n → Fin 5}

/-- The armies of the blocks. -/
def vec (x : P5) : Fin 5 → ℝ := ![x.1, x.2.1, x.2.2.2.1, x.2.2.2.2, x.2.2.1]

def Pos5 (x : P5) : Prop := 0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2.1 ∧ 0 < x.2.2.2.1 ∧ 0 < x.2.2.2.2
def Sum5 (x : P5) : Prop := x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2 = 1

theorem five_gen (B : Blocks e q) {M : Model (Fin n)} (hq : Fork5 (quo M.G q)) (x : P5) :
    Five M (up e q (start (vec x))) (e 0) (e 1) (e 4) (e 2) (e 3) x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  have ne : ∀ a b : Fin 5, a ≠ b → e a ≠ e b := fun a b h h' => h (B.inj h')
  have nb := quo_nbr (M := M) B (vec x)
  refine ⟨ne _ _ (by decide), ne _ _ (by decide), ne _ _ (by decide), ne _ _ (by decide), ne _ _ (by decide), ne _ _ (by decide), ne _ _ (by decide),
    ne _ _ (by decide), ne _ _ (by decide), ne _ _ (by decide), ?_, (nb _ _).2 hq.a01, (nb _ _).2 hq.a04, (nb _ _).2 hq.a42, (nb _ _).2 hq.a43,
    fun h => hq.n02 ((nb _ _).1 h), fun h => hq.n03 ((nb _ _).1 h), fun h => hq.n12 ((nb _ _).1 h),
    fun h => hq.n13 ((nb _ _).1 h), fun h => hq.n23 ((nb _ _).1 h), ?_, ?_, ?_, ?_, ?_⟩
  · rw [up_active B]
    have : (start (vec x)).active = {0, 1, 4, 2, 3} := by
      have : (start (vec x)).active = univ := by simp [start, Config.active]
      rw [this]; decide
    rw [this]; simp [image_insert]
  all_goals rw [up_res B]; simp [start, vec]

/-- An open set of armies whose blocks are proportional to vectors near `x0`. -/
theorem open_fork (B : Blocks e q) {x0 : P5} (p0 : Pos5 x0) (s0 : Sum5 x0) {N : Set P5} (hN : N ∈ 𝓝 x0) :
    ∃ O : Set (Fin n → ℝ), IsOpen O ∧ O.Nonempty ∧ ∀ r ∈ O, (∀ v, 0 < r v) ∧ ∃ x ∈ N, Sum5 x ∧ ∃ T > 0, bsum q r = fun u => T * vec x u := by
  obtain ⟨N', hN', oN, mN⟩ := mem_nhds_iff.1 hN
  let f : (Fin n → ℝ) → P5 := fun r => (bsum q r 0 / ∑ v, r v, bsum q r 1 / ∑ v, r v, bsum q r 4 / ∑ v, r v, bsum q r 2 / ∑ v, r v, bsum q r 3 / ∑ v, r v)
  have ne : (univ : Finset (Fin n)).Nonempty := ⟨e 0, mem_univ _⟩
  have fib : ∀ r : Fin n → ℝ, bsum q r 0 + bsum q r 1 + bsum q r 4 + bsum q r 2 + bsum q r 3 = ∑ v, r v := fun r => by
    rw [← sum_fiberwise univ q r, Fin.sum_univ_five]; unfold bsum; ring
  have cb : ∀ u, Continuous fun r : Fin n → ℝ => bsum q r u := fun u => by unfold bsum; fun_prop
  have cs : Continuous fun r : Fin n → ℝ => ∑ v, r v := by fun_prop
  have oP : IsOpen {r : Fin n → ℝ | ∀ v, 0 < r v} := by
    have : {r : Fin n → ℝ | ∀ v, 0 < r v} = ⋂ v, {r | 0 < r v} := by ext; simp
    rw [this]; exact isOpen_iInter_of_finite fun v => isOpen_lt continuous_const (continuous_apply v)
  have sp : ∀ r : Fin n → ℝ, (∀ v, 0 < r v) → 0 < ∑ v, r v := fun r hr => sum_pos (fun v _ => hr v) ne
  have cf : ContinuousOn f {r : Fin n → ℝ | ∀ v, 0 < r v} := by
    have : ∀ u, ContinuousOn (fun r : Fin n → ℝ => bsum q r u / ∑ v, r v) {r : Fin n → ℝ | ∀ v, 0 < r v} := fun u =>
      (cb u).continuousOn.div cs.continuousOn fun r hr => (sp r hr).ne'
    exact (this 0).prodMk ((this 1).prodMk ((this 4).prodMk ((this 2).prodMk (this 3))))
  refine ⟨{r | ∀ v, 0 < r v} ∩ f ⁻¹' N', cf.isOpen_inter_preimage oP oN, ?_, ?_⟩
  · obtain ⟨p1, p2, p3, p4, p5⟩ := p0
    obtain ⟨r, hr, hb⟩ := split_res (r0 := vec x0) B (by intro u; fin_cases u <;> simpa [vec])
    refine ⟨r, hr, ?_⟩
    have S1 : ∑ v, r v = 1 := by
      rw [← fib r, hb]; unfold Sum5 at s0; simp only [vec]; simpa using s0
    show f r ∈ N'
    have : f r = x0 := by
      simp only [f, S1, hb, div_one]; simp [vec]
    rw [this]; exact mN
  · rintro r ⟨hr, hf⟩
    have S := sp r hr
    refine ⟨hr, f r, hN' hf, ?_, ∑ v, r v, S, ?_⟩
    · show bsum q r 0 / ∑ v, r v + bsum q r 1 / ∑ v, r v + bsum q r 4 / ∑ v, r v + bsum q r 2 / ∑ v, r v + bsum q r 3 / ∑ v, r v = 1
      rw [← add_div, ← add_div, ← add_div, ← add_div, fib r, div_self S.ne']
    · funext u
      fin_cases u <;> simp [vec, f] <;> field_simp

theorem Sys.scale {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {K : Config V → Finset V → Set (V → ℝ)} {t : ℝ} (hh : HeirOK M) (hs : HeirSp M)
    (hall : ∀ c i a, M.allow c i a) (hf : M.f = tullock γ) (ht : 0 < t) (H : Sys M K) : Sys M (Ks t K) := by
  refine ⟨fun c P v hv => good_sc ht (H.good _ _ _ hv), fun c P v hv hd => ?_, fun c P v hv hd => ?_⟩
  · have := H.done _ _ _ hv hd
    funext j; exact mul_left_cancel₀ ht.ne' (congrFun this j)
  · obtain ⟨D, d1, d2⟩ := H.step _ _ _ hv hd
    refine ⟨fun i j => t⁻¹ * D i j, fun j => ?_, fun i hi => ask_sp hh hs hall hf ht (good_sc ht (H.good _ _ _ hv)) (d2 i hi)⟩
    have := d1 j
    rw [← mul_sum]
    change t * v j * ((c.active \ P).card : ℝ) = ∑ i ∈ c.active \ P, D i j at this
    rw [← this]; field_simp

theorem full_scale {K : Config (Fin n) → Finset (Fin n) → Set (Fin n → ℝ)} {t : ℝ} (ht : 0 < t) (H : SR05.Full K) : SR05.Full (Ks t K) := by
  intro c P v hv
  have : ∑ j, t * v j = ∑ j, t * c.res j := H _ _ _ hv
  rw [← mul_sum, ← mul_sum] at this
  exact mul_left_cancel₀ ht.ne' this

/-- No equilibrium payoffs in the state with the armies `x`. -/
def None5 (M : Model (Fin n)) (e : Fin 5 → Fin n) (x : P5) : Prop :=
  ∀ {K : Config (Fin n) → Finset (Fin n) → Set (Fin n → ℝ)} {c : Config (Fin n)}, Sys M K → SR05.Full K →
    Five M c (e 0) (e 1) (e 4) (e 2) (e 3) x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 → K c {e 1, e 4, e 2, e 3} = ∅

/-- **No equilibrium of any kind** when the blocks have armies proportional to `x`. -/
theorem none_of_five (B : Blocks e q) (hc : ∀ u, (G.induce {v | q v = u}).Preconnected) (hq : Fork5 (quo G q)) {M : Model (Fin n)} (N : Nice M) (hs : HeirSp M)
    (hG : M.G = G) (hf : M.f = tullock γ) {x : P5} (N5 : None5 M e x) {r : Fin n → ℝ} (hr : ∀ v, 0 < r v) {T : ℝ} (hT : 0 < T) (hb : bsum q r = fun u => T * vec x u) :
    (¬ ∃ σ, IsSPE M (start r, ∅) σ) ∧ (¬ ∃ σ, IsMixMPE M (start r) σ) ∧ ¬ ∃ s, IsMPE M (start r) s := by
  subst hG
  have hre := reach_blocks (M := M) B N.all hc hr
  rw [hb] at hre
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
  have spe : ¬ ∃ σ, IsSPE M (start r, ∅) σ := by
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

/-- **From five blocks to an open set of armies.** -/
theorem open_none (B : Blocks e q) (hc : ∀ u, (G.induce {v | q v = u}).Preconnected) (hq : Fork5 (quo G q)) {R : Model (Fin n) → Prop} {x0 : P5} (p0 : Pos5 x0) (s0 : Sum5 x0)
    (hN : ∀ᶠ x in 𝓝 x0, Sum5 x → ∀ M : Model (Fin n), Nice M → M.f = tullock γ → R M → None5 M e x) :
    ∃ O : Set (Fin n → ℝ), IsOpen O ∧ O.Nonempty ∧ ∀ r ∈ O, (∀ v, 0 < r v) ∧ ∀ M : Model (Fin n), Nice M → HeirSp M → M.G = G → M.f = tullock γ → R M →
      (¬ ∃ σ, IsSPE M (start r, ∅) σ) ∧ (¬ ∃ σ, IsMixMPE M (start r) σ) ∧ ¬ ∃ s, IsMPE M (start r) s := by
  obtain ⟨O, o1, o2, o3⟩ := open_fork (n := n) B p0 s0 hN
  refine ⟨O, o1, o2, fun r hr => ?_⟩
  obtain ⟨h, x, hx, sx, T, hT, hb⟩ := o3 r hr
  exact ⟨h, fun M N hs hG hf hR => none_of_five B hc hq N hs hG hf (hx sx M N hf hR) h hT hb⟩

end SR06
