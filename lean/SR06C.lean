/- SR06C: with a rule without jumps an equilibrium with memory exists on every map, for every number of rulers. -/
import SR06B

open Finset Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SR06

open SR01
open SR03 (sumR good_nonneg good_le_sumR limA subseq_box)

variable {V : Type} [Fintype V] [DecidableEq V] {L : LModel V} {c c₀ : Config V} {i j h t : V} {P W : Finset V} {a : Attack V} {o : Out V}
  {K D : Config V → Set (V → ℝ)}

theorem phi_nonempty : ∀ (l : List (Act V)) (c : Config V),
    (∀ c', Good c' → c'.active.card < c.active.card → (K c').Nonempty) →
    (l = [] → (K c).Nonempty) → Good c → VP L i c l → (Phi L K i l c).Nonempty
  | [], c, _, h, _, _ => h rfl
  | b :: l, c, h, _, hc, hv => by
      classical
      have ne : ∀ o, ∃ u : V → ℝ, o ∈ outs i b.1 → u ∈ K (aft c i b.1 o) := fun o => by
        by_cases ho : o ∈ outs i b.1
        · obtain ⟨u, hu⟩ := h _ (good_aft hc hv.1 ho) (card_aft_lt hv.1 ho)
          exact ⟨u, fun _ => hu⟩
        · exact ⟨0, fun e => absurd e ho⟩
      choose u hu using ne
      have fm := full_mem (i := i) hv.1.nonempty
      have lt := card_aft_lt hv.1 fm
      obtain ⟨u', hu'⟩ := phi_nonempty l (aft c i b.1 (full i b.1)) (fun c' g l' => h c' g (l'.trans lt))
        (fun _ => ⟨_, hu _ fm⟩) (good_aft hc hv.1 fm) hv.2.2
      exact ⟨fun j => ∑ o ∈ outs i b.1, pro L c i b o * (if o = full i b.1 then u' else u o) j,
        fun o => if o = full i b.1 then u' else u o, fun o ho e => by simp only [e, ite_false]; exact hu o ho,
        by simp only [ite_true]; exact hu', fun j => rfl⟩

/-- What is known at the current state: values of later rounds and of peace. -/
structure Now (L : LModel V) (K D : Config V → Set (V → ℝ)) (c : Config V) : Prop where
  lott : Lott L
  reg : Reg L.f
  closed : Closed L
  later : Later K c.active.card
  good : Good c
  cl : Cl D c
  bx : Bx D c

theorem Now.lim (H : Now L K D c) {C : ℕ → Config V} {Λ : ℕ → List (Act V)} {w : ℕ → V → ℝ} {w0 : V → ℝ} (hC : Conv C c)
    (hv : ∀ n, VP L i (C n) (Λ n)) (hw : ∀ n, w n ∈ Att L K (D (C n)) i (Λ n) (C n))
    (hl : ∀ j, Tendsto (fun n => w n j) atTop (𝓝 (w0 j))) : ∃ l, VP L i c l ∧ w0 ∈ Att L K (D c) i l c := by
  by_cases hf : ∃ᶠ n in atTop, Λ n = []
  · obtain ⟨φ, hφ, h1⟩ := extraction_of_frequently_atTop hf
    refine ⟨[], trivial, (att_iff (show VP L i c [] from trivial)).2 (Or.inl ⟨rfl, ?_⟩)⟩
    refine H.cl _ (fun n => w (φ n)) _ (hC.sub hφ) (fun n => ?_) fun j => (hl j).comp hφ.tendsto_atTop
    exact (hw (φ n)).1 (h1 n)
  · obtain ⟨n0, h1⟩ := eventually_atTop.1 (not_frequently.1 hf)
    have hφ : StrictMono fun n => n0 + n := fun a b h => Nat.add_lt_add_left h n0
    obtain ⟨l, h2, h3, h4⟩ := plan_lim H.lott H.reg H.closed _ c rfl H.good H.later _ (fun n => Λ (n0 + n)) (fun n => w (n0 + n)) w0
      (hC.sub hφ) (fun n => hv _) (fun n => h1 _ (Nat.le_add_right _ _))
      (fun n => by
        rcases (att_iff (hv _)).1 (hw (n0 + n)) with h | h
        · exact absurd h.1 (h1 _ (Nat.le_add_right _ _))
        · exact h.2) fun j => (hl j).comp hφ.tendsto_atTop
    exact ⟨l, h3, (att_iff h3).2 (Or.inr ⟨h2, h4⟩)⟩

theorem Now.fix (H : Now L K D c) {C : ℕ → Config V} {l : List (Act V)} {Λ : ℕ → List (Act V)} {w : ℕ → V → ℝ} {w0 : V → ℝ}
    (hC : Conv C c) (hl : VP L i c l) (hP : PConv l Λ) (hv : ∀ n, VP L i (C n) (Λ n))
    (hw : ∀ n, w n ∈ Att L K (D (C n)) i (Λ n) (C n)) (hlim : ∀ j, Tendsto (fun n => w n j) atTop (𝓝 (w0 j))) :
    w0 ∈ Att L K (D c) i l c := by
  cases l with
  | nil => exact (att_iff (show VP L i c [] from trivial)).2 (Or.inl ⟨rfl, H.cl _ w _ hC (fun n => (hw n).1 (hP n)) hlim⟩)
  | cons a l =>
    refine (att_iff hl).2 (Or.inr ⟨by simp, plan_cont H.lott H.reg H.closed _ _ c le_rfl (by simp) H.good H.later hl C Λ w w0 hC hP hv
      (fun n => ?_) hlim⟩)
    rcases (att_iff (hv n)).1 (hw n) with h | h
    · obtain ⟨A, L', h1, -⟩ := hP
      rw [h1 n] at h; exact absurd h.1 (by simp)
    · exact h.2

theorem Now.box (H : Now L K D c) {c' : Config V} (hc' : Good c') (he : c'.active.card = c.active.card) (hb : Bx D c') {l : List (Act V)}
    (hl : VP L i c' l) : ∀ w ∈ Att L K (D c') i l c', ∀ j, 0 ≤ w j ∧ w j ≤ sumR c' := by
  intro w hw j
  rcases (att_iff hl).1 hw with h | h
  · exact hb w h.2 j
  · obtain ⟨a, l', rfl⟩ := List.exists_cons_of_ne_nil h.1
    exact phi_box H.lott H.reg (a :: l') c' (fun c'' g l'' => H.later.bx c'' g (he ▸ l'')) (fun e => absurd e (by simp)) hc' hl w h.2 j

theorem subseq_vec {C : ℕ → Config V} (hC : Conv C c) {ι : Type} [Fintype ι] {w : ℕ → ι → ℝ}
    (h : ∀ n j, 0 ≤ w n j ∧ w n j ≤ sumR (C n)) :
    ∃ (w0 : ι → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ j, Tendsto (fun n => w (φ n) j) atTop (𝓝 (w0 j)) := by
  obtain ⟨B, hB⟩ := hC.bdd
  exact subseq_box (B := B) fun n j => ⟨(h n j).1, (h n j).2.trans (hB n)⟩

theorem Now.opt_cl (H : Now L K D c) (hb : ∀ c', Good c' → c'.active.card = c.active.card → Bx D c') : Cl (fun c => Opt L K (D c) i c) c := by
  intro C w w0 hC hw hlim
  choose Λ h1 h2 h3 using hw
  obtain ⟨l, h4, h5⟩ := H.lim hC h1 h2 hlim
  refine ⟨l, h4, h5, fun l' hl' => ?_⟩
  obtain ⟨Λ', hP, hL'⟩ := plan_near H.closed l' c H.good hl' C hC
  choose w' h6 h7 using fun n => h3 n (Λ' n) (hL' n)
  obtain ⟨u, φ, hφ, hu⟩ := subseq_vec hC (w := w') fun n j => H.box (hC.good n) (hC.card n) (hb _ (hC.good n) (hC.card n)) (hL' n) _ (h6 n) j
  refine ⟨u, H.fix (hC.sub hφ) hl' (hP.sub l' hφ) (fun n => hL' _) (w := fun n => w' (φ n)) (fun n => h6 _) hu, ?_⟩
  exact le_of_tendsto_of_tendsto' (hu i) ((hlim i).comp hφ.tendsto_atTop) fun n => h7 _

/-- **The ruler who is picked has an optimal plan** when he may count on the least favourable continuation after a deviation. -/
theorem Now.opt_ne (H : Now L K D c) (hne : ∀ l, VP L i c l → (Att L K (D c) i l c).Nonempty) :
    (Opt L K (D c) i c).Nonempty := by
  let Q : Set ℝ := {t | ∃ l, VP L i c l ∧ ∀ w ∈ Att L K (D c) i l c, t ≤ w i}
  have bx := fun {l : List (Act V)} (hl : VP L i c l) => H.box H.good rfl H.bx hl
  have hb : ∀ t ∈ Q, t ≤ sumR c := by
    rintro t ⟨l, h1, h2⟩
    obtain ⟨w, hw⟩ := hne l h1
    exact (h2 w hw).trans (bx h1 w hw i).2
  have hQ0 : (0:ℝ) ∈ Q := ⟨[], trivial, fun w hw => (bx (l := []) trivial w hw i).1⟩
  have bdd : BddAbove Q := ⟨sumR c, hb⟩
  set s := sSup Q with hs
  have cc : Conv (fun _ => c) c := Conv.const H.good
  have seq : ∀ n : ℕ, ∃ (l : List (Act V)) (w : V → ℝ), VP L i c l ∧ w ∈ Att L K (D c) i l c ∧ s - 1 / ((n:ℝ) + 1) ≤ w i := by
    intro n
    have : s - 1 / ((n:ℝ) + 1) < s := by have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
                                         linarith
    obtain ⟨t, ⟨l, h1, h2⟩, h3⟩ := exists_lt_of_lt_csSup ⟨0, hQ0⟩ this
    obtain ⟨w, hw⟩ := hne l h1
    exact ⟨l, w, h1, hw, h3.le.trans (h2 w hw)⟩
  have tz : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose Λ w h1 h2 h3 using seq
  obtain ⟨w0, φ, hφ, hw0⟩ := subseq_vec cc (w := w) fun n j => bx (h1 n) _ (h2 n) j
  obtain ⟨l, h4, h5⟩ := H.lim (cc.sub hφ) (fun n => h1 (φ n)) (fun n => h2 (φ n)) hw0
  have s0 : s ≤ w0 i := by
    have : Tendsto (fun n => s - 1 / ((φ n : ℝ) + 1)) atTop (𝓝 (s - 0)) := tendsto_const_nhds.sub (tz.comp hφ.tendsto_atTop)
    rw [sub_zero] at this
    exact le_of_tendsto_of_tendsto' this (hw0 i) fun n => h3 _
  refine ⟨w0, l, h4, h5, fun l' hl' => ?_⟩
  have seq' : ∀ n : ℕ, ∃ w ∈ Att L K (D c) i l' c, w i ≤ s + 1 / ((n:ℝ) + 1) := by
    intro n
    by_contra hcon
    have : s + 1 / ((n:ℝ) + 1) ∈ Q := ⟨l', hl', fun w hw => by
      by_contra h; exact hcon ⟨w, hw, (not_le.1 h).le⟩⟩
    have h6 := le_csSup bdd this
    have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
    linarith
  choose w' h6 h7 using seq'
  obtain ⟨u, ψ, hψ, hu⟩ := subseq_vec cc (w := w') fun n j => bx hl' _ (h6 n) j
  have cst : PConv l' (fun _ : ℕ => l') := by
    clear * -
    induction l' with
    | nil => exact fun _ => rfl
    | cons a l ih => exact ⟨fun _ => a.1, fun _ => l, fun _ => rfl, fun _ => rfl, fun _ _ => tendsto_const_nhds, ih⟩
  refine ⟨u, H.fix (cc.sub hψ) hl' cst (fun _ => hl') (w := fun n => w' (ψ n)) (fun n => h6 _) hu, le_trans ?_ s0⟩
  have : Tendsto (fun n => s + 1 / ((ψ n : ℝ) + 1)) atTop (𝓝 (s + 0)) := tendsto_const_nhds.add (tz.comp hψ.tendsto_atTop)
  rw [add_zero] at this
  exact le_of_tendsto_of_tendsto' (hu i) this fun n => h7 _

/-! ### The sets of equilibrium payoffs -/

theorem eqS_box (hM : Lott L) (hf : Reg L.f) : ∀ c P, Good c → Bx (fun c => EqS L c P) c := by
  refine state_ind fun c P ih1 ih2 hc w hw j => ?_
  by_cases hd : c.active \ P = ∅
  · rw [(EqS_done hd).1 hw]; exact ⟨good_nonneg hc j, good_le_sumR hc j⟩
  · obtain ⟨u, h1, h2⟩ := (EqS_avg hd).1 hw
    have bd : ∀ i ∈ c.active \ P, 0 ≤ u i j ∧ u i j ≤ sumR c := by
      intro i hi
      obtain ⟨hi, hiP⟩ := mem_sdiff.1 hi
      obtain ⟨l, h3, h4, -⟩ := h1 i hi hiP
      rcases (att_iff h3).1 h4 with h | h
      · exact ih2 i hi hiP hc _ h.2 j
      · obtain ⟨a, l', rfl⟩ := List.exists_cons_of_ne_nil h.1
        exact phi_box hM hf (a :: l') c (fun c' g lt => ih1 c' lt ∅ g) (fun e => absurd e (by simp)) hc h3 _ h.2 j
    have pos : (0:ℝ) < ((c.active \ P).card : ℝ) := by exact_mod_cast card_pos.2 (ne_empty_iff_nonempty.1 hd)
    rw [h2 j]
    refine ⟨div_nonneg (sum_nonneg fun i hi => (bd i hi).1) pos.le, (div_le_iff₀ pos).2 ?_⟩
    calc ∑ i ∈ c.active \ P, u i j ≤ ∑ i ∈ c.active \ P, sumR c := sum_le_sum fun i hi => (bd i hi).2
      _ = sumR c * ((c.active \ P).card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- **Closed graph and existence.** -/
theorem eqS_main (hM : Lott L) (hf : Reg L.f) (hL : Closed L) : ∀ c P, Good c →
    Cl (fun c => EqS L c P) c ∧ (EqS L c P).Nonempty := by
  refine state_ind fun c P ih1 ih2 hc => ?_
  by_cases hd : c.active \ P = ∅
  · refine ⟨fun C w w0 hC hw hl => (EqS_done hd).2 (funext fun j => ?_), ⟨c.res, (EqS_done hd).2 rfl⟩⟩
    refine tendsto_nhds_unique (hl j) ?_
    have : (fun n => w n j) = fun n => (C n).res j := by
      funext n; rw [(EqS_done (by rw [hC.act n]; exact hd)).1 (hw n)]
    rw [this]; exact hC.lim j
  · have lat : Later (fun c => EqS L c ∅) c.active.card :=
      ⟨fun c' g lt => (ih1 c' lt ∅ g).1, fun c' g _ => eqS_box hM hf c' ∅ g⟩
    have now : ∀ i ∈ c.active, i ∉ P → Now L (fun c => EqS L c ∅) (fun c => EqS L c (insert i P)) c := fun i hi hiP =>
      ⟨hM, hf, hL, lat, hc, (ih2 i hi hiP hc).1, eqS_box hM hf c _ hc⟩
    constructor
    · intro C w w0 hC hw hl
      have act : ∀ n, (C n).active = c.active := hC.act
      have : ∀ n, ∃ u : V → V → ℝ, (∀ i ∈ c.active, i ∉ P → u i ∈ Opt L (fun c' => EqS L c' ∅) (EqS L (C n) (insert i P)) i (C n)) ∧
          ∀ j, w n j = (∑ i ∈ c.active \ P, u i j) / ((c.active \ P).card : ℝ) := fun n => by
        have := (EqS_avg (by rw [act n]; exact hd)).1 (hw n)
        rwa [act n] at this
      choose u h1 h2 using this
      obtain ⟨u0, φ, hφ, hu⟩ := subseq_vec hC (ι := V × V) (w := fun n p => if p.1 ∈ c.active \ P then u n p.1 p.2 else 0) (by
        intro n p
        show 0 ≤ (if p.1 ∈ c.active \ P then u n p.1 p.2 else 0) ∧ (if p.1 ∈ c.active \ P then u n p.1 p.2 else 0) ≤ sumR (C n)
        split_ifs with e
        · obtain ⟨hi, hiP⟩ := mem_sdiff.1 e
          obtain ⟨l, h3, h4, -⟩ := h1 n p.1 hi hiP
          exact (now p.1 hi hiP).box (hC.good n) (hC.card n) (eqS_box hM hf _ _ (hC.good n)) h3 _ h4 p.2
        · exact ⟨le_rfl, sum_nonneg fun j _ => good_nonneg (hC.good n) j⟩)
      have hu' : ∀ i ∈ c.active \ P, ∀ j, Tendsto (fun n => u (φ n) i j) atTop (𝓝 (u0 (i, j))) := fun i hi j => by
        have := hu (i, j); simpa only [hi, ite_true] using this
      refine (EqS_avg hd).2 ⟨fun i j => u0 (i, j), fun i hi hiP => ?_, fun j => ?_⟩
      · exact (now i hi hiP).opt_cl (fun c' g _ => eqS_box hM hf c' _ g) _ (fun n => u (φ n) i) _ (hC.sub hφ) (fun n => h1 _ i hi hiP) (hu' i (mem_sdiff.2 ⟨hi, hiP⟩))
      · refine tendsto_nhds_unique ((hl j).comp hφ.tendsto_atTop) ?_
        have : (fun n => w n j) ∘ φ = fun n => (∑ i ∈ c.active \ P, u (φ n) i j) / ((c.active \ P).card : ℝ) := by
          funext n; exact h2 _ j
        rw [this]
        exact (tendsto_finsetSum _ fun i hi => hu' i hi j).div_const _
    · have : ∀ i, ∃ u : V → ℝ, i ∈ c.active → i ∉ P → u ∈ Opt L (fun c' => EqS L c' ∅) (EqS L c (insert i P)) i c := by
        intro i
        by_cases h : i ∈ c.active ∧ i ∉ P
        · obtain ⟨u, hu⟩ := (now i h.1 h.2).opt_ne (i := i) fun l hl => by
            by_cases e : l = []
            · obtain ⟨w, hw⟩ := (ih2 i h.1 h.2 hc).2
              exact ⟨w, (att_iff hl).2 (Or.inl ⟨e, hw⟩)⟩
            · obtain ⟨w, hw⟩ := phi_nonempty (K := fun c => EqS L c ∅) l c (fun c' g lt => (ih1 c' lt ∅ g).2)
                (fun h => absurd h e) hc hl
              exact ⟨w, (att_iff hl).2 (Or.inr ⟨e, hw⟩)⟩
          exact ⟨u, fun _ _ => hu⟩
        · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
      choose u hu using this
      exact ⟨_, (EqS_avg hd).2 ⟨u, hu, fun j => rfl⟩⟩

/-- **Existence with memory for every rule without jumps**: every map, every number of rulers, every continuous contest function that is positive
for positive armies, all positive resources. -/
theorem exists_spe (hM : Lott L) (hf : Reg L.f) (hL : Closed L) (h0 : Good c₀) : ∃ σ, IsSPE L (c₀, ∅) σ := by
  obtain ⟨w, hw⟩ := (eqS_main hM hf hL c₀ ∅ h0).2
  obtain ⟨σ, h, -⟩ := EqS_sound hM hf.pos c₀ ∅ h0 w hw
  exact ⟨σ, h⟩

end SR06
