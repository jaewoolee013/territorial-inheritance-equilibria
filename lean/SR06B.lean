/- SR06B: limits of attacks and plans under a rule for the heir that depends continuously on the attack. -/
import SR06A
import SR03Z

open Finset Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SR06

open SR01
open SR03 (sumR good_nonneg good_le_sumR limA subseq_box)

variable {V : Type} [Fintype V] [DecidableEq V] {L : LModel V} {c c₀ : Config V} {i j h t : V} {P W : Finset V} {a : Attack V} {o : Out V}
  {K : Config V → Set (V → ℝ)}

/-- The contest function: positive and continuous, no chance without an army. -/
structure Reg (f : ℝ → ℝ) : Prop where
  pos : ∀ x, 0 < x → 0 < f x
  zero : f 0 = 0
  cont : ContinuousOn f (Set.Ici 0)

/-- The same map, and resources that converge. -/
structure Conv (C : ℕ → Config V) (c : Config V) : Prop where
  own : ∀ n, (C n).owner = c.owner
  good : ∀ n, Good (C n)
  lim : ∀ j, Tendsto (fun n => (C n).res j) atTop (𝓝 (c.res j))

theorem Conv.sub {C : ℕ → Config V} (h : Conv C c) {φ : ℕ → ℕ} (hφ : StrictMono φ) : Conv (fun n => C (φ n)) c :=
  ⟨fun n => h.own _, fun n => h.good _, fun j => (h.lim j).comp hφ.tendsto_atTop⟩

theorem Conv.const (hc : Good c) : Conv (fun _ => c) c := ⟨fun _ => rfl, fun _ => hc, fun _ => tendsto_const_nhds⟩

theorem Conv.act {C : ℕ → Config V} (h : Conv C c) (n : ℕ) : (C n).active = c.active := by simp only [Config.active, h.own n]

theorem Conv.card {C : ℕ → Config V} (h : Conv C c) (n : ℕ) : (C n).active.card = c.active.card := by rw [h.act n]

theorem Conv.nbr {C : ℕ → Config V} (h : Conv C c) (n : ℕ) {G : SimpleGraph V} : Nbr G (C n) i j ↔ Nbr G c i j := by
  simp only [Nbr, h.own n]

theorem Conv.bdd {C : ℕ → Config V} (h : Conv C c) : ∃ B, ∀ n, sumR (C n) ≤ B := by
  have : Tendsto (fun n => sumR (C n)) atTop (𝓝 (sumR c)) := tendsto_finsetSum _ fun j _ => h.lim j
  obtain ⟨B, hB⟩ := this.bddAbove_range
  exact ⟨B, fun n => hB ⟨n, rfl⟩⟩

theorem win_cont {f : ℝ → ℝ} (hf : Reg f) {x y : ℕ → ℝ} {x0 y0 : ℝ} (hx : Tendsto x atTop (𝓝 x0))
    (hy : Tendsto y atTop (𝓝 y0)) (h1 : ∀ n, 0 ≤ x n) (h2 : ∀ n, 0 ≤ y n) (h3 : 0 < y0) :
    Tendsto (fun n => win f (x n) (y n)) atTop (𝓝 (win f x0 y0)) := by
  have x0n : 0 ≤ x0 := ge_of_tendsto' hx h1
  have fx : Tendsto (fun n => f (x n)) atTop (𝓝 (f x0)) :=
    ((hf.cont x0 x0n).tendsto).comp (tendsto_nhdsWithin_iff.2 ⟨hx, Eventually.of_forall h1⟩)
  have fy : Tendsto (fun n => f (y n)) atTop (𝓝 (f y0)) :=
    ((hf.cont y0 h3.le).tendsto).comp (tendsto_nhdsWithin_iff.2 ⟨hy, Eventually.of_forall h2⟩)
  have pos : 0 < f x0 + f y0 := by
    have := hf.pos y0 h3
    have : 0 ≤ f x0 := by
      rcases x0n.eq_or_lt with h | h
      · rw [← h, hf.zero]
      · exact (hf.pos _ h).le
    linarith
  exact fx.div (fx.add fy) pos.ne'

variable {C : ℕ → Config V} {A : ℕ → Attack V} {S : Finset V} {x : V → ℝ}

/-- Attacks with the same targets whose stakes converge. -/
structure AConv (L : LModel V) (C : ℕ → Config V) (c : Config V) (i : V) (A : ℕ → Attack V) (S : Finset V) (x : V → ℝ) : Prop where
  conv : Conv C c
  good : Good c
  valid : ∀ n, (A n).Valid L.G (C n) i
  tar : ∀ n, (A n).targets = S
  lim : ∀ j ∈ S, Tendsto (fun n => (A n).stake j) atTop (𝓝 (x j))

/-- **A rule without jumps.**  Labels that are allowed along a converging sequence of attacks are allowed in the limit, and the probabilities of
the heirs converge, also when some stakes vanish; an allowed label stays allowed when the army of the attacker changes size. -/
structure Closed (L : LModel V) : Prop where
  lim : ∀ C c i A S x t, AConv L C c i A S x → (∀ n, L.tag (C n) i (A n) t) → L.tag c i (limA S x) t ∧
    ∀ h ∈ S, Tendsto (fun n => L.lot (C n) i (A n, t) h) atTop (𝓝 (if h ∈ (limA S x).targets then L.lot c i (limA S x, t) h else 0))
  near : ∀ c i a t, Good c → a.Valid L.G c i → L.tag c i a t → ∀ C : ℕ → Config V, Conv C c → ∀ n,
    L.tag (C n) i ⟨a.targets, fun j => a.stake j * ((C n).res i / c.res i)⟩ t

theorem AConv.nonneg (h : AConv L C c i A S x) (hj : j ∈ S) : 0 ≤ x j :=
  ge_of_tendsto' (h.lim j hj) fun n => ((h.valid n).pos j ((h.tar n).symm ▸ hj)).le

theorem AConv.sub_active (h : AConv L C c i A S x) : S ⊆ c.active := by
  intro j hj
  rw [← h.conv.act 0]
  exact Attack.Valid.targets_active (M := L.at i) (h.valid 0) ((h.tar 0).symm ▸ hj)

theorem AConv.valid_lim (h : AConv L C c i A S x) : (limA S x).Valid L.G c i := by
  have act : i ∈ c.active := h.conv.act 0 ▸ (h.valid 0).active
  have sum : ∑ j ∈ S, x j = c.res i := by
    refine tendsto_nhds_unique (tendsto_finsetSum S fun j hj => h.lim j hj) ?_
    have : (fun n => ∑ j ∈ S, (A n).stake j) = fun n => (C n).res i := by
      funext n; rw [← h.tar n]; exact (h.valid n).total
    rw [this]; exact h.conv.lim i
  have sum' : ∑ j ∈ S.filter (fun j => 0 < x j), x j = c.res i := by
    rw [← sum, sum_filter]
    refine sum_congr rfl fun j hj => ?_
    split_ifs with e
    · rfl
    · exact le_antisymm (h.nonneg hj) (not_lt.1 e)
  refine ⟨act, ?_, ?_, ?_, sum'⟩
  · by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    change S.filter (fun j => 0 < x j) = ∅ at hne
    rw [hne, sum_empty] at sum'
    exact (h.good.pos i act).ne sum'
  · intro j hj
    exact (h.conv.nbr 0).1 ((h.valid 0).nbr j ((h.tar 0).symm ▸ (mem_filter.1 hj).1))
  · intro j hj; exact (mem_filter.1 hj).2

theorem limA_sub : (limA S x).targets ⊆ S := filter_subset _ _

theorem outs_lim (hS : ∀ n, (A n).targets = S) (ho : o ∈ outs i (limA S x)) (n : ℕ) : o ∈ outs i (A n) := by
  obtain ⟨h1, h2⟩ := mem_outs.1 ho
  refine mem_outs.2 ⟨(hS n).symm ▸ h1.trans limA_sub, ?_⟩
  split_ifs at h2 ⊢
  · exact (hS n).symm ▸ limA_sub h2
  · exact h2

theorem AConv.aft (h : AConv L C c i A S x) (ho : o ∈ outs i (limA S x)) :
    Conv (fun n => aft (C n) i (A n) o) (aft c i (limA S x) o) := by
  have hWS : o.1 ⊆ S := (outs_sub ho).trans limA_sub
  refine ⟨fun n => by simp only [SR06.aft, h.conv.own n], fun n => good_aft (h.conv.good n) (h.valid n) (outs_lim h.tar ho n), fun j => ?_⟩
  simp only [SR06.aft]
  by_cases h1 : j = i
  · simp only [h1, ite_true]
    exact tendsto_finsetSum _ fun k hk => (h.lim k (hWS hk)).add (h.conv.lim k)
  · by_cases h2 : j ∈ o.1
    · simp [h1, h2]
    · simp only [h1, h2, ite_false, h.tar]
      by_cases h3 : j ∈ S
      · simp only [h3, ite_true]
        by_cases h4 : j ∈ (limA S x).targets
        · simp only [h4, ite_true]
          exact (h.conv.lim j).add (h.lim j h3)
        · simp only [h4, ite_false]
          have : x j = 0 := by
            have : ¬ 0 < x j := fun e => h4 (mem_filter.2 ⟨h3, e⟩)
            exact le_antisymm (not_lt.1 this) (h.nonneg h3)
          have := (h.conv.lim j).add (h.lim j h3)
          rwa [‹x j = 0›, add_zero] at this
      · have h4 : j ∉ (limA S x).targets := fun e => h3 (mem_filter.1 e).1
        simp only [h3, h4, ite_false]
        exact h.conv.lim j

theorem AConv.prob (hf : Reg L.f) (h : AConv L C c i A S x) (hW : W ⊆ S) :
    Tendsto (fun n => prob (L.at i) (C n) (A n) W) atTop (𝓝 (if W ⊆ (limA S x).targets then prob (L.at i) c (limA S x) W else 0)) := by
  have w1 : ∀ j ∈ S, Tendsto (fun n => win L.f ((A n).stake j) ((C n).res j)) atTop (𝓝 (win L.f (x j) (c.res j))) :=
    fun j hj => win_cont hf (h.lim j hj) (h.conv.lim j)
      (fun n => ((h.valid n).pos j ((h.tar n).symm ▸ hj)).le) (fun n => good_nonneg (h.conv.good n) j) (h.good.pos j (h.sub_active hj))
  have w0 : ∀ j ∈ S, j ∉ (limA S x).targets → win L.f (x j) (c.res j) = 0 := fun j hj hn => by
    have : ¬ 0 < x j := fun e => hn (mem_filter.2 ⟨hj, e⟩)
    rw [le_antisymm (not_lt.1 this) (h.nonneg hj)]
    simp [win, hf.zero]
  have lim : Tendsto (fun n => SR01.prob (L.at i) (C n) (A n) W) atTop (𝓝 ((∏ j ∈ W, win L.f (x j) (c.res j)) *
      ∏ j ∈ S \ W, (1 - win L.f (x j) (c.res j)))) := by
    have : (fun n => SR01.prob (L.at i) (C n) (A n) W) = fun n => (∏ j ∈ W, win L.f ((A n).stake j) ((C n).res j)) *
        ∏ j ∈ S \ W, (1 - win L.f ((A n).stake j) ((C n).res j)) := by funext n; rw [SR01.prob, h.tar n]; rfl
    rw [this]
    exact (tendsto_finsetProd _ fun j hj => w1 j (hW hj)).mul
      (tendsto_finsetProd _ fun j hj => (tendsto_const_nhds.sub (w1 j (mem_sdiff.1 hj).1)))
  convert lim using 2
  split_ifs with hs
  · unfold SR01.prob
    congr 1
    refine prod_subset (sdiff_subset_sdiff (filter_subset _ _) subset_rfl) fun j hj hn => ?_
    have hj' := mem_sdiff.1 hj
    show 1 - win L.f (x j) (c.res j) = 1
    rw [w0 j hj'.1 fun e => hn (mem_sdiff.2 ⟨e, hj'.2⟩), sub_zero]
  · obtain ⟨j, hj, hn⟩ := not_subset.1 hs
    rw [prod_eq_zero hj (w0 j (hW hj) hn), zero_mul]

/-- The outcomes of attacks on `S`. -/
def outS (i : V) (S : Finset V) : Finset (Out V) := outs i ⟨S, fun _ => 0⟩

theorem outS_eq (h : a.targets = S) : outs i a = outS i S := by subst h; rfl

theorem AConv.pro (hf : Reg L.f) (hL : Closed L) (h : AConv L C c i A S x) (ht : ∀ n, L.tag (C n) i (A n) t) (ho : o ∈ outS i S) :
    Tendsto (fun n => pro L (C n) i (A n, t) o) atTop (𝓝 (if o ∈ outs i (limA S x) then pro L c i (limA S x, t) o else 0)) := by
  obtain ⟨h1, h2⟩ := mem_outs.1 ho
  have p1 := h.prob hf h1
  by_cases e : o.1 = ∅
  · rw [ite_eq_left e] at h2
    have l1 := (hL.lim C c i A S x t h ht).2 o.2 h2
    have := p1.mul l1
    refine (this.congr fun n => ?_).trans (le_of_eq ?_)
    · unfold SR06.pro; rw [ite_eq_left e]
    · congr 1
      rw [ite_eq_left (by rw [e]; exact empty_subset _)]
      by_cases e2 : o.2 ∈ (limA S x).targets
      · rw [ite_eq_left e2, ite_eq_left (mem_outs.2 ⟨by rw [e]; exact empty_subset _, by rw [ite_eq_left e]; exact e2⟩)]
        unfold SR06.pro; rw [ite_eq_left e]
      · rw [ite_eq_right e2, mul_zero, ite_eq_right]
        intro ho'
        have := (mem_outs.1 ho').2; rw [ite_eq_left e] at this; exact e2 this
  · rw [ite_eq_right e] at h2
    refine (p1.congr fun n => ?_).trans (le_of_eq ?_)
    · unfold SR06.pro; rw [ite_eq_right e, mul_one]
    · congr 1
      by_cases e2 : o.1 ⊆ (limA S x).targets
      · rw [ite_eq_left e2, ite_eq_left (mem_outs.2 ⟨e2, by rw [ite_eq_right e]; exact h2⟩)]
        unfold SR06.pro; rw [ite_eq_right e, mul_one]
      · rw [ite_eq_right e2, ite_eq_right fun ho' => e2 (mem_outs.1 ho').1]

/-- The payoff of one attack in the limit. -/
theorem AConv.value (hf : Reg L.f) (hL : Closed L) (h : AConv L C c i A S x) (ht : ∀ n, L.tag (C n) i (A n) t) {v : ℕ → Out V → ℝ}
    {v0 : Out V → ℝ} (hv : ∀ o ∈ outS i S, Tendsto (fun n => v n o) atTop (𝓝 (v0 o))) {w : ℕ → ℝ} {w0 : ℝ}
    (hw : ∀ n, w n = ∑ o ∈ outs i (A n), SR06.pro L (C n) i (A n, t) o * v n o) (hl : Tendsto w atTop (𝓝 w0)) :
    w0 = ∑ o ∈ outs i (limA S x), SR06.pro L c i (limA S x, t) o * v0 o := by
  have e : w = fun n => ∑ o ∈ outS i S, SR06.pro L (C n) i (A n, t) o * v n o := by funext n; rw [hw n, outS_eq (h.tar n)]
  rw [e] at hl
  refine tendsto_nhds_unique hl ?_
  have := tendsto_finsetSum (outS i S) fun o ho => (h.pro hf hL ht ho).mul (hv o ho)
  convert this using 2
  symm
  have sub : outs i (limA S x) ⊆ outS i S := fun o ho => outs_lim (A := fun _ => ⟨S, fun _ => 0⟩) (fun _ => rfl) ho 0
  refine (sum_subset sub fun o _ hn => ?_).symm.trans ?_
  · rw [ite_eq_right hn, zero_mul]
  · exact sum_congr rfl fun o ho => by rw [ite_eq_left ho]

/-! ### Plans in the limit -/

/-- Payoff vectors of a plan, attack by attack. -/
def Phi (L : LModel V) (K : Config V → Set (V → ℝ)) (i : V) : List (Act V) → Config V → Set (V → ℝ)
  | [], c => K c
  | b :: l, c => {w | ∃ v : Out V → V → ℝ, (∀ o ∈ outs i b.1, o ≠ full i b.1 → v o ∈ K (aft c i b.1 o)) ∧
      v (full i b.1) ∈ Phi L K i l (aft c i b.1 (full i b.1)) ∧ ∀ j, w j = ∑ o ∈ outs i b.1, pro L c i b o * v o j}

theorem phi_iff : ∀ (l : List (Act V)) (c : Config V) (w : V → ℝ), VP L i c l → (w ∈ Phi L K i l c ↔
    ∃ g : List (Out V) → V → ℝ, (∀ ω, Outc i l ω → g ω ∈ K (run i l ω c)) ∧ ∀ j, w j = execH L i l c (fun ω => g ω j))
  | [], c, w, _ => by
      constructor
      · intro h; exact ⟨fun _ => w, fun ω _ => h, fun j => rfl⟩
      · rintro ⟨g, h1, h2⟩
        have : w = g [] := funext h2
        rw [this]; exact h1 [] rfl
  | b :: l, c, w, hv => by
      have fm := full_mem (i := i) hv.1.nonempty
      constructor
      · rintro ⟨v, h1, h2, h3⟩
        obtain ⟨g, h4, h5⟩ := (phi_iff l _ _ hv.2.2).1 h2
        refine ⟨fun ω => match ω with
          | [] => 0
          | o :: ω => if o = full i b.1 then g ω else v o, ?_, fun j => ?_⟩
        · rintro (_ | ⟨o, ω⟩) ho
          · exact ho.elim
          · have ho2 := ho.2
            by_cases e : o = full i b.1
            · simp only [e, ite_true, run] at ho2 ⊢; exact h4 ω ho2
            · simp only [e, ite_false, run]; exact h1 o ho.1 e
        · rw [h3 j]; simp only [execH]
          refine sum_congr rfl fun o _ => ?_
          congr 1
          by_cases e : o = full i b.1
          · subst e; simp only [ite_true]; exact h5 j
          · simp only [e, ite_false]
      · rintro ⟨g, h1, h2⟩
        refine ⟨fun o => if o = full i b.1 then fun j => execH L i l (aft c i b.1 (full i b.1)) (fun ω => g (full i b.1 :: ω) j)
          else g [o], fun o ho e => ?_, ?_, fun j => ?_⟩
        · have := h1 [o] ⟨ho, by rw [ite_eq_right e]⟩
          simpa [run, e] using this
        · simp only [ite_true]
          refine (phi_iff l _ _ hv.2.2).2 ⟨fun ω => g (full i b.1 :: ω), fun ω ho => ?_, fun j => rfl⟩
          have := h1 (full i b.1 :: ω) ⟨fm, by rw [ite_eq_left rfl]; exact ho⟩
          simpa [run] using this
        · rw [h2 j]; simp only [execH]
          refine sum_congr rfl fun o _ => ?_
          congr 1
          by_cases e : o = full i b.1
          · subst e; simp only [ite_true]
          · simp only [e, ite_false]

theorem att_iff {D : Set (V → ℝ)} {l : List (Act V)} {w : V → ℝ} (hv : VP L i c l) :
    w ∈ Att L K D i l c ↔ (l = [] ∧ w ∈ D) ∨ (l ≠ [] ∧ w ∈ Phi L K i l c) := by
  rw [phi_iff _ _ _ hv]
  by_cases e : l = []
  · simp [Att, e]
  · simp [Att, e]

def Bx (K : Config V → Set (V → ℝ)) (c : Config V) : Prop := ∀ w ∈ K c, ∀ j, 0 ≤ w j ∧ w j ≤ sumR c

theorem phi_box (hM : Lott L) (hf : Reg L.f) : ∀ (l : List (Act V)) (c : Config V), (∀ c', Good c' → c'.active.card < c.active.card → Bx K c') →
    (l = [] → Bx K c) → Good c → VP L i c l → Bx (fun c => Phi L K i l c) c
  | [], c, _, h, _, _ => h rfl
  | b :: l, c, h, _, hc, hv => by
      rintro w ⟨v, h1, h2, h3⟩ j
      have bd : ∀ o ∈ outs i b.1, 0 ≤ v o j ∧ v o j ≤ sumR c := by
        intro o ho
        have lt := card_aft_lt hv.1 ho
        have gd := good_aft hc hv.1 ho
        have et : sumR (aft c i b.1 o) = sumR c := total_aft hv.1 ho
        rw [← et]
        by_cases e : o = full i b.1
        · subst e
          exact phi_box hM hf l _ (fun c' g' l' => h c' g' (l'.trans lt)) (fun _ => h _ gd lt) gd hv.2.2 _ h2 j
        · exact h _ gd lt _ (h1 o ho e) j
      rw [h3 j]
      have pp : ∀ o ∈ outs i b.1, 0 ≤ pro L c i b o := fun o ho => pro_nn hM hf.pos hc hv.1 hv.2.1 ho
      constructor
      · exact sum_nonneg fun o ho => mul_nonneg (pp o ho) (bd o ho).1
      · calc ∑ o ∈ outs i b.1, pro L c i b o * v o j ≤ ∑ o ∈ outs i b.1, pro L c i b o * sumR c :=
              sum_le_sum fun o ho => mul_le_mul_of_nonneg_left (bd o ho).2 (pp o ho)
          _ = sumR c := by rw [← sum_mul, pro_sum hM hv.1 hv.2.1, one_mul]

def Cl (K : Config V → Set (V → ℝ)) (c : Config V) : Prop :=
  ∀ (C : ℕ → Config V) (w : ℕ → V → ℝ) (w0 : V → ℝ), Conv C c → (∀ n, w n ∈ K (C n)) →
    (∀ j, Tendsto (fun n => w n j) atTop (𝓝 (w0 j))) → w0 ∈ K c

structure Later (K : Config V → Set (V → ℝ)) (N : ℕ) : Prop where
  cl : ∀ c, Good c → c.active.card < N → Cl K c
  bx : ∀ c, Good c → c.active.card < N → Bx K c

theorem split_conv (hM : Lott L) (hf : Reg L.f) {N : ℕ} (hK : Later K N) {C : ℕ → Config V} (hC : Conv C c) (hN : c.active.card ≤ N)
    {A : ℕ → Attack V} {Λ : ℕ → List (Act V)} (hv : ∀ n, VP L i (C n) ((A n, t) :: Λ n)) {S : Finset V}
    (hS : ∀ n, (A n).targets = S) {w : ℕ → V → ℝ} (hw : ∀ n, w n ∈ Phi L K i ((A n, t) :: Λ n) (C n)) :
    ∃ (v : ℕ → Out V → V → ℝ) (v0 : Out V → V → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ o ∈ outS i S, ∀ j, Tendsto (fun n => v (φ n) o j) atTop (𝓝 (v0 o j))) ∧
      (∀ n, ∀ o ∈ outS i S, o ≠ (S, i) → v n o ∈ K (aft (C n) i (A n) o)) ∧
      (∀ n, v n (S, i) ∈ Phi L K i (Λ n) (aft (C n) i (A n) (S, i))) ∧
      ∀ n j, w n j = ∑ o ∈ outs i (A n), pro L (C n) i (A n, t) o * v n o j := by
  choose v h1 h2 h3 using hw
  have fu : ∀ n, full i (A n) = (S, i) := fun n => by unfold full; rw [hS n]
  obtain ⟨B, hB⟩ := hC.bdd
  have bd : ∀ n (o : Out V) j, o ∈ outS i S → 0 ≤ v n o j ∧ v n o j ≤ B := by
    intro n o j ho
    have ho' : o ∈ outs i (A n) := by rw [outS_eq (hS n)]; exact ho
    have lt := card_aft_lt (hv n).1 ho'
    have lt' := lt_of_lt_of_le ((hC.card n) ▸ lt) hN
    have gd := good_aft (hC.good n) (hv n).1 ho'
    have et : sumR (aft (C n) i (A n) o) = sumR (C n) := total_aft (hv n).1 ho'
    have : 0 ≤ v n o j ∧ v n o j ≤ sumR (C n) := by
      rw [← et]
      by_cases e : o = full i (A n)
      · subst e
        exact phi_box hM hf (Λ n) _ (fun c' g' l' => hK.bx c' g' (l'.trans lt')) (fun _ => hK.bx _ gd lt') gd (hv n).2.2 _ (h2 n) j
      · exact hK.bx _ gd lt' _ (h1 n o ho' e) j
    exact ⟨this.1, this.2.trans (hB n)⟩
  have B0 : 0 ≤ B := le_trans (sum_nonneg fun j _ => good_nonneg (hC.good 0) j) (hB 0)
  obtain ⟨y, φ, hφ, hy⟩ := subseq_box (ι := Out V × V) (x := fun n p => if p.1 ∈ outS i S then v n p.1 p.2 else 0) (B := B)
    (fun n p => by split_ifs with e
                   · exact bd n p.1 p.2 e
                   · exact ⟨le_rfl, B0⟩)
  refine ⟨v, fun o j => y (o, j), φ, hφ, fun o ho j => ?_, fun n o ho e => ?_, fun n => ?_, h3⟩
  · simpa [ho] using hy (o, j)
  · exact h1 n o (by rw [outS_eq (hS n)]; exact ho) (by rw [fu n]; exact e)
  · have := h2 n
    simp only [fu n] at this; exact this

/-- A sequence of attacks has a subsequence with the same targets, the same label and converging stakes. -/
theorem first_conv {C : ℕ → Config V} (hC : Conv C c) (hc : Good c) {A : ℕ → Act V} (hv : ∀ n, (A n).1.Valid L.G (C n) i) :
    ∃ (S : Finset V) (t : V) (x : V → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ (∀ n, (A (φ n)).2 = t) ∧
      AConv L (fun n => C (φ n)) c i (fun n => (A (φ n)).1) S x := by
  obtain ⟨p, hp⟩ : ∃ p : Finset V × V, ∃ᶠ n in atTop, ((A n).1.targets, (A n).2) = p := by
    by_contra h
    have : ∀ᶠ n in atTop, ∀ p : Finset V × V, ((A n).1.targets, (A n).2) ≠ p := eventually_all.2 fun p => not_frequently.1 (not_exists.1 h p)
    obtain ⟨n, hn⟩ := this.exists
    exact hn _ rfl
  obtain ⟨S, t⟩ := p
  obtain ⟨φ, hφ, h1⟩ := extraction_of_frequently_atTop hp
  have hS : ∀ n, (A (φ n)).1.targets = S := fun n => (Prod.mk.inj (h1 n)).1
  have hT : ∀ n, (A (φ n)).2 = t := fun n => (Prod.mk.inj (h1 n)).2
  obtain ⟨B, hB⟩ := hC.bdd
  have B0 : 0 ≤ B := le_trans (sum_nonneg fun j _ => good_nonneg (hC.good 0) j) (hB 0)
  obtain ⟨x, ψ, hψ, h2⟩ := subseq_box (ι := V) (x := fun n j => if j ∈ S then (A (φ n)).1.stake j else 0) (B := B)
    (fun n j => by
      split_ifs with e
      · have e' : j ∈ (A (φ n)).1.targets := (hS n).symm ▸ e
        refine ⟨((hv _).pos j e').le, ?_⟩
        have := single_le_sum (f := (A (φ n)).1.stake) (fun k hk => ((hv (φ n)).pos k hk).le) e'
        rw [(hv (φ n)).total] at this
        exact this.trans ((good_le_sumR (hC.good _) i).trans (hB _))
      · exact ⟨le_rfl, B0⟩)
  refine ⟨S, t, x, φ ∘ ψ, hφ.comp hψ, fun n => hT _, hC.sub (hφ.comp hψ), hc, fun n => hv _, fun n => hS _, fun j hj => ?_⟩
  simpa [hj] using h2 j

/-- **Limits of plans.** -/
theorem plan_lim (hM : Lott L) (hf : Reg L.f) (hL : Closed L) : ∀ (N : ℕ) (c : Config V), c.active.card = N → Good c →
    Later K N → ∀ (C : ℕ → Config V) (Λ : ℕ → List (Act V)) (w : ℕ → V → ℝ) (w0 : V → ℝ), Conv C c →
    (∀ n, VP L i (C n) (Λ n)) → (∀ n, Λ n ≠ []) → (∀ n, w n ∈ Phi L K i (Λ n) (C n)) →
    (∀ j, Tendsto (fun n => w n j) atTop (𝓝 (w0 j))) → ∃ l, l ≠ [] ∧ VP L i c l ∧ w0 ∈ Phi L K i l c := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro c hN hc hK C Λ w w0 hC hv hne hw hl
    have : ∀ n, ∃ (a : Act V) (l : List (Act V)), Λ n = a :: l := fun n => List.exists_cons_of_ne_nil (hne n)
    choose A Λ' hΛ using this
    obtain ⟨S, t, x, φ, hφ, hT, hA⟩ := first_conv (L := L) (i := i) hC hc (A := A) fun n => by have := hv n; rw [hΛ n] at this; exact this.1
    have hb : ∀ n, A (φ n) = ((A (φ n)).1, t) := fun n => Prod.ext rfl (hT n)
    have hv1 : ∀ n, VP L i (C (φ n)) (((A (φ n)).1, t) :: Λ' (φ n)) := fun n => by have := hv (φ n); rw [hΛ, hb] at this; exact this
    obtain ⟨v, v0, ψ, hψ, h1, h2, h3, h4⟩ := split_conv hM hf hK hA.conv hN.le (Λ := fun n => Λ' (φ n)) hv1
      hA.tar (w := fun n => w (φ n)) (fun n => by have := hw (φ n); rw [hΛ, hb] at this; exact this)
    have va := hA.valid_lim
    have hA' : AConv L (fun n => C (φ (ψ n))) c i (fun n => (A (φ (ψ n))).1) S x :=
      ⟨hA.conv.sub hψ, hc, fun n => hA.valid _, fun n => hA.tar _, fun j hj => (hA.lim j hj).comp hψ.tendsto_atTop⟩
    have ht : ∀ n, L.tag (C (φ (ψ n))) i (A (φ (ψ n))).1 t := fun n => (hv1 (ψ n)).2.1
    have tl := (hL.lim _ _ _ _ _ _ _ hA' ht).1
    have sum : ∀ j, w0 j = ∑ o ∈ outs i (limA S x), pro L c i (limA S x, t) o * v0 o j := fun j =>
      hA'.value hf hL ht (v := fun n o => v (ψ n) o j) (fun o ho => h1 o ho j) (fun n => h4 (ψ n) j)
        ((hl j).comp (hφ.comp hψ).tendsto_atTop)
    have sub : outs i (limA S x) ⊆ outS i S := fun o ho => outs_lim (A := fun _ => ⟨S, fun _ => 0⟩) (fun _ => rfl) ho 0
    -- a front of the limit attack is lost
    have part : ∀ o ∈ outs i (limA S x), o ≠ (S, i) → v0 o ∈ K (aft c i (limA S x) o) := fun o ho e =>
      hK.cl _ (good_aft hc va ho) (lt_of_lt_of_eq (card_aft_lt va ho) hN)
        _ (fun n => v (ψ n) o) _ (hA'.aft ho) (fun n => h2 (ψ n) o (sub ho) e) (h1 o (sub ho))
    by_cases e : (limA S x).targets = S
    · -- no stake vanishes
      have fe : full i (limA S x) = (S, i) := by unfold full; rw [e]
      have fm : (S, i) ∈ outs i (limA S x) := fe ▸ full_mem va.nonempty
      have cS := hA'.aft fm
      have gS := good_aft hc va fm
      have lt := lt_of_lt_of_eq (card_aft_lt va fm) hN
      have vS : ∀ n, VP L i (aft (C (φ (ψ n))) i (A (φ (ψ n))).1 (S, i)) (Λ' (φ (ψ n))) := fun n => by
        have h := (hv1 (ψ n)).2.2
        have e' : full i (A (φ (ψ n))).1 = (S, i) := by unfold full; rw [hA'.tar n]
        rw [e'] at h; exact h
      obtain ⟨l, hl1, hl2⟩ : ∃ l, VP L i (aft c i (limA S x) (S, i)) l ∧ v0 (S, i) ∈ Phi L K i l (aft c i (limA S x) (S, i)) := by
        by_cases hfr : ∃ᶠ n in atTop, Λ' (φ (ψ n)) = []
        · obtain ⟨θ, hθ, h5⟩ := extraction_of_frequently_atTop hfr
          refine ⟨[], trivial, hK.cl _ gS lt _ (fun n => v (ψ (θ n)) (S, i)) _ (cS.sub hθ) (fun n => ?_)
            fun j => (h1 _ (sub fm) j).comp hθ.tendsto_atTop⟩
          have := h3 (ψ (θ n)); simp only [h5 n] at this; exact this
        · obtain ⟨n0, h5⟩ := eventually_atTop.1 (not_frequently.1 hfr)
          have hθ : StrictMono fun n => n0 + n := fun a b h => Nat.add_lt_add_left h n0
          obtain ⟨l, -, h6, h7⟩ := ih _ lt _ rfl gS ⟨fun c g l => hK.cl c g (l.trans lt), fun c g l => hK.bx c g (l.trans lt)⟩ _
            (fun n => Λ' (φ (ψ (n0 + n)))) (fun n => v (ψ (n0 + n)) (S, i)) (v0 (S, i)) (cS.sub hθ) (fun n => vS _)
            (fun n => h5 _ (Nat.le_add_right _ _)) (fun n => h3 _) (fun j => (h1 _ (sub fm) j).comp hθ.tendsto_atTop)
          exact ⟨l, h6, h7⟩
      refine ⟨(limA S x, t) :: l, by simp, ⟨va, tl, by rw [fe]; exact hl1⟩, v0, fun o ho e' => part o ho (fe ▸ e'), ?_, sum⟩
      show v0 (full i (limA S x)) ∈ Phi L K i l (aft c i (limA S x) (full i (limA S x)))
      rw [fe]; exact hl2
    · -- some stake vanishes: the limit plan stops after the attack
      have ne : ∀ o ∈ outs i (limA S x), o ≠ (S, i) := fun o ho e' => e (subset_antisymm limA_sub (by have := outs_sub ho; rwa [e'] at this))
      exact ⟨[(limA S x, t)], by simp, ⟨va, tl, trivial⟩, v0,
        fun o ho _ => part o ho (ne o ho), part _ (full_mem va.nonempty) (ne _ (full_mem va.nonempty)), sum⟩

/-- Plans `Λ n` that converge to the plan `l`: the same targets and labels, converging stakes. -/
def PConv : List (Act V) → (ℕ → List (Act V)) → Prop
  | [], Λ => ∀ n, Λ n = []
  | b :: l, Λ => ∃ (A : ℕ → Attack V) (Λ' : ℕ → List (Act V)), (∀ n, Λ n = (A n, b.2) :: Λ' n) ∧ (∀ n, (A n).targets = b.1.targets) ∧
      (∀ j ∈ b.1.targets, Tendsto (fun n => (A n).stake j) atTop (𝓝 (b.1.stake j))) ∧ PConv l Λ'

theorem PConv.sub : ∀ (l : List (Act V)) {Λ : ℕ → List (Act V)}, PConv l Λ → ∀ {φ : ℕ → ℕ}, StrictMono φ →
    PConv l (fun n => Λ (φ n))
  | [], _, h, _, _ => fun n => h _
  | _ :: l, _, ⟨A, Λ', h1, h2, h3, h4⟩, φ, hφ => ⟨fun n => A (φ n), fun n => Λ' (φ n), fun n => h1 _, fun n => h2 _,
      fun j hj => (h3 j hj).comp hφ.tendsto_atTop, PConv.sub l h4 hφ⟩

theorem limA_self (hv : a.Valid L.G c i) : limA a.targets a.stake = a := by
  have : a.targets.filter (fun j => 0 < a.stake j) = a.targets := filter_true_of_mem hv.pos
  simp only [limA, this]

theorem plan_cont (hM : Lott L) (hf : Reg L.f) (hL : Closed L) : ∀ (l : List (Act V)) (N : ℕ) (c : Config V),
    c.active.card ≤ N → (l = [] → c.active.card < N) → Good c → Later K N → VP L i c l →
    ∀ (C : ℕ → Config V) (Λ : ℕ → List (Act V)) (w : ℕ → V → ℝ) (w0 : V → ℝ), Conv C c → PConv l Λ →
    (∀ n, VP L i (C n) (Λ n)) → (∀ n, w n ∈ Phi L K i (Λ n) (C n)) →
    (∀ j, Tendsto (fun n => w n j) atTop (𝓝 (w0 j))) → w0 ∈ Phi L K i l c
  | [], N, c, _, hN, hc, hK, _, C, Λ, w, w0, hC, hP, _, hw, hl =>
      hK.cl c hc (hN rfl) C w w0 hC (fun n => by have := hw n; rw [hP n] at this; exact this) hl
  | (a, t) :: l, N, c, hN, _, hc, hK, hv, C, Λ, w, w0, hC, hP, hvn, hw, hl => by
      obtain ⟨A, Λ', h1, h2, h3, h4⟩ := hP
      have hvn' : ∀ n, VP L i (C n) ((A n, t) :: Λ' n) := fun n => h1 n ▸ hvn n
      obtain ⟨v, v0, ψ, hψ, k1, k2, k3, k4⟩ := split_conv hM hf hK hC hN hvn' h2 (w := w) fun n => h1 n ▸ hw n
      have hA : AConv L (fun n => C (ψ n)) c i (fun n => A (ψ n)) a.targets a.stake :=
        ⟨hC.sub hψ, hc, fun n => (hvn' _).1, fun n => h2 _, fun j hj => (h3 j hj).comp hψ.tendsto_atTop⟩
      have sum := fun j => hA.value hf hL (t := t) (fun n => (hvn' _).2.1) (v := fun n o => v (ψ n) o j) (fun o ho => k1 o ho j) (fun n => k4 (ψ n) j)
        ((hl j).comp hψ.tendsto_atTop)
      have af := fun (o : Out V) (ho : o ∈ outs i a) => hA.aft (o := o) (by rw [limA_self hv.1]; exact ho)
      rw [limA_self hv.1] at sum af
      have fm := full_mem (i := i) hv.1.nonempty
      refine ⟨v0, fun o ho e => ?_, ?_, sum⟩
      · exact hK.cl _ (good_aft hc hv.1 ho) (lt_of_lt_of_le (card_aft_lt hv.1 ho) hN)
          _ (fun n => v (ψ n) o) _ (af o ho) (fun n => k2 (ψ n) o ho e) (k1 o ho)
      · have lt := lt_of_lt_of_le (card_aft_lt hv.1 fm) hN
        refine plan_cont hM hf hL l N _ lt.le (fun _ => lt) (good_aft hc hv.1 fm)
          hK hv.2.2 _ (fun n => Λ' (ψ n)) (fun n => v (ψ n) (a.targets, i)) _ (af _ fm) (h4.sub l hψ) (fun n => ?_)
          (fun n => k3 _) (k1 _ fm)
        have h := (hvn' (ψ n)).2.2
        have e' : full i (A (ψ n)) = (a.targets, i) := by unfold full; rw [h2]
        rw [e'] at h; exact h

/-- **Every plan can be approximated** at nearby configurations. -/
theorem plan_near (hL : Closed L) : ∀ (l : List (Act V)) (c : Config V), Good c → VP L i c l →
    ∀ (C : ℕ → Config V), Conv C c → ∃ Λ : ℕ → List (Act V), PConv l Λ ∧ ∀ n, VP L i (C n) (Λ n)
  | [], _, _, _, _, _ => ⟨fun _ => [], fun _ => rfl, fun _ => trivial⟩
  | (a, t) :: l, c, hc, hv, C, hC => by
      have hi := hc.pos i hv.1.active
      let A : ℕ → Attack V := fun n => ⟨a.targets, fun j => a.stake j * ((C n).res i / c.res i)⟩
      have hin : ∀ n, 0 < (C n).res i := fun n => (hC.good n).pos i (hC.act n ▸ hv.1.active)
      have vA : ∀ n, (A n).Valid L.G (C n) i := fun n => ⟨hC.act n ▸ hv.1.active, hv.1.nonempty, fun j hj => (hC.nbr n).2 (hv.1.nbr j hj),
        fun j hj => mul_pos (hv.1.pos j hj) (div_pos (hin n) hi), by
          show ∑ j ∈ a.targets, a.stake j * ((C n).res i / c.res i) = _
          rw [← sum_mul, hv.1.total]; field_simp⟩
      have lim : ∀ j ∈ a.targets, Tendsto (fun n => (A n).stake j) atTop (𝓝 (a.stake j)) := fun j _ => by
        have := (tendsto_const_nhds (x := a.stake j)).mul ((hC.lim i).div_const (c.res i))
        rwa [div_self hi.ne', mul_one] at this
      have hA : AConv L C c i A a.targets a.stake := ⟨hC, hc, vA, fun _ => rfl, lim⟩
      have af := hA.aft (o := full i a) (by rw [limA_self hv.1]; exact full_mem hv.1.nonempty)
      rw [limA_self hv.1] at af
      obtain ⟨Λ, h1, h2⟩ := plan_near hL l _ (good_aft hc hv.1 (full_mem hv.1.nonempty)) hv.2.2 _ af
      exact ⟨fun n => (A n, t) :: Λ n, ⟨A, Λ, fun _ => rfl, fun _ => rfl, lim, h1⟩,
        fun n => ⟨vA n, hL.near c i a t hc hv.1 hv.2.1 C hC n, h2 n⟩⟩

end SR06
