/- SP01Sure: from the game with labels and a lottery to the game with one heir, for equilibria with memory.

In `Model` (used for the rules R1 to R6) a move is an attack without a label, and a history records which fronts were won.  In the game of
the paper every attack has a label, also when the rule ignores it, and a history records the heir after a total defeat; an heir with
probability zero is a possible outcome too.  This file compares the two: if a rule `L` gives the land with probability one to the heir named
by `M`, then every payoff vector of an equilibrium with memory of `L` is one of `M`.  So the absence of an equilibrium in `M` carries over to `L`.
The other direction is not claimed: `L` has states (heirs with probability zero) that never occur in `M`. -/
import SP01Vectors
import SP01Twin

open Finset

namespace SP01

open SR01 SR06

variable {V : Type} [Fintype V] [DecidableEq V] {L : LModel V} {M : Model V} {c : Config V} {i : V} {P : Finset V}

/-- The move `b` of the game with labels is the attack `a` of the game with one heir, and its lottery is the sure choice of that heir. -/
structure Point (L : LModel V) (M : Model V) (c : Config V) (i : V) (b : Act V) (a : Attack V) : Prop where
  same : Same a b.1
  lot : ∀ h ∈ a.targets, L.lot c i b h = if h = M.heir c i a then 1 else 0

/-- **`L` gives the land for certain to the heir named by `M`.**  Only states with positive resources and possible attacks matter; labels are
free, and it does not matter what is written down for rulers who are not attacked. -/
structure Sure (L : LModel V) (M : Model V) : Prop where
  G : L.G = M.G
  f : L.f = M.f
  heir : ∀ c i a, Good c → a.Valid M.G c i → M.heir c i a ∈ a.targets
  down : ∀ c i b, Good c → b.1.Valid M.G c i → L.tag c i b.1 b.2 → M.allow c i b.1 ∧ Point L M c i b b.1
  up : ∀ c i a, Good c → a.Valid M.G c i → M.allow c i a → ∃ b, L.tag c i b.1 b.2 ∧ Point L M c i b a

/-- A plan with labels and a plan without labels that consist of the same attacks. -/
def Off (L : LModel V) (M : Model V) (i : V) : Config V → List (Act V) → List (Attack V) → Prop
  | _, [], [] => True
  | c, b :: l, a :: k => Point L M c i b a ∧ Off L M i (after M c i a a.targets) l k
  | _, _, _ => False

theorem Off.nil : ∀ {l : List (Act V)} {k : List (Attack V)} {c : Config V}, Off L M i c l k → (l = [] ↔ k = [])
  | [], [], _, _ => by simp
  | _ :: _, _ :: _, _, _ => by simp
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim

/-- The outcome with labels that belongs to the set `W` of fronts won. -/
def mk1 (M : Model V) (c : Config V) (i : V) (a : Attack V) (W : Finset V) : Out V := (W, if W = ∅ then M.heir c i a else i)

theorem mk1_mem (H : Sure L M) (hc : Good c) {a : Attack V} (hv : a.Valid M.G c i) {W : Finset V} (hW : W ⊆ a.targets) : mk1 M c i a W ∈ outs i a := by
  refine mem_outs.2 ⟨hW, ?_⟩
  show if W = ∅ then (if W = ∅ then M.heir c i a else i) ∈ a.targets else (if W = ∅ then M.heir c i a else i) = i
  split_ifs with e
  · exact H.heir c i a hc hv
  · rfl

omit [Fintype V] in
theorem mk1_full {a : Attack V} (hn : a.targets.Nonempty) {W : Finset V} : mk1 M c i a W = full i a ↔ W = a.targets := by
  constructor
  · intro h; exact (Prod.mk.inj h).1
  · rintro rfl; exact Prod.ext rfl (ite_eq_right hn.ne_empty)

omit [Fintype V] in
theorem mk1_aft (a : Attack V) (W : Finset V) : aft c i a (mk1 M c i a W) = after M c i a W := by
  refine Config.ext (funext fun v => ?_) rfl
  show (if c.owner v ∈ W then i else if W = ∅ ∧ c.owner v = i then (if W = ∅ then M.heir c i a else i) else c.owner v) =
    (if c.owner v ∈ W then i else if W = ∅ ∧ c.owner v = i then M.heir c i a else c.owner v)
  by_cases e : W = ∅ <;> simp [e]

theorem good_after (H : Sure L M) (hc : Good c) {a : Attack V} (hv : a.Valid M.G c i) {W : Finset V} (hW : W ⊆ a.targets) : Good (after M c i a W) := by
  rw [← mk1_aft]; exact good_aft (L := L) hc (H.G ▸ hv) (mk1_mem H hc hv hW)

/-- One battle: the sum over all outcomes with labels is the sum over the sets of fronts won. -/
theorem sum_point (H : Sure L M) (hc : Good c) {b : Act V} {a : Attack V} (hv : a.Valid M.G c i) (h : Point L M c i b a) (F : Out V → ℝ) :
    ∑ o ∈ outs i b.1, pro L c i b o * F o = ∑ W ∈ a.targets.powerset, prob M c a W * F (mk1 M c i a W) := by
  have hf : (L.at i).f = M.f := H.f
  have e0 : ∀ W ⊆ a.targets, prob (L.at i) c b.1 W = prob M c a W := fun W hW => h.same.prob hf hW
  rw [h.same.outs, sum_outs, ← add_sum_erase _ _ (empty_mem_powerset a.targets)]
  congr 1
  · have : ∀ k ∈ a.targets, pro L c i b (∅, k) * F (∅, k) = if k = M.heir c i a then prob M c a ∅ * F (∅, k) else 0 := by
      intro k hk
      unfold pro
      simp only [ite_true]
      rw [e0 _ (empty_subset _), h.lot k hk]
      split_ifs <;> simp
    rw [sum_congr rfl this, sum_ite_eq' a.targets, ite_eq_left (H.heir c i a hc hv)]
    simp [mk1]
  · refine sum_congr rfl fun W hW => ?_
    obtain ⟨hne, hW⟩ := mem_erase.1 hW
    unfold pro mk1
    simp only [hne, ite_false, mul_one]
    rw [e0 _ (mem_powerset.1 hW)]

/-- The outcomes with labels that belong to a list of sets of fronts won. -/
def mk (M : Model V) (i : V) : Config V → List (Attack V) → List (Finset V) → List (Out V)
  | c, a :: k, W :: ω => mk1 M c i a W :: mk M i (after M c i a W) k ω
  | _, _, _ => []

theorem off_outc (H : Sure L M) : ∀ {l : List (Act V)} {k : List (Attack V)} {c : Config V}, Good c → ValidPlan M i c k → Off L M i c l k →
    ∀ ω, SR03.Outc k ω → Outc i l (mk M i c k ω)
  | [], [], _, _, _, _, _, ho => by
      have ho : _ = [] := ho
      subst ho; rfl
  | b :: l, a :: k, c, hc, hk, h, ω, ho => by
      cases ω with
      | nil => exact ho.elim
      | cons W ω =>
        obtain ⟨hW, ho⟩ := ho
        have hv := hk.1
        refine ⟨by rw [h.1.same.outs]; exact mk1_mem H hc hv hW, ?_⟩
        rw [h.1.same.full]
        by_cases e : W = a.targets
        · rw [ite_eq_left ((mk1_full hv.nonempty).2 e)]
          rw [ite_eq_left e] at ho
          subst e
          exact off_outc H (good_after H hc hv subset_rfl) hk.2.2 h.2 ω ho
        · rw [ite_eq_right fun h => e ((mk1_full hv.nonempty).1 h)]
          rw [ite_eq_right e] at ho
          subst ho
          cases k <;> rfl
  | [], _ :: _, _, _, _, h, _, _ => h.elim
  | _ :: _, [], _, _, _, h, _, _ => h.elim

theorem off_run (H : Sure L M) : ∀ {l : List (Act V)} {k : List (Attack V)} {c : Config V}, Good c → ValidPlan M i c k → Off L M i c l k →
    ∀ ω, SR03.Outc k ω → run i l (mk M i c k ω) c = SR03.run M i k ω c
  | [], [], _, _, _, _, _, _ => rfl
  | b :: l, a :: k, c, hc, hk, h, ω, ho => by
      cases ω with
      | nil => exact ho.elim
      | cons W ω =>
        obtain ⟨hW, ho⟩ := ho
        have hv := hk.1
        show (if mk1 M c i a W = full i b.1 then run i l (mk M i (after M c i a W) k ω) (aft c i b.1 (mk1 M c i a W)) else aft c i b.1 (mk1 M c i a W)) =
          (if W = a.targets then SR03.run M i k ω (after M c i a W) else after M c i a W)
        rw [h.1.same.full, h.1.same.aft (mk1_mem H hc hv hW), mk1_aft]
        by_cases e : W = a.targets
        · rw [ite_eq_left ((mk1_full hv.nonempty).2 e), ite_eq_left e]
          rw [ite_eq_left e] at ho
          subst e
          exact off_run H (good_after H hc hv subset_rfl) hk.2.2 h.2 ω ho
        · rw [ite_eq_right fun h => e ((mk1_full hv.nonempty).1 h), ite_eq_right e]
  | [], _ :: _, _, _, _, h, _, _ => h.elim
  | _ :: _, [], _, _, _, h, _, _ => h.elim

/-- The two plans have the same expected values. -/
theorem off_exec (H : Sure L M) : ∀ {l : List (Act V)} {k : List (Attack V)} {c : Config V}, Good c → ValidPlan M i c k → Off L M i c l k →
    ∀ F : List (Out V) → ℝ, execH L i l c F = SR03.execH M i k c (fun ω => F (mk M i c k ω))
  | [], [], _, _, _, _, _ => rfl
  | b :: l, a :: k, c, hc, hk, h, F => by
      have hv := hk.1
      show ∑ o ∈ outs i b.1, pro L c i b o * (if o = full i b.1 then execH L i l (aft c i b.1 o) (fun ω => F (o :: ω)) else F [o]) =
        ∑ W ∈ a.targets.powerset, prob M c a W * (if W = a.targets then SR03.execH M i k (after M c i a W) (fun ω => F (mk M i c (a :: k) (W :: ω))) else F (mk M i c (a :: k) [W]))
      rw [sum_point H hc hv h.1]
      refine sum_congr rfl fun W hW => ?_
      have hW := mem_powerset.1 hW
      rw [h.1.same.full, h.1.same.aft (mk1_mem H hc hv hW), mk1_aft]
      congr 1
      by_cases e : W = a.targets
      · rw [ite_eq_left ((mk1_full hv.nonempty).2 e), ite_eq_left e]
        subst e
        exact off_exec H (good_after H hc hv subset_rfl) hk.2.2 h.2 _
      · rw [ite_eq_right fun h => e ((mk1_full hv.nonempty).1 h), ite_eq_right e]
        cases k <;> rfl
  | [], _ :: _, _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, _, h, _ => h.elim

/-- Every plan with labels, without its labels. -/
theorem off_down (H : Sure L M) : ∀ (l : List (Act V)) (c : Config V), Good c → VP L i c l → ValidPlan M i c (l.map Prod.fst) ∧ Off L M i c l (l.map Prod.fst)
  | [], _, _, _ => ⟨trivial, trivial⟩
  | b :: l, c, hc, hl => by
      have hv : b.1.Valid M.G c i := H.G ▸ hl.1
      obtain ⟨h1, h2⟩ := H.down c i b hc hv hl.2.1
      have e : aft c i b.1 (full i b.1) = after M c i b.1 b.1.targets := by
        rw [← (mk1_full (M := M) (c := c) hv.nonempty).2 rfl, mk1_aft]
      have hl2 := hl.2.2
      rw [e] at hl2
      obtain ⟨g1, g2⟩ := off_down H l _ (good_after H hc hv subset_rfl) hl2
      exact ⟨⟨hv, h1, g1⟩, h2, g2⟩

/-- Every plan without labels can be written with labels. -/
theorem off_up (H : Sure L M) : ∀ (k : List (Attack V)) (c : Config V), Good c → ValidPlan M i c k → ∃ l, VP L i c l ∧ Off L M i c l k
  | [], _, _, _ => ⟨[], trivial, trivial⟩
  | a :: k, c, hc, hk => by
      have hv := hk.1
      obtain ⟨b, h1, h2⟩ := H.up c i a hc hv hk.2.1
      obtain ⟨l, g1, g2⟩ := off_up H k _ (good_after H hc hv subset_rfl) hk.2.2
      have e : aft c i b.1 (full i b.1) = after M c i a a.targets := by
        rw [h2.same.full, h2.same.aft (full_mem hv.nonempty), ← (mk1_full (M := M) (c := c) hv.nonempty).2 rfl, mk1_aft]
      exact ⟨b :: l, ⟨H.G ▸ h2.same.valid hv, h1, by rw [e]; exact g1⟩, h2, g2⟩

theorem off_att (H : Sure L M) {l : List (Act V)} {k : List (Attack V)} (hc : Good c) (hk : ValidPlan M i c k) (h : Off L M i c l k)
    (hne : k ≠ [] → ∀ ω, SR03.Outc k ω → (SR03.run M i k ω c).active.card < c.active.card ∧ Good (SR03.run M i k ω c))
    {K K' : Config V → Set (V → ℝ)} {C C' : Set (V → ℝ)} (hK : ∀ c', Good c' → c'.active.card < c.active.card → K c' ⊆ K' c') (hC : C ⊆ C') :
    Att L K C i l c ⊆ SR03.Att M K' C' i k c := by
  rintro w ⟨h1, h2⟩
  refine ⟨fun e => hC (h1 (h.nil.2 e)), fun e => ?_⟩
  obtain ⟨g, g1, g2⟩ := h2 fun e' => e (h.nil.1 e')
  refine ⟨fun ω => g (mk M i c k ω), fun ω ho => ?_, fun j => ?_⟩
  · have := g1 _ (off_outc H hc hk h ω ho)
    rw [off_run H hc hk h ω ho] at this
    obtain ⟨n1, n2⟩ := hne e ω ho
    exact hK _ n2 n1 this
  · rw [g2 j, off_exec H hc hk h]

/-- **Payoff vectors of equilibria with memory** of the game with labels are payoff vectors of the game with one heir. -/
theorem eqS_sure (H : Sure L M) (hh : HeirOK M) : ∀ c P, Good c → EqS L c P ⊆ SR03.EqS M c P := by
  refine state_ind fun c P ih1 ih2 hc w hw => ?_
  by_cases hd : c.active \ P = ∅
  · exact (SR03.EqS_done hd).2 ((EqS_done hd).1 hw)
  · obtain ⟨u, h1, h2⟩ := (EqS_avg hd).1 hw
    refine (SR03.EqS_avg hh hd).2 ⟨u, fun i hi hiP => ?_, h2⟩
    obtain ⟨l, g1, g2, g3⟩ := h1 i hi hiP
    have sub : ∀ {l k}, ValidPlan M i c k → Off L M i c l k →
        Att L (fun c' => EqS L c' ∅) (EqS L c (insert i P)) i l c ⊆ SR03.Att M (fun c' => SR03.EqS M c' ∅) (SR03.EqS M c (insert i P)) i k c := fun hk h =>
      off_att H hc hk h (fun e ω ho => ⟨(SR03.run_card hh _ ω c hk ho).2 e, SR03.run_good hh _ ω c hc hk ho⟩) (fun c' g h => ih1 c' h ∅ g) (ih2 i hi hiP hc)
    obtain ⟨e1, e2⟩ := off_down H l c hc g1
    refine ⟨_, e1, sub e1 e2 g2, fun k hk => ?_⟩
    obtain ⟨l', e3, e4⟩ := off_up H k c hc hk
    obtain ⟨w', g4, g5⟩ := g3 l' e3
    exact ⟨w', sub hk e4 g4, g5⟩

/-- **An equilibrium with memory of the game with labels, all outcomes recorded, gives one of the game with one heir.**  Hence the absence of
equilibria carries over from the second game to the first. -/
theorem spe_sure (H : Sure L M) (hh : HeirOK M) (hL : Lott L) (hf : ∀ x, 0 < x → 0 < M.f x) (hc : Good c) (h : ∃ σ, IsSPE L (c, P) σ) :
    ∃ σ, SR03.IsSPE M (c, P) σ := by
  obtain ⟨σ, hσ⟩ := h
  have hf' : ∀ x, 0 < x → 0 < L.f x := by rw [H.f]; exact hf
  obtain ⟨τ, h, -⟩ := SR03.EqS_sound hh hf c P hc _ (eqS_sure H hh c P hc (spe_eqS hL hf' c P hc σ hσ))
  exact ⟨τ, h⟩

end SP01
