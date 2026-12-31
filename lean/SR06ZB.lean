/- SR06ZB: optimal attacks in the game with a lottery for the heir: outer rulers play as in the deterministic model, the middle ruler's payoff vectors are averages. -/
import SR06ZA
import SR06M

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SR06

open Real SR03 SR04 SR05
open SR01 hiding stk

variable {V : Type} [Fintype V] [DecidableEq V] {L : LModel V} {M : Model V} {c c' : Config V} {i j k m h t r : V} {P Q R : Finset V} {a : Attack V} {b : Act V} {l : List (Act V)} {A u : V → ℝ}
  {T B : ℝ}

/-- An optimal attack of `r` at `c`, compared with all other attacks. -/
def WarL (L : LModel V) (c : Config V) (r : V) (A : V → ℝ) : Prop :=
  (∃ b l, VP L r c (b :: l) ∧ A ∈ SR06.Phi L (fun c => SR06.EqS L c ∅) r (b :: l) c) ∧
    ∀ b l, VP L r c (b :: l) → ∃ B ∈ SR06.Phi L (fun c => SR06.EqS L c ∅) r (b :: l) c, B r ≤ A r

/-- The rule, the contest function and the map. -/
structure Lx (γ : ℝ) (L : LModel V) : Prop where
  rule : Rule L
  f : L.f = tullock γ
  conn : L.G.Connected

theorem step_L (hw : u ∈ SR06.EqS L c P) (hd : c.active \ P ≠ ∅) : ∃ D : V → V → ℝ, (∀ j, u j * ((c.active \ P).card : ℝ) = ∑ i ∈ c.active \ P, D i j) ∧
    ∀ i ∈ c.active \ P, D i ∈ SR06.Opt L (fun c => SR06.EqS L c ∅) (SR06.EqS L c (insert i P)) i c := by
  obtain ⟨D, h1, h2⟩ := (SR06.EqS_avg hd).1 hw
  have pos : ((c.active \ P).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 (ne_empty_iff_nonempty.1 hd)).ne'
  exact ⟨D, fun j => by rw [h2 j, div_mul_cancel₀ _ pos], fun i hi => h1 i (mem_sdiff.1 hi).1 (mem_sdiff.1 hi).2⟩

theorem opt_cases {C : Set (V → ℝ)} (hu : u ∈ SR06.Opt L (fun c => SR06.EqS L c ∅) C r c) : (u ∈ C ∨ WarL L c r u) ∧
    ∀ b l, VP L r c (b :: l) → ∃ B ∈ SR06.Phi L (fun c => SR06.EqS L c ∅) r (b :: l) c, B r ≤ u r := by
  obtain ⟨l, h1, h2, h3⟩ := hu
  have oth : ∀ b l, VP L r c (b :: l) → ∃ B ∈ SR06.Phi L (fun c => SR06.EqS L c ∅) r (b :: l) c, B r ≤ u r := fun b l' hl => by
    obtain ⟨w, h4, h5⟩ := h3 _ hl
    exact ⟨w, ((SR06.att_iff hl).1 h4).resolve_left (fun h => by simp at h) |>.2, h5⟩
  refine ⟨?_, oth⟩
  rcases (SR06.att_iff h1).1 h2 with h | h
  · exact Or.inl h.2
  · cases l with
    | nil => exact absurd rfl h.1
    | cons b l => exact Or.inr ⟨⟨b, l, h1, h.2⟩, oth⟩

theorem opt_war {C : Set (V → ℝ)} (hu : u ∈ SR06.Opt L (fun c => SR06.EqS L c ∅) C r c) (hw : ∀ w ∈ C, w r < T)
    (ha : ∃ b l, VP L r c (b :: l) ∧ ∀ A ∈ SR06.Phi L (fun c => SR06.EqS L c ∅) r (b :: l) c, T ≤ A r) : WarL L c r u := by
  obtain ⟨h1, h2⟩ := opt_cases hu
  refine h1.resolve_left fun h => ?_
  obtain ⟨b, l, h3, h4⟩ := ha
  obtain ⟨w, h5, h6⟩ := h2 b l h3
  linarith [h4 w h5, hw u h]

theorem opt_hull {C : Set (V → ℝ)} (hu : u ∈ SR06.Opt L (fun c => SR06.EqS L c ∅) C r c) (hw : ∀ w ∈ C, w t ≤ T) (hA : ∀ A, WarL L c r A → A t ≤ T) : u t ≤ T :=
  (opt_cases hu).1.elim (hw u) (hA u)

theorem bound_L (h0 : c.res t ≤ T) (hA : ∀ r ∈ c.active, r ∉ R → ∀ A, WarL L c r A → A t ≤ T) : ∀ P, R ⊆ P → ∀ w ∈ SR06.EqS L c P, w t ≤ T := by
  refine round_ind c fun P ih hR w hw => ?_
  by_cases hd : c.active \ P = ∅
  · rw [(SR06.EqS_done hd).1 hw]; exact h0
  obtain ⟨D, h1, h2⟩ := step_L hw hd
  refine SR04.avg_le (ne_empty_iff_nonempty.1 hd) (h1 t) fun r hr => ?_
  obtain ⟨hr1, hr2⟩ := mem_sdiff.1 hr
  exact opt_hull (h2 r hr) (ih r hr1 hr2 (hR.trans (subset_insert _ _))) (hA r hr1 fun e => hr2 (hR e))

theorem WarL.ge (h : WarL L c r A) (ha : ∃ b l, VP L r c (b :: l) ∧ ∀ A ∈ SR06.Phi L (fun c => SR06.EqS L c ∅) r (b :: l) c, T ≤ A r) : T ≤ A r := by
  obtain ⟨b, l, h1, h2⟩ := ha
  obtain ⟨B, h3, h4⟩ := h.2 b l h1
  exact (h2 B h3).trans h4

section
variable {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1)
include h0 h1

theorem Lx.poor (hL : Lx γ L) : PoorRewarding L.f := by rw [hL.f]; exact tullock_poor h0 h1
theorem Lx.reg (hL : Lx γ L) : Reg L.f := by rw [hL.f]; exact tullock_reg h0

theorem Lx.nice (hL : Lx γ L) (h : V) : Nice (L.at h) :=
  ⟨at_heir h, hL.conn, hL.poor h0 h1, (hL.reg h0 h1).zero, fun _ _ _ => trivial⟩

theorem Lx.sys (hL : Lx γ L) (h : V) : Sys (L.at h) (K3 L) := k3_sys hL.rule (hL.reg h0 h1) (hL.poor h0 h1) hL.conn (Mt.at L h)
theorem Lx.full (hL : Lx γ L) : Full (K3 L) := k3_full hL.rule (hL.reg h0 h1) (hL.poor h0 h1) hL.conn

/-- The payoffs of a plan of the middle ruler. -/
theorem Lx.split (hL : Lx γ L) (hc : Good c) (h4 : c.active.card ≤ 4) (hv : VP L j c (b :: l)) (hA : A ∈ SR06.Phi L (fun c => SR06.EqS L c ∅) j (b :: l) c) :
    ∃ B : V → V → ℝ, (∀ t, A t = ∑ h ∈ b.1.targets, L.lot c j b h * B h t) ∧ ∀ h ∈ b.1.targets, B h j = A j ∧
      B h ∈ SR03.Phi (L.at h) (fun c => K3 L c ∅) j (b.1 :: l.map Prod.fst) c := by
  obtain ⟨B, h2, h3⟩ := phi_split hL.rule (hL.reg h0 h1) (hL.poor h0 h1) hL.conn hc h4 hv hA
  exact ⟨B, h2, fun h hh => ⟨(h3 h hh).1, (h3 h hh).2 _ (Mt.at L h) (ite_eq_left hh)⟩⟩

/-- An attack on a single ruler: no lottery. -/
theorem Lx.one (hL : Lx γ L) (hc : Good c) (h4 : c.active.card ≤ 4) (hv : VP L r c (b :: l)) (hA : A ∈ SR06.Phi L (fun c => SR06.EqS L c ∅) r (b :: l) c) (ht : b.1.targets = {j}) (h : V) :
    A ∈ SR03.Phi (L.at h) (fun c => K3 L c ∅) r (b.1 :: l.map Prod.fst) c := by
  obtain ⟨B, h2, h3⟩ := phi_split hL.rule (hL.reg h0 h1) (hL.poor h0 h1) hL.conn hc h4 hv hA
  have e := hL.rule.lott.one _ _ _ _ hv.1 hv.2.1
  have hj : j ∈ b.1.targets := by rw [ht]; simp
  rw [ht, sum_singleton] at e
  have : A = B j := funext fun t => by rw [h2 t, ht, sum_singleton]; rw [show L.lot c r b j = 1 from e, one_mul]
  rw [this]
  refine (h3 j hj).2 _ (Mt.at L h) ?_
  have := at_heir (L := L) h c r b.1 hv.1.nonempty
  rwa [ht, mem_singleton] at this

/-- The optimal attacks of an outer ruler. -/
theorem Lx.leaf (hL : Lx γ L) (hc : Good c) (h4 : c.active.card ≤ 4) (hs : ∀ a : Attack V, a.Valid L.G c r → a.targets = {j}) (h : V) (hA : WarL L c r A) : War (L.at h) (K3 L) c r A := by
  obtain ⟨⟨b, l, hv, hA⟩, hB⟩ := hA
  refine ⟨⟨b.1, l.map Prod.fst, VP.val (Mt.at L h) _ _ hv, hL.one h0 h1 hc h4 hv hA (hs _ hv.1) h⟩, fun a' l' hl' => ?_⟩
  obtain ⟨l2, e, h5⟩ := val_VP hL.rule (Mt.at L h) _ _ hl'
  cases l2 with
  | nil => simp at e
  | cons b2 l2 =>
    simp only [List.map_cons, List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨B, h6, h7⟩ := hB _ _ h5
    exact ⟨B, hL.one h0 h1 hc h4 h5 h6 (hs _ h5.1) h, h7⟩

theorem Lx.can_leaf (hL : Lx γ L) (hc : Good c) (h4 : c.active.card ≤ 4) (hs : ∀ a : Attack V, a.Valid L.G c r → a.targets = {j}) (h : V)
    (ha : ∃ a l, ValidPlan (L.at h) r c (a :: l) ∧ ∀ A ∈ SR03.Phi (L.at h) (fun c => K3 L c ∅) r (a :: l) c, T ≤ A r) :
    ∃ b l, VP L r c (b :: l) ∧ ∀ A ∈ SR06.Phi L (fun c => SR06.EqS L c ∅) r (b :: l) c, T ≤ A r := by
  obtain ⟨a, l, h2, h3⟩ := ha
  obtain ⟨l2, e, h5⟩ := val_VP hL.rule (Mt.at L h) _ _ h2
  cases l2 with
  | nil => simp at e
  | cons b2 l2 =>
    simp only [List.map_cons, List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨b2, l2, h5, fun A hA => h3 A (hL.one h0 h1 hc h4 h5 hA (hs _ h5.1) h)⟩

/-- An optimal attack of the middle ruler is an average of vectors that are optimal attacks in the deterministic models. -/
theorem Lx.centre (hL : Lx γ L) (hc : Good c) (h4 : c.active.card ≤ 4) (hA : WarL L c j A) :
    ∃ b l, ∃ B : V → V → ℝ, VP L j c (b :: l) ∧ (∀ t, A t = ∑ h ∈ b.1.targets, L.lot c j b h * B h t) ∧ ∀ h ∈ b.1.targets, B h j = A j ∧
      B h ∈ SR03.Phi (L.at h) (fun c => K3 L c ∅) j (b.1 :: l.map Prod.fst) c ∧ War (L.at h) (K3 L) c j (B h) := by
  obtain ⟨⟨b, l, hv, hA⟩, hB⟩ := hA
  obtain ⟨B, h2, h3⟩ := hL.split h0 h1 hc h4 hv hA
  refine ⟨b, l, B, hv, h2, fun h hh => ⟨(h3 h hh).1, (h3 h hh).2, ⟨b.1, l.map Prod.fst, VP.val (Mt.at L h) _ _ hv, (h3 h hh).2⟩, fun a' l' hl' => ?_⟩⟩
  obtain ⟨l2, e, h5⟩ := val_VP hL.rule (Mt.at L h) _ _ hl'
  cases l2 with
  | nil => simp at e
  | cons b2 l2 =>
    simp only [List.map_cons, List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨A', h6, h7⟩ := hB _ _ h5
    obtain ⟨B', h8, h9⟩ := phi_split hL.rule (hL.reg h0 h1) (hL.poor h0 h1) hL.conn hc h4 h5 h6
    have hh2 := at_heir (L := L) h c j b2.1 h5.1.nonempty
    refine ⟨B' _, (h9 _ hh2).2 _ (Mt.at L h) rfl, ?_⟩
    rw [(h9 _ hh2).1, (h3 h hh).1]; exact h7

end

end SR06
