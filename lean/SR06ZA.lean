/- SR06ZA: **a lottery of nature as an average of deterministic rules.** With at most three rulers the payoffs do not depend on the rule for the heir, so they form a system of
the deterministic model; with four rulers the payoffs of a plan are the average, with the probabilities of the lottery, of payoff vectors of the deterministic models. -/
import SR06F
import SR05C
import SR04AI

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SR06

open SR01
open SR03 (sumR)

variable {V : Type} [Fintype V] [DecidableEq V] {L : LModel V} {M : Model V} {c c' : Config V} {i j h t : V} {P W : Finset V} {a : Attack V} {b : Act V} {l : List (Act V)}

/-- The deterministic model `M` has the map and the contest function of `L`. -/
structure Mt (L : LModel V) (M : Model V) : Prop where
  G : M.G = L.G
  f : M.f = L.f
  heir : HeirOK M
  all : ∀ c i a, M.allow c i a

theorem Mt.at (L : LModel V) (h : V) : Mt L (L.at h) := ⟨rfl, rfl, at_heir h, fun _ _ _ => trivial⟩

/-- The equilibrium payoffs in states with at most three rulers. -/
def K3 (L : LModel V) (c : Config V) (P : Finset V) : Set (V → ℝ) := {v | Good c ∧ c.active.card ≤ 3 ∧ v ∈ EqS L c P}

theorem after_aft (W : Finset V) : after M c i a W = aft c i a (if W = ∅ then (∅, M.heir c i a) else (W, i)) := by
  refine Config.ext (funext fun v => ?_) ?_
  · by_cases e : W = ∅ <;> simp [after, aft, e]
  · by_cases e : W = ∅ <;> simp [after, aft, e]

theorem after_full (ha : a.targets.Nonempty) : after M c i a a.targets = aft c i a (full i a) := by
  rw [after_aft, ite_eq_right ha.ne_empty]; rfl

theorem Mt.pr (m : Mt L M) (W : Finset V) : prob M c a W = prob (L.at i) c a W := by
  have : M.f = (L.at i).f := m.f
  unfold prob; rw [this]

theorem VP.val (m : Mt L M) : ∀ (l : List (Act V)) (c : Config V), VP L i c l → ValidPlan M i c (l.map Prod.fst)
  | [], _, _ => trivial
  | b :: l, c, h => ⟨m.G ▸ h.1, m.all _ _ _, by rw [after_full h.1.nonempty]; exact VP.val m l _ h.2.2⟩

theorem val_VP (R : Rule L) (m : Mt L M) : ∀ (l : List (Attack V)) (c : Config V), ValidPlan M i c l → ∃ l' : List (Act V), l'.map Prod.fst = l ∧ VP L i c l'
  | [], _, _ => ⟨[], rfl, trivial⟩
  | a :: l, c, h => by
      have v : a.Valid L.G c i := m.G ▸ h.1
      obtain ⟨t, ht⟩ := R.tag c i a v
      obtain ⟨l', e, h'⟩ := val_VP R m l (aft c i a (full i a)) (by rw [← after_full (M := M) v.nonempty]; exact h.2.2)
      exact ⟨(a, t) :: l', by simp [e], v, ht, h'⟩

/-- Two states with the same one or two rulers and the same resources have the same payoffs. -/
theorem two_same (R : Rule L) (hf : Reg L.f) (hp : PoorRewarding L.f) (hG : L.G.Connected) (hc : Good c) (hc' : Good c') (h1 : c.active = c'.active) (h2 : c.res = c'.res)
    (h3 : c.active.card ≤ 2) {v v' : V → ℝ} (hv : v ∈ EqS L c ∅) (hv' : v' ∈ EqS L c' ∅) : v = v' := by
  rcases h3.eq_or_lt with e | e
  · obtain ⟨x, y, xy, hA⟩ := card_eq_two.1 e
    rw [eqS_two R.lott hf hp hG hc xy hA R.tag v hv, eqS_two R.lott hf hp hG hc' xy (h1 ▸ hA) R.tag v' hv']
    unfold duel; rw [h2]
  · rw [eqS_solo (by omega) ∅ v hv, eqS_solo (by rw [← h1]; omega) ∅ v' hv', h2]

/-- The first attack of a plan, with the outcome "all fronts lost" split off. -/
theorem split_sum (hv : b.1.Valid L.G c i) (v : Out V → V → ℝ) (t : V) : ∑ o ∈ outs i b.1, pro L c i b o * v o t =
    prob (L.at i) c b.1 ∅ * ∑ h ∈ b.1.targets, L.lot c i b h * v (∅, h) t + ∑ W ∈ b.1.targets.powerset.erase ∅, prob (L.at i) c b.1 W * v (W, i) t := by
  rw [sum_outs, mul_sum]
  congr 1
  · exact sum_congr rfl fun h _ => by simp [pro, mul_assoc]
  · exact sum_congr rfl fun W hW => by simp [pro, (mem_erase.1 hW).1]

section
variable (R : Rule L) (hf : Reg L.f) (hp : PoorRewarding L.f) (hG : L.G.Connected)
include R hf hp hG

/-- **At most three rulers**: a plan brings the same in the deterministic model. -/
theorem phi_low (m : Mt L M) : ∀ (l : List (Act V)) (c : Config V), Good c → c.active.card ≤ 3 → VP L i c l → ∀ w ∈ Phi L (fun c => EqS L c ∅) i l c,
    w ∈ SR03.Phi M (fun c => K3 L c ∅) i (l.map Prod.fst) c
  | [], c, hc, h3, _, w, hw => ⟨hc, h3, hw⟩
  | b :: l, c, hc, h3, hv, w, ⟨v, h1, h2, h4⟩ => by
      have ne := hv.1.nonempty
      set h0 := M.heir c i b.1 with hh0
      have hm : h0 ∈ b.1.targets := m.heir _ _ _ ne
      have fm := full_mem (i := i) ne
      have lose : ∀ h ∈ b.1.targets, v (∅, h) = v (∅, h0) := fun h hh => by
        have o1 := outs_lose (i := i) hh; have o2 := outs_lose (i := i) hm
        have e1 : ((∅, h) : Out V) ≠ full i b.1 := fun e => ne.ne_empty (congrArg Prod.fst e).symm
        have e2 : ((∅, h0) : Out V) ≠ full i b.1 := fun e => ne.ne_empty (congrArg Prod.fst e).symm
        exact two_same R hf hp hG (good_aft hc hv.1 o1) (good_aft hc hv.1 o2) (by rw [act_aft hv.1 o1, act_aft hv.1 o2]) (res_aft rfl rfl)
          (by have := card_aft_lt hv.1 o1; omega) (h1 _ o1 e1) (h1 _ o2 e2)
      refine ⟨fun W => if W = ∅ then v (∅, h0) else v (W, i), fun W hW e => ?_, ?_, fun t => ?_⟩
      · rw [after_aft, ← hh0]
        by_cases e0 : W = ∅
        · simp only [e0, ite_true]
          have o2 := outs_lose (i := i) hm
          exact ⟨good_aft hc hv.1 o2, by have := card_aft_lt hv.1 o2; omega, h1 _ o2 fun e => ne.ne_empty (congrArg Prod.fst e).symm⟩
        · simp only [e0, ite_false]
          have o2 := outs_win (i := i) hW e0
          exact ⟨good_aft hc hv.1 o2, by have := card_aft_lt hv.1 o2; omega, h1 _ o2 fun e' => e (congrArg Prod.fst e')⟩
      · simp only [ne.ne_empty, ite_false]
        rw [after_full ne]
        exact phi_low m l _ (good_aft hc hv.1 fm) (by have := card_aft_lt hv.1 fm; omega) hv.2.2 _ h2
      · rw [h4 t, split_sum hv.1, ← add_sum_erase _ _ (empty_mem_powerset b.1.targets)]
        congr 1
        · rw [sum_congr rfl fun h hh => by rw [lose h hh], ← sum_mul, R.lott.one _ _ _ _ hv.1 hv.2.1, one_mul, m.pr (i := i)]; simp
        · exact sum_congr rfl fun W hW => by rw [m.pr (i := i)]; simp [(mem_erase.1 hW).1]

/-- **At most four rulers**: the payoffs of a plan are the average of payoffs in deterministic models. -/
theorem phi_split (hc : Good c) (h4 : c.active.card ≤ 4) (hv : VP L j c (b :: l)) {A : V → ℝ} (hA : A ∈ Phi L (fun c => EqS L c ∅) j (b :: l) c) :
    ∃ B : V → V → ℝ, (∀ t, A t = ∑ h ∈ b.1.targets, L.lot c j b h * B h t) ∧ ∀ h ∈ b.1.targets, B h j = A j ∧
      ∀ M, Mt L M → M.heir c j b.1 = h → B h ∈ SR03.Phi M (fun c => K3 L c ∅) j ((b :: l).map Prod.fst) c := by
  obtain ⟨v, h1, h2, h3⟩ := hA
  have ne := hv.1.nonempty
  have fm := full_mem (i := j) ne
  have one := R.lott.one _ _ _ _ hv.1 hv.2.1
  set S := fun t => ∑ W ∈ b.1.targets.powerset.erase ∅, prob (L.at j) c b.1 W * v (W, j) t with hS
  have nf : ∀ h, ((∅, h) : Out V) ≠ full j b.1 := fun h e => ne.ne_empty (congrArg Prod.fst e).symm
  have dead : ∀ h ∈ b.1.targets, v (∅, h) j = 0 := fun h hh => by
    have o1 := outs_lose (i := j) hh
    exact eqS_dead R.lott _ _ (good_aft hc hv.1 o1) _ (h1 _ o1 (nf h)) _ (by rw [act_aft hv.1 o1]; simp)
  refine ⟨fun h t => prob (L.at j) c b.1 ∅ * v (∅, h) t + S t, fun t => ?_, fun h hh => ⟨?_, fun M m e => ?_⟩⟩
  · rw [h3 t, split_sum hv.1]
    have : ∑ h ∈ b.1.targets, L.lot c j b h * S t = S t := by rw [← sum_mul, one, one_mul]
    rw [show ∑ W ∈ b.1.targets.powerset.erase ∅, prob (L.at j) c b.1 W * v (W, j) t = S t from rfl, ← this, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun h _ => by ring
  · show _ * _ + S j = A j
    rw [h3 j, split_sum hv.1, dead h hh, sum_eq_zero fun h' hh' => by rw [dead h' hh', mul_zero]]
  · refine ⟨fun W => if W = ∅ then v (∅, h) else v (W, j), fun W hW e' => ?_, ?_, fun t => ?_⟩
    · rw [after_aft, e]
      by_cases e0 : W = ∅
      · simp only [e0, ite_true]
        have o2 := outs_lose (i := j) hh
        exact ⟨good_aft hc hv.1 o2, by have := card_aft_lt hv.1 o2; omega, h1 _ o2 (nf h)⟩
      · simp only [e0, ite_false]
        have o2 := outs_win (i := j) hW e0
        exact ⟨good_aft hc hv.1 o2, by have := card_aft_lt hv.1 o2; omega, h1 _ o2 fun e'' => e' (congrArg Prod.fst e'')⟩
    · simp only [ne.ne_empty, ite_false]
      rw [after_full ne]
      exact phi_low R hf hp hG m l _ (good_aft hc hv.1 fm) (by have := card_aft_lt hv.1 fm; omega) hv.2.2 _ h2
    · show _ * _ + S t = _
      rw [← add_sum_erase _ _ (empty_mem_powerset b.1.targets)]
      congr 1
      · rw [m.pr (i := j)]; simp
      · exact sum_congr rfl fun W hW => by rw [m.pr (i := j)]; simp [(mem_erase.1 hW).1]

/-- An answer in the game with the lottery is an answer in the deterministic model (at most three rulers). -/
theorem opt_low (m : Mt L M) (hc : Good c) (h3 : c.active.card ≤ 3) {P' : Finset V} {u : V → ℝ} (hu : u ∈ Opt L (fun c => EqS L c ∅) (EqS L c P') i c) :
    SR04.Ask M (fun c => K3 L c ∅) (K3 L c P') i c u := by
  classical
  obtain ⟨l, h1, h2, h4⟩ := hu
  have conv : ∀ {l : List (Act V)} {w : V → ℝ}, VP L i c l → w ∈ Att L (fun c => EqS L c ∅) (EqS L c P') i l c → w ∈ SR03.Att M (fun c => K3 L c ∅) (K3 L c P') i (l.map Prod.fst) c := by
    intro l w hl hw
    rw [SR03.att_iff]
    rcases (att_iff hl).1 hw with h | h
    · exact Or.inl ⟨by rw [h.1]; rfl, hc, h3, h.2⟩
    · exact Or.inr ⟨by simpa using h.1, phi_low R hf hp hG m l c hc h3 hl w h.2⟩
  have all : ∀ k : List (Attack V), ∃ w : V → ℝ, ValidPlan M i c k → w ∈ SR03.Att M (fun c => K3 L c ∅) (K3 L c P') i k c ∧ w i ≤ u i ∧ (k = l.map Prod.fst → w = u) := by
    intro k
    by_cases hk : ValidPlan M i c k
    swap; · exact ⟨0, fun h => absurd h hk⟩
    by_cases e : k = l.map Prod.fst
    · subst e; exact ⟨u, fun _ => ⟨conv h1 h2, le_rfl, fun _ => rfl⟩⟩
    · obtain ⟨k', e', h5⟩ := val_VP R m k c hk
      obtain ⟨w, h6, h7⟩ := h4 k' h5
      exact ⟨w, fun _ => ⟨e' ▸ conv h5 h6, h7, fun h => absurd h e⟩⟩
  choose A hA using all
  have v0 := VP.val m l c h1
  have e0 : A (l.map Prod.fst) = u := (hA _ v0).2.2 rfl
  exact ⟨A, fun k hk => (hA k hk).1, fun k hk => (hA k hk).2.1, ⟨_, v0, by rw [e0]⟩, fun t b h => by have := h _ v0 (by rw [e0]); rwa [e0] at this,
    fun t b h => by have := h _ v0 (by rw [e0]); rwa [e0] at this⟩

/-- **At most three rulers**: the payoffs form a system of every deterministic model with the same map and contest function. -/
theorem k3_sys (m : Mt L M) : SR04.Sys M (K3 L) := by
  refine ⟨fun c P v h => h.1, fun c P v h hd => (EqS_done hd).1 h.2.2, fun c P v h hd => ?_⟩
  obtain ⟨hc, h3, hv⟩ := h
  obtain ⟨u, h1, h2⟩ := (EqS_avg hd).1 hv
  have pos : ((c.active \ P).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 (ne_empty_iff_nonempty.1 hd)).ne'
  refine ⟨u, fun j => by rw [h2 j, div_mul_cancel₀ _ pos], fun i hi => ?_⟩
  obtain ⟨hi, hiP⟩ := mem_sdiff.1 hi
  exact opt_low R hf hp hG m hc h3 (h1 i hi hiP)

/-- The payoffs add up to all resources. -/
theorem eqS_total : ∀ c P, Good c → ∀ w ∈ EqS L c P, ∑ j, w j = total c := by
  have phi : ∀ (l : List (Act V)) (c : Config V) (k : V), (∀ c', Good c' → c'.active.card < c.active.card → ∀ w ∈ EqS L c' ∅, ∑ j, w j = total c') →
      (l = [] → ∀ w ∈ EqS L c ∅, ∑ j, w j = total c) → Good c → VP L k c l → ∀ w ∈ Phi L (fun c => EqS L c ∅) k l c, ∑ j, w j = total c := by
    intro l
    induction l with
    | nil => intro c k _ h _ _ w hw; exact h rfl w hw
    | cons b l ih =>
      rintro c k h - hc hv w ⟨v, h1, h2, h3⟩
      have each : ∀ o ∈ outs k b.1, ∑ j, v o j = total c := fun o ho => by
        have lt := card_aft_lt hv.1 ho
        have gd := good_aft hc hv.1 ho
        have tt : total (aft c k b.1 o) = total c := total_aft hv.1 ho
        by_cases e : o = full k b.1
        · subst e
          rw [← tt]
          exact ih _ k (fun c' g l' => h c' g (l'.trans lt)) (fun _ => h _ gd lt) gd hv.2.2 _ h2
        · rw [← tt]; exact h _ gd lt _ (h1 o ho e)
      rw [sum_congr rfl fun j _ => h3 j, sum_comm, sum_congr rfl fun o ho => by rw [← mul_sum, each o ho], ← sum_mul, pro_sum R.lott hv.1 hv.2.1, one_mul]
  refine state_ind fun c P ih1 ih2 hc w hw => ?_
  by_cases hd : c.active \ P = ∅
  · rw [(EqS_done hd).1 hw]; rfl
  · obtain ⟨u, h1, h2⟩ := (EqS_avg hd).1 hw
    have pos : ((c.active \ P).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 (ne_empty_iff_nonempty.1 hd)).ne'
    rw [sum_congr rfl fun j _ => h2 j, ← sum_div, sum_comm, div_eq_iff pos, sum_congr rfl fun k hk => ?_, sum_const, nsmul_eq_mul, mul_comm]
    obtain ⟨hk, hkP⟩ := mem_sdiff.1 hk
    obtain ⟨l, h3, h4, -⟩ := h1 k hk hkP
    rcases (att_iff h3).1 h4 with h | h
    · exact ih2 k hk hkP hc _ h.2
    · exact phi l c k (fun c' g lt => ih1 c' lt ∅ g) (fun e => absurd e h.1) hc h3 _ h.2

theorem k3_full : SR05.Full (K3 L) := fun c P v h => eqS_total R hf hp hG c P h.1 v h.2.2

end

end SR06
