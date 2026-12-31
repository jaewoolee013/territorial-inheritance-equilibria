/- SR02Fav: the system `Rel` describes exactly the equilibrium play of three rulers. -/
import SR02Rel
import Mathlib.Algebra.BigOperators.Field

open Finset

namespace SR01

variable {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c c₀ : Config V} {i j k z : V}
  {a : Attack V} {W : Finset V} {s : Profile V} {m : ℝ}

/-- Shares of the army in an attack. -/
noncomputable def sh (c : Config V) (i : V) (a : Attack V) (z : V) : ℝ := stk a z / c.res i

/-- The attack with given shares of the army. -/
noncomputable def ofSh (c : Config V) (i : V) (x : V → ℝ) : Attack V :=
  ⟨univ.filter fun z => 0 < x z, fun z => c.res i * x z⟩

theorem sh_mem {G : SimpleGraph V} (hc : Good c) (hv : a.Valid G c i) :
    sh c i a ∈ Shares (Nbr G c) i := by
  have pi := hc.pos i hv.active
  refine ⟨fun z => ?_, fun z hz => ?_, ?_⟩
  · unfold sh stk
    split_ifs with h
    · exact (div_pos (hv.pos z h) pi).le
    · simp
  · unfold sh stk
    rw [ite_eq_right (fun h => hz (hv.nbr z h)), zero_div]
  · unfold sh stk
    rw [← sum_div, sum_ite_mem, univ_inter, hv.total, div_self pi.ne']

theorem res_mul_sh (hc : Good c) (hi : i ∈ c.active) (z : V) : c.res i * sh c i a z = stk a z := by
  unfold sh; rw [mul_div_cancel₀ _ (hc.pos i hi).ne']

theorem stk_ofSh {N : V → V → Prop} {x : V → ℝ} (hx : x ∈ Shares N i) (z : V) :
    stk (ofSh c i x) z = c.res i * x z := by
  unfold stk ofSh
  simp only [mem_filter, mem_univ, true_and]
  split_ifs with h
  · rfl
  · rw [le_antisymm (not_lt.1 h) (hx.1 z), mul_zero]

theorem ofSh_valid {G : SimpleGraph V} (hc : Good c) (hi : i ∈ c.active) {x : V → ℝ}
    (hx : x ∈ Shares (Nbr G c) i) : (ofSh c i x).Valid G c i := by
  have pi := hc.pos i hi
  refine ⟨hi, ?_, fun j hj => ?_, fun j hj => ?_, ?_⟩
  · by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have : ∑ z, x z = 0 := sum_eq_zero fun z _ => by
      refine le_antisymm (not_lt.1 fun hz => ?_) (hx.1 z)
      have : z ∈ (ofSh c i x).targets := by simp [ofSh, hz]
      rw [h] at this; simp at this
    rw [hx.2.2] at this; exact one_ne_zero this
  · simp only [ofSh, mem_filter, mem_univ, true_and] at hj
    by_contra h
    rw [hx.2.1 j h] at hj; exact lt_irrefl _ hj
  · simp only [ofSh, mem_filter, mem_univ, true_and] at hj
    exact mul_pos pi hj
  · simp only [ofSh]
    rw [← mul_sum, sum_filter_of_ne (fun z _ hz => lt_of_le_of_ne (hx.1 z) (Ne.symm hz)), hx.2.2, mul_one]

theorem sh_ofSh {N : V → V → Prop} (hc : Good c) (hi : i ∈ c.active) {x : V → ℝ}
    (hx : x ∈ Shares N i) : sh c i (ofSh c i x) = x := by
  funext z
  unfold sh; rw [stk_ofSh hx, mul_div_cancel_left₀ _ (hc.pos i hi).ne']

/-- Resources at least `m > 0` for all rulers, total `T`. -/
structure Rich3 (M : Model V) (m T : ℝ) (c : Config V) : Prop where
  good : Good c
  card : c.active.card = 3
  low : ∀ z ∈ c.active, m ≤ c.res z
  tot : total c = T

theorem hit_eq (N : Nice M) (hm : 0 < m) {T : ℝ} (R : Rich3 M m T c) (hi : i ∈ c.active)
    (hv : a.Valid M.G c i) (hz : z ∈ c.active) (hzi : z ≠ i) :
    hit M.f (M.f m) T c.res i (sh c i a) z = T *
      (win M.f (c.res z) (stk a z) * win M.f (c.res z + stk a z) (T - c.res z - stk a z)) := by
  have hs := sh_mem R.good hv
  have hle : stk a z ≤ c.res i := by
    rw [← res_mul_sh (a := a) R.good hi z]
    exact mul_le_of_le_one_right (R.good.pos i hi).le (Shares.le_one hs z)
  have h0 : 0 ≤ stk a z := by
    rw [← res_mul_sh (a := a) R.good hi z]
    exact mul_nonneg (R.good.pos i hi).le (hs.1 z)
  have hle' : c.res z + stk a z ≤ T := by
    have := R.good.add_le_total hzi
    rw [R.tot] at this; linarith
  have lz := R.low z hz
  unfold hit
  rw [res_mul_sh R.good hi, wd_eq N.poor N.zero hm (by linarith) h0 (Or.inl lz),
    wd_eq N.poor N.zero hm (by linarith) (by linarith) (Or.inl (by linarith))]

/-- Payoffs of all three rulers from a plan with at least one attack. -/
theorem plan_value (N : Nice M) (hm : 0 < m) {T : ℝ} (R : Rich3 M m T c) (h0 : Good c₀)
    (hs : Feasible M c₀ s) (hr : Reach M c₀ c)
    (hlow : ∀ c', Reach M c₀ c' → c'.active.card < c.active.card → IsMPE M c' s)
    (hi : i ∈ c.active) {l : List (Attack V)} (hv : ValidPlan M i c (a :: l)) (hz : z ∈ c.active) :
    exec M (fun c' => payoff M s z c' ∅) i (a :: l) c
      = gain M.f (M.f m) T c.active c.res i (sh c i a) z := by
  have key : ∀ w ∈ c.active, w ≠ i → exec M (fun c' => payoff M s w c' ∅) i (a :: l) c
      = hit M.f (M.f m) T c.res i (sh c i a) w := fun w hw hwi => by
    rw [other_value N h0 hs hr hlow R.card hi hv hw hwi, hit_eq N hm R hi hv.1 hw hwi, R.tot]
  unfold gain
  split_ifs with h
  · subst h
    obtain ⟨j, hj, hjz⟩ : ∃ j ∈ c.active, j ≠ z :=
      exists_mem_ne (by rw [R.card]; norm_num) z
    obtain ⟨k, hzk, hjk, hA⟩ := three_split R.card hz hj hjz
    have hk : k ∈ c.active := by rw [hA]; simp
    have hsum := exec_three_sum N h0 hs hr hjz.symm hzk hjk hA (List.cons_ne_nil a l) hv
    have e : c.active.erase z = {j, k} := by
      rw [hA, erase_insert (by simp [hjz.symm, hzk])]
    rw [e, sum_pair hjk, ← key j hj hjz, ← key k hk hzk.symm, ← R.tot]
    linarith
  · exact key z hz h

/-- The plan prescribed by `ω`. -/
noncomputable def planOf (c : Config V) (ω : Om V) (P : Finset V) (i : V) : List (Attack V) :=
  open Classical in
  if ∀ z ∈ c.active, ω.2.1 P i z = ω.2.2 (insert i P) z then [] else [ofSh c i (ω.1 P i)]

/-- **From the system to play.**  If later play is optimal and at `c` every ruler follows `ω`
whenever this is a best reply, then the values at `c` are those of `ω`. -/
theorem follow (N : Nice M) (hm : 0 < m) {T : ℝ} (R : Rich3 M m T c) (h0 : Good c₀)
    (hs : Feasible M c₀ s) (hr : Reach M c₀ c)
    (hlow : ∀ c', Reach M c₀ c' → c'.active.card < c.active.card → IsMPE M c' s)
    {ω : Om V} (hω : Rel M.f (M.f m) T c.active (Nbr M.G c) c.res ω)
    (hsel : ∀ P, ∀ i ∈ c.active, i ∉ P → planOf c ω P i ∈ Best M s c P i → s c P i = planOf c ω P i) :
    ∀ P ⊆ c.active, ∀ z ∈ c.active, payoff M s z c P = ω.2.2 P z := by
  have key : ∀ n P, (c.active \ P).card = n → P ⊆ c.active → ∀ z ∈ c.active,
      payoff M s z c P = ω.2.2 P z := by
    intro n
    induction n with
    | zero =>
      intro P hn hP z hz
      have h1 := card_eq_zero.1 hn
      have h2 : P = c.active := Subset.antisymm hP (sdiff_eq_empty_iff_subset.1 h1)
      unfold payoff
      rw [E_done h1, h2, hω.done z hz]
    | succ n ih =>
      intro P hn hP z hz
      have hne : c.active \ P ≠ ∅ := fun e => by rw [e] at hn; simp at hn
      have hss : P ⊂ c.active := by
        refine ⟨hP, fun h => hne (sdiff_eq_empty_iff_subset.2 h)⟩
      have ih' : ∀ i ∈ c.active \ P, ∀ z ∈ c.active, payoff M s z c (insert i P)
          = ω.2.2 (insert i P) z := by
        intro i hi z hz
        have hi' := mem_sdiff.1 hi
        refine ih (insert i P) ?_ (insert_subset hi'.1 hP) z hz
        rw [sdiff_insert, card_erase_of_mem hi, hn]; rfl
      -- payoffs from the plan prescribed by `ω`
      have pv : ∀ i ∈ c.active \ P, ValidPlan M i c (planOf c ω P i) ∧ ∀ z ∈ c.active,
          pick M s (fun c' => c'.res z) c P i (planOf c ω P i) = ω.2.1 P i z := by
        intro i hi
        have hi' := mem_sdiff.1 hi
        unfold planOf
        split_ifs with h
        · refine ⟨trivial, fun z hz => ?_⟩
          rw [pick_nil, h z hz]; exact ih' i hi z hz
        · rcases hω.choice P hss i hi with h1 | ⟨h1, h2⟩
          · exact absurd h1 h
          · have hv := ofSh_valid R.good hi'.1 h1
            have hvp : ValidPlan M i c [ofSh c i (ω.1 P i)] := ⟨hv, N.all _ _ _, trivial⟩
            refine ⟨hvp, fun z hz => ?_⟩
            have := plan_value N hm R h0 hs hr hlow hi'.1 hvp hz
            rw [sh_ofSh R.good hi'.1 h1] at this
            simp only [pick, List.cons_ne_nil, ite_false]
            rw [h2 z hz]; exact this
      have hpl : ∀ i ∈ c.active \ P, s c P i = planOf c ω P i := by
        intro i hi
        have hi' := mem_sdiff.1 hi
        obtain ⟨p1, p2⟩ := pv i hi
        refine hsel P i hi'.1 hi'.2 ⟨p1, fun l' hl' => ?_⟩
        rw [p2 i hi'.1]
        cases l' with
        | nil =>
          rw [pick_nil]
          have := ih' i hi i hi'.1
          unfold payoff at this
          rw [this]; exact hω.wait P hss i hi
        | cons a l =>
          rw [pick_attack s c P i (List.cons_ne_nil _ _)]
          unfold attackValue
          rw [plan_value N hm R h0 hs hr hlow hi'.1 hl' hi'.1]
          exact hω.best P hss i hi _ (sh_mem R.good hl'.1)
      have hcard : ((c.active \ P).card : ℝ) ≠ 0 := by rw [hn]; positivity
      unfold payoff
      rw [E_avg N.heir (fun i hi hiP => hs c hr P i hi hiP) hne, div_eq_iff hcard, hω.avg P hss z hz]
      refine sum_congr rfl fun i hi => ?_
      rw [hpl i hi]; exact (pv i hi).2 z hz
  exact fun P hP => key _ P rfl hP

/-- **From play to the system.** -/
theorem rel_of_mpe (N : Nice M) (hm : 0 < m) {T : ℝ} (R : Rich3 M m T c) (h : IsMPE M c s) :
    ∃ ω : Om V, Rel M.f (M.f m) T c.active (Nbr M.G c) c.res ω ∧
      ω ∈ Set.Icc (bnd V 0) (bnd V (max 1 T)) ∧
      ∀ P ⊆ c.active, ∀ z ∈ c.active, ω.2.2 P z = payoff M s z c P := by
  classical
  have hh := N.heir
  have hs := h.feasible
  have hos := h.oneShot hh
  have hlow : ∀ c', Reach M c c' → c'.active.card < c.active.card → IsMPE M c' s :=
    fun c' hr _ => ⟨fun c'' hr'' => hs c'' (hr.trans hr''),
      (OneShot.isMPE hh N.poor.pos (hr.good hh R.good) (fun c'' hr'' => hs c'' (hr.trans hr''))
        fun c'' hr'' => hos c'' (hr.trans hr'')).opt⟩
  have b0 : ∀ z P, 0 ≤ payoff M s z c P ∧ payoff M s z c P ≤ T := by
    intro z P
    have u := E_le hh N.poor.pos R.good hs (φ := fun c' => c'.res z) (K := T) (fun c' hr' => by
      have := (hr'.good hh R.good).res_le_total z
      rwa [total_reach hr', R.tot] at this) c P Reach.refl
    have u' := E_le hh N.poor.pos R.good hs (φ := fun c' => 1 - c'.res z) (K := 1) (fun c' hr' => by
      have := (hr'.good hh R.good).res_nonneg z
      linarith) c P Reach.refl
    rw [E_one_sub hh N.poor.pos R.good hs (φ := fun c' => c'.res z) c P Reach.refl] at u'
    exact ⟨by unfold payoff; linarith, u⟩
  have T0 : 0 ≤ T := (b0 (Classical.choice (by
    obtain ⟨z, _⟩ := card_pos.1 (by rw [R.card]; norm_num : 0 < c.active.card); exact ⟨z⟩)) ∅).1.trans
      (b0 _ ∅).2
  let ω : Om V := (fun P i => match s c P i with
      | [] => fun _ => 0
      | a :: _ => if i ∈ c.active \ P then sh c i a else fun _ => 0,
    fun P i z => if i ∈ c.active \ P then pick M s (fun c' => c'.res z) c P i (s c P i) else 0,
    fun P z => payoff M s z c P)
  -- payoffs of the plans used
  have pk : ∀ P, ∀ i ∈ c.active \ P, ω.2.1 P i = fun z => pick M s (fun c' => c'.res z) c P i (s c P i) := by
    intro P i hi; funext z; simp only [ω, hi, ite_true]
  have cons : ∀ P, ∀ i ∈ c.active \ P, ∀ a l, s c P i = a :: l → ω.1 P i = sh c i a := by
    intro P i hi a l e; simp only [ω, e, hi, ite_true]
  have b1 : ∀ P i z, 0 ≤ ω.2.1 P i z ∧ ω.2.1 P i z ≤ T := by
    intro P i z
    by_cases hi : i ∈ c.active \ P
    · have hi' := mem_sdiff.1 hi
      have hv := hs c Reach.refl P i hi'.1 hi'.2
      rw [pk P i hi]
      simp only [pick]
      split_ifs with h1
      · exact b0 z _
      · constructor
        · have := exec_mono hh N.poor.pos R.good (F := fun _ => 0)
            (F' := fun c' => E M s (fun c'' => c''.res z) c' ∅) (N := c.active.card + 1)
            (fun c' hr' _ => by
              have u' := E_le hh N.poor.pos R.good hs (φ := fun c' => 1 - c'.res z) (K := 1)
                (fun c' hr' => by have := (hr'.good hh R.good).res_nonneg z; linarith) c' ∅ hr'
              rw [E_one_sub hh N.poor.pos R.good hs (φ := fun c' => c'.res z) c' ∅ hr'] at u'
              linarith) _ c Reach.refl hv (Nat.le_succ _) (Or.inr (Nat.lt_succ_self _))
          refine le_trans (le_of_eq ?_) this
          exact (exec_const hh (c₀ := c) (A := c.active) (N := c.active.card + 1)
            (fun _ _ _ _ => rfl) _ c Reach.refl (Subset.refl _) hv (Nat.le_succ _)
            (Or.inr (Nat.lt_succ_self _))).symm
        · refine exec_le hh N.poor.pos R.good (fun c' hr' => ?_) _ c Reach.refl hv
          refine E_le hh N.poor.pos R.good hs (fun c'' hr'' => ?_) c' ∅ hr'
          have := (hr''.good hh R.good).res_le_total z
          rwa [total_reach hr'', R.tot] at this
    · simp only [ω, hi, ite_false]; exact ⟨le_rfl, T0⟩
  have b2 : ∀ P i z, 0 ≤ ω.1 P i z ∧ ω.1 P i z ≤ 1 := by
    intro P i z
    by_cases hi : i ∈ c.active \ P
    · have hi' := mem_sdiff.1 hi
      have hv := hs c Reach.refl P i hi'.1 hi'.2
      cases e : s c P i with
      | nil => simp only [ω, e]; norm_num
      | cons a l =>
        rw [cons P i hi a l e]
        rw [e] at hv
        have := sh_mem R.good hv.1
        exact ⟨this.1 z, Shares.le_one this z⟩
    · cases e : s c P i with
      | nil => simp only [ω, e]; norm_num
      | cons a l => simp only [ω, e, hi, ite_false]; norm_num
  refine ⟨ω, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, fun P _ z _ => rfl⟩
  · intro z _
    show payoff M s z c c.active = _
    unfold payoff; rw [E_done (Finset.sdiff_self _)]
  · intro P hP z _
    have hne : c.active \ P ≠ ∅ := fun e => hP.2 (sdiff_eq_empty_iff_subset.1 e)
    have hcard : ((c.active \ P).card : ℝ) ≠ 0 := by
      exact_mod_cast (card_pos.2 (ne_empty_iff_nonempty.1 hne)).ne'
    show payoff M s z c P * _ = _
    unfold payoff
    rw [E_avg hh (fun i hi hiP => hs c Reach.refl P i hi hiP) hne, div_mul_cancel₀ _ hcard]
    exact sum_congr rfl fun i hi => by rw [pk P i hi]
  · intro P hP i hi
    have hi' := mem_sdiff.1 hi
    have hv := hs c Reach.refl P i hi'.1 hi'.2
    cases e : s c P i with
    | nil =>
      left; intro z _; rw [pk P i hi, e]
      exact pick_nil s (fun c' => c'.res z) c P i
    | cons a l =>
      right
      rw [e] at hv
      rw [cons P i hi a l e]
      refine ⟨sh_mem R.good hv.1, fun z hz => ?_⟩
      rw [pk P i hi, e, ← plan_value N hm R R.good hs Reach.refl hlow hi'.1 hv hz]
      simp only [pick, List.cons_ne_nil, ite_false]; rfl
  · intro P hP i hi
    have hi' := mem_sdiff.1 hi
    have := hos c Reach.refl P hP.1 i hi'.1 hi'.2 [] trivial
    rw [pick_nil] at this
    rw [pk P i hi]; exact this
  · intro P hP i hi x hx
    have hi' := mem_sdiff.1 hi
    have hv : ValidPlan M i c [ofSh c i x] := ⟨ofSh_valid R.good hi'.1 hx, N.all _ _ _, trivial⟩
    have := hos c Reach.refl P hP.1 i hi'.1 hi'.2 _ hv
    rw [pick_attack s c P i (List.cons_ne_nil _ _)] at this
    unfold attackValue at this
    rw [plan_value N hm R R.good hs Reach.refl hlow hi'.1 hv hi'.1, sh_ofSh R.good hi'.1 hx] at this
    rw [pk P i hi]; exact this
  · exact fun P i z => (b2 P i z).1
  · exact fun P i z => (b1 P i z).1
  · exact fun P z => (b0 z P).1
  · exact fun P i z => (b2 P i z).2.trans (le_max_left _ _)
  · exact fun P i z => (b1 P i z).2.trans (le_max_right _ _)
  · exact fun P z => (b0 z P).2.trans (le_max_right _ _)

end SR01
