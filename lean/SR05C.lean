/- SR05C: all payoffs together are all resources, with memory too; the payoff of a ruler with three neighbours for every plan. -/
import SR05B
import SR04BB
import SR04BE

open Finset

namespace SR05

open SR03 SR04
open SR01 hiding stk

variable {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c c₀ : Config V} {i j k m : V} {P : Finset V}
  {l : List (Attack V)} {a : Attack V} {K : Config V → Finset V → Set (V → ℝ)} {v w A : V → ℝ} {γ : ℝ}

/-! ### The payoffs of all rulers together -/

/-- Every payoff vector adds up to all resources. -/
def Full (K : Config V → Finset V → Set (V → ℝ)) : Prop := ∀ c P v, v ∈ K c P → ∑ j, v j = total c

theorem execH_const (k : ℝ) : ∀ (l : List (Attack V)) (c : Config V), execH M i l c (fun _ => k) = k
  | [], _ => rfl
  | a :: l, c => by
      simp only [execH]
      have : ∀ W ∈ a.targets.powerset, prob M c a W * (if W = a.targets then execH M i l (after M c i a W) (fun _ => k) else k) = prob M c a W * k := by
        intro W _; split_ifs with h
        · rw [execH_const k l]
        · rfl
      rw [sum_congr rfl this, ← sum_mul, prob_sum, one_mul]

omit [Fintype V] in
theorem execH_sum {ι : Type} (S : Finset ι) : ∀ (l : List (Attack V)) (c : Config V) (F : ι → List (Finset V) → ℝ),
    ∑ j ∈ S, execH M i l c (F j) = execH M i l c (fun ω => ∑ j ∈ S, F j ω)
  | [], _, _ => rfl
  | a :: l, c, F => by
      simp only [execH]
      rw [sum_comm]
      refine sum_congr rfl fun W _ => ?_
      rw [← mul_sum]
      congr 1
      split_ifs with h
      · exact execH_sum S l _ fun j ω => F j (W :: ω)
      · rfl

theorem EH_total (hh : HeirOK M) : ∀ c P, ∀ σ : HProfile V, FeasH M (c, P) σ → ∑ j, EH M (fun c => c.res j) c P σ = total c := by
  refine state_ind fun c P ih1 ih2 σ hσ => ?_
  by_cases hd : c.active \ P = ∅
  · exact sum_congr rfl fun j _ => EH_done hd
  have hv : ∀ i ∈ c.active, i ∉ P → ValidPlan M i c (σ [] i) := fun i hi hiP => hσ [] trivial i hi hiP
  have hcard : ((c.active \ P).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 (ne_empty_iff_nonempty.1 hd)).ne'
  simp only [fun j => EH_avg (φ := fun c => c.res j) hh hv hd]
  rw [← sum_div, sum_comm, div_eq_iff hcard]
  have key : ∀ i ∈ c.active \ P, ∑ j, pickH M (fun c => c.res j) c P i (σ [] i) (fun ω => shift ⟨i, σ [] i, ω⟩ σ) = total c := by
    intro i hi
    obtain ⟨hi, hiP⟩ := mem_sdiff.1 hi
    have hl := hv i hi hiP
    by_cases e : σ [] i = []
    · simp only [pickH, e, ite_true]
      have ho : OkE M (c, P) ⟨i, [], []⟩ := ⟨hi, hiP, trivial, rfl⟩
      have := hσ.shift ho
      rw [nxt_peace] at this
      exact ih2 i hi hiP _ this
    · simp only [pickH, e, ite_false]
      rw [execH_sum]
      rw [execH_congr (F' := fun _ => total c) _ _ fun ω ho => ?_]
      · exact execH_const _ _ _
      · have hk : OkE M (c, P) ⟨i, σ [] i, ω⟩ := ⟨hi, hiP, hl, ho⟩
        have hs := hσ.shift hk
        rw [nxt_war _ _ e] at hs
        rw [ih1 _ ((run_card hh _ ω c hl ho).2 e) ∅ _ hs]
        exact total_reach (run_reach _ ω c hl ho)
  rw [sum_congr rfl key, sum_const, nsmul_eq_mul, mul_comm]

theorem KH_full (hh : HeirOK M) {z : Config V × Finset V} {σ : HProfile V} (H : IsSPE M z σ) : Full (KH M z σ) := by
  rintro c P v ⟨h, hL, hc, hv⟩
  rw [sum_congr rfl fun j _ => hv j]
  refine EH_total hh c P _ fun g hg i hi hiP => ?_
  have := H.feasible (h ++ g) ((legal_append _ _ _).2 ⟨hL, by rw [hc]; exact hg⟩) i
  rw [cur_append, hc] at this
  exact this hi hiP

theorem KM_full (hh : HeirOK M) {σ : Mix.MProfile V} (h0 : Good c₀) (H : Mix.IsMixMPE M c₀ σ) : Full (KM M c₀ σ) := fun c P v hv => by
  rw [(mix_one hh h0 H).sum c P v hv]
  exact (total_reach hv.1).symm

/-! ### Three rulers -/

theorem sum_active (hh : HeirOK M) (H : Sys M K) (F : Full K) (hv : v ∈ K c P) : ∑ j ∈ c.active, v j = total c := by
  rw [← F c P v hv]
  exact sum_subset (subset_univ _) fun j _ hj => H.zero hh _ _ _ hv hj

theorem row_sum {x y z : V} {X Y Z : ℝ} (hh : HeirOK M) (H : Sys M K) (F : Full K) (h : Row M c x y z X Y Z) (hv : v ∈ K c P) : v x + v y + v z = total c := by
  rw [← sum_active hh H F hv, h.act, sum_insert (by simp [h.xy, h.xz]), sum_pair h.yz]; ring

/-- What an outer ruler with `B` keeps at least when the other outer ruler has `Z`. -/
noncomputable def low (γ B Z u : ℝ) : ℝ := (1 - Z ^ γ * Ph γ Z) / 2 * (B ^ γ * (Ph γ (B / u) * Ph γ u + Ph γ B))

theorem win_ph' (h0 : 0 < γ) {Z : ℝ} (hZ : 0 < Z) (h1 : Z < 1) : win (tullock γ) (1 - Z) Z = 1 - Z ^ γ * Ph γ Z := by
  rw [win_flip γ (by linarith) hZ, win_ph hZ.le]

theorem mid_low {x y z : V} {X Y Z : ℝ} (h0 : 0 < γ) (h1 : γ < 1) (H : Sys M K) (F : Full K) (hM : Nice M) (hf : M.f = tullock γ)
    (h : Row M c x y z X Y Z) (hT : X + Y + Z = 1) (ht : total c = 1) (hv : v ∈ K c ∅) :
    ∃ u ∈ Set.Icc Y 1, ∃ u' ∈ Set.Icc Z 1, low γ Y Z u + low γ Z Y u' ≤ 1 - v x := by
  have hc := H.good _ _ _ hv
  obtain ⟨X0, Y0, Z0⟩ := h.pos hc
  obtain ⟨u, hu, b1⟩ := leaf_ph h0 h1 H hM hf h hT hv
  obtain ⟨u', hu', b2⟩ := leaf_ph h0 h1 H hM hf h.symm (by linarith) hv
  refine ⟨u, hu, u', hu', ?_⟩
  have s := row_sum hM.heir H F h hv
  rw [win_ph' h0 Z0 (by linarith)] at b1; rw [win_ph' h0 Y0 (by linarith)] at b2
  unfold low; linarith

/-! ### Four rulers, one of them in the middle -/

/-- The payoff of the middle ruler, for every plan. -/
theorem fanG {i j k m : V} {J I Q S : ℝ} (H : Sys M K) (hM : Nice M) (hc : Good c) (hT : total c = 1) (h : Fan M c j i k m J I Q S)
    (hl : ValidPlan M j c (a :: l)) (hA : A ∈ Phi M (fun c' => K c' ∅) j (a :: l) c) :
    ∃ w1 w2 w3 : ℝ, (i ∈ a.targets → After1 M K c j a l i w1) ∧ (k ∈ a.targets → After1 M K c j a l k w2) ∧
      (m ∈ a.targets → After1 M K c j a l m w3) ∧
      A j = G3 (win M.f (stk a i) I) (win M.f (stk a k) Q) (win M.f (stk a m) S) w1 w2 w3 (win M.f (1 - (S + stk a m)) (S + stk a m))
        (win M.f (1 - (Q + stk a k)) (Q + stk a k)) (win M.f (1 - (I + stk a i)) (I + stk a i)) := by
  have hv := hl.1
  obtain ⟨v, h1, h2, h3, h4⟩ := phi_ext (l := l) hM.zero (h.targets hv) hA
  have v0 : v ∅ j = 0 :=
    H.zero hM.heir _ ∅ _ (h1 ∅ (empty_subset _) hv.nonempty.ne_empty.symm) (by rw [active_lose hM.heir hv]; simp)
  have t1 : J + I + Q + S = 1 := by rw [← hT]; exact (h.sumR hc).symm
  have sum := stk_sum hv (h.targets hv)
  have ni : i ∉ ({k, m} : Finset V) := by simp [h.ik, h.im]
  rw [sum_insert ni, sum_pair h.km, h.rj] at sum
  have one : ∀ t ∈ a.targets, After1 M K c j a l t (v {t} j) := by
    intro t ht
    by_cases e : a.targets = {t}
    · refine Or.inr ⟨e, v {t}, ?_, rfl⟩
      rw [← e]; exact h2
    · exact Or.inl ⟨e, v {t}, h1 _ (singleton_subset_iff.2 ht) (Ne.symm e), rfl⟩
  have tot := h4 j
  rw [pz_three _ _ h.ik h.im h.km, v0] at tot
  simp only [pw, h.ri, h.rk, h.rm] at tot
  have w7 : win M.f (stk a i) I * win M.f (stk a k) Q * win M.f (stk a m) S * v {i, k, m} j =
      win M.f (stk a i) I * win M.f (stk a k) Q * win M.f (stk a m) S := by
    by_cases hi : i ∈ a.targets
    · by_cases hk : k ∈ a.targets
      · by_cases hm : m ∈ a.targets
        · have hW : ({i, k, m} : Finset V) ⊆ a.targets := insert_subset hi (insert_subset hk (singleton_subset_iff.2 hm))
          have et : a.targets = {i, k, m} := Subset.antisymm (h.targets hv) hW
          obtain ⟨r1, r2⟩ := h.mid_all hv hW
          rw [← et] at r1 r2
          have := solo_plan r1 hl.2.2; subst this
          have e := H.solo r1 h2
          rw [← et, e, r2, t1, mul_one]
        · rw [win_zero hM hm]; ring
      · rw [win_zero hM hk]; ring
    · rw [win_zero hM hi]; ring
  have duo : ∀ {x y z : V} {X Y RX RY : ℝ}, x ≠ y → (x ∈ a.targets → y ∈ a.targets → Duo (after M c j a {x, y}) j z X Y) → X + Y = 1 →
      win M.f (stk a x) RX * win M.f (stk a y) RY * v {x, y} j = win M.f (stk a x) RX * win M.f (stk a y) RY * win M.f X Y := by
    intro x y z X Y RX RY _ D e
    by_cases hx : x ∈ a.targets
    · by_cases hy : y ∈ a.targets
      · have hW : ({x, y} : Finset V) ⊆ a.targets := insert_subset hx (singleton_subset_iff.2 hy)
        have D := D hx hy
        by_cases ne : ({x, y} : Finset V) = a.targets
        · have g := hc.after hM.heir hv hW
          have hl2 : ValidPlan M j (after M c j a {x, y}) l := by rw [ne]; exact hl.2.2
          have h2' : v {x, y} ∈ Phi M (fun c' => K c' ∅) j l (after M c j a {x, y}) := by rw [ne]; exact h2
          have := (duo_any H hM g D hl2 h2').1
          rw [this, e, one_mul]
        · have := (H.duo hM D (h1 _ hW ne)).1
          rw [this, e, one_mul]
      · rw [win_zero hM hy]; ring
    · rw [win_zero hM hx]; ring
  have e1 := duo (z := m) (X := 1 - (S + stk a m)) (Y := S + stk a m) (RX := I) (RY := Q) h.ik (fun hi hk => (h.mid_two hv hi hk).cong (by linarith) rfl) (by ring)
  have e2 := duo (z := k) (X := 1 - (Q + stk a k)) (Y := Q + stk a k) (RX := I) (RY := S) h.im (fun hi hm => (h.swap'.mid_two hv hi hm).cong (by linarith) rfl) (by ring)
  have e3 := duo (z := i) (X := 1 - (I + stk a i)) (Y := I + stk a i) (RX := Q) (RY := S) h.km (fun hk hm => (h.swap.swap'.mid_two hv hk hm).cong (by linarith) rfl) (by ring)
  refine ⟨v {i} j, v {k} j, v {m} j, one i, one k, one m, ?_⟩
  unfold G3; rw [tot]
  linear_combination w7 + (1 - win M.f (stk a m) S) * e1 + (1 - win M.f (stk a k) Q) * e2 + (1 - win M.f (stk a i) I) * e3

end SR05
