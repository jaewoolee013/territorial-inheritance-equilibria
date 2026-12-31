/- SR04AE: four rulers, one of them (`j`) between the other three.  States after every attack. -/
import SR04Y

open Finset

namespace SR04

open SR01 SR03

variable {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c : Config V} {i j k m : V} {P W S : Finset V} {a : Attack V}
  {l : List (Attack V)} {K : Config V → Finset V → Set (V → ℝ)} {v A : V → ℝ} {J I Q R : ℝ}

/-- `j` borders `i`, `k` and `m`, which do not border each other. -/
structure Fan (M : Model V) (c : Config V) (j i k m : V) (J I Q R : ℝ) : Prop where
  ji : j ≠ i
  jk : j ≠ k
  jm : j ≠ m
  ik : i ≠ k
  im : i ≠ m
  km : k ≠ m
  act : c.active = {j, i, k, m}
  ni : Nbr M.G c j i
  nk : Nbr M.G c j k
  nm : Nbr M.G c j m
  oik : ¬ Nbr M.G c i k
  oim : ¬ Nbr M.G c i m
  okm : ¬ Nbr M.G c k m
  rj : c.res j = J
  ri : c.res i = I
  rk : c.res k = Q
  rm : c.res m = R

theorem Fan.swap (h : Fan M c j i k m J I Q R) : Fan M c j k i m J Q I R :=
  ⟨h.jk, h.ji, h.jm, h.ik.symm, h.km, h.im, by rw [h.act, insert_comm i k], h.nk, h.ni, h.nm, fun e => h.oik (SR01.Nbr.symm e), h.okm, h.oim,
    h.rj, h.rk, h.ri, h.rm⟩

theorem Fan.swap' (h : Fan M c j i k m J I Q R) : Fan M c j i m k J I R Q :=
  ⟨h.ji, h.jm, h.jk, h.im, h.ik, h.km.symm, by rw [h.act, pair_comm k m], h.ni, h.nm, h.nk, h.oim, h.oik, fun e => h.okm (SR01.Nbr.symm e),
    h.rj, h.ri, h.rm, h.rk⟩

theorem Fan.pos (hc : Good c) (h : Fan M c j i k m J I Q R) : 0 < J ∧ 0 < I ∧ 0 < Q ∧ 0 < R :=
  ⟨h.rj ▸ hc.pos j (by rw [h.act]; simp), h.ri ▸ hc.pos i (by rw [h.act]; simp), h.rk ▸ hc.pos k (by rw [h.act]; simp),
    h.rm ▸ hc.pos m (by rw [h.act]; simp)⟩

theorem Fan.targets (h : Fan M c j i k m J I Q R) (hv : a.Valid M.G c j) : a.targets ⊆ {i, k, m} := by
  intro t ht
  have h1 := hv.targets_active ht
  rw [h.act] at h1
  simp only [mem_insert, mem_singleton] at h1 ⊢
  rcases h1 with rfl | h1
  · exact absurd ht hv.not_mem
  · exact h1

/-! ### An outer ruler attacks -/

theorem Fan.leaf_targets (h : Fan M c j i k m J I Q R) (hv : a.Valid M.G c i) : a.targets = {j} ∧ a.stake j = I := by
  have sub : a.targets ⊆ {j} := by
    intro t ht
    have h1 := hv.targets_active ht
    rw [h.act] at h1
    simp only [mem_insert, mem_singleton] at h1 ⊢
    rcases h1 with rfl | rfl | rfl | rfl
    · rfl
    · exact absurd ht hv.not_mem
    · exact absurd (hv.nbr _ ht) h.oik
    · exact absurd (hv.nbr _ ht) h.oim
  have ht := (subset_singleton_iff.1 sub).resolve_left hv.nonempty.ne_empty
  have := hv.total
  rw [ht, sum_singleton, h.ri] at this
  exact ⟨ht, this⟩

theorem Fan.leaf_win (h : Fan M c j i k m J I Q R) (hv : a.Valid M.G c i) : Row M (after M c i a {j}) i k m (I + J) Q R := by
  obtain ⟨ht, hs⟩ := h.leaf_targets hv
  have hW : ({j} : Finset V) ⊆ a.targets := by rw [ht]
  have ne : ({j} : Finset V).Nonempty := singleton_nonempty j
  refine ⟨h.ik, h.im, h.km, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [active_win hv hW ne, h.act]
    ext w; simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | h1, h2⟩
      · exact absurd rfl h2
      · exact h1
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), h.ji.symm⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), h.jk.symm⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), h.jm.symm⟩
  · rw [nbr_win ne]; exact ⟨h.ik, j, k, by simp, by simp [h.jk.symm], h.nk⟩
  · rw [nbr_win ne]; exact ⟨h.im, j, m, by simp, by simp [h.jm.symm], h.nm⟩
  · rw [nbr_win ne]
    rintro ⟨-, u, w, h1, h2, h3⟩
    split_ifs at h1 h2 with e1 e2 e2
    · exact h.ik h1
    · exact h.ik h1
    · exact h.im h2
    · subst h1; subst h2; exact h.okm h3
  · simp [after, hs, h.rj]
  · simp [after, h.ik.symm, h.jk.symm, ht, h.rk]
  · simp [after, h.im.symm, h.jm.symm, ht, h.rm]

theorem Fan.leaf_lose (hh : HeirOK M) (h : Fan M c j i k m J I Q R) (hv : a.Valid M.G c i) : Row M (after M c i a ∅) j k m (J + I) Q R := by
  obtain ⟨ht, hs⟩ := h.leaf_targets hv
  have hr : M.heir c i a = j := by have := hh c i a hv.nonempty; rw [ht, mem_singleton] at this; exact this
  refine ⟨h.jk, h.jm, h.km, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [active_lose hh hv, h.act]
    ext w; simp only [mem_erase, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1, rfl | rfl | h2⟩
      · exact Or.inl rfl
      · exact absurd rfl h1
      · exact Or.inr h2
    · rintro (rfl | rfl | rfl)
      · exact ⟨h.ji, Or.inl rfl⟩
      · exact ⟨h.ik.symm, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨h.im.symm, Or.inr (Or.inr (Or.inr rfl))⟩
  · rw [nbr_lose, hr]; exact ⟨h.jk, j, k, by simp, by simp [h.ik.symm], h.nk⟩
  · rw [nbr_lose, hr]; exact ⟨h.jm, j, m, by simp, by simp [h.im.symm], h.nm⟩
  · rw [nbr_lose, hr]
    rintro ⟨-, u, w, h1, h2, h3⟩
    split_ifs at h1 h2 with e1 e2 e2
    · exact h.jk h1
    · exact h.jk h1
    · exact h.jm h2
    · subst h1; subst h2; exact h.okm h3
  · simp [after, h.ji, ht, hs, h.rj]
  · simp [after, h.ik.symm, h.jk.symm, ht, h.rk]
  · simp [after, h.im.symm, h.jm.symm, ht, h.rm]

theorem Fan.leaf_phi (h : Fan M c j i k m J I Q R) {K : Config V → Set (V → ℝ)} (hv : a.Valid M.G c i) (hA : A ∈ Phi M K i (a :: l) c) :
    ∃ v1 v0 : V → ℝ, v1 ∈ Phi M K i l (after M c i a {j}) ∧ v0 ∈ K (after M c i a ∅) ∧
      ∀ t, A t = win M.f I J * v1 t + (1 - win M.f I J) * v0 t := by
  obtain ⟨ht, hs⟩ := h.leaf_targets hv
  obtain ⟨v, h1, h2, h3⟩ := hA
  have pw : (a.targets).powerset = {∅, {j}} := by rw [ht]; ext w; simp [subset_singleton_iff]
  have ne : (∅ : Finset V) ≠ {j} := (singleton_nonempty j).ne_empty.symm
  have p1 : prob M c a {j} = win M.f I J := by simp [prob, ht, hs, h.rj]
  have p0 : prob M c a ∅ = 1 - win M.f I J := by simp [prob, ht, hs, h.rj]
  rw [ht] at h2
  exact ⟨v {j}, v ∅, h2, h1 ∅ (empty_subset _) (by rw [ht]; exact ne), fun t => by rw [h3 t, pw, sum_pair ne, p0, p1]; ring⟩

/-! ### The ruler in the middle attacks -/

theorem Fan.mid_one (h : Fan M c j i k m J I Q R) (hv : a.Valid M.G c j) (hi : i ∈ a.targets) :
    Row M (after M c j a {i}) j k m (stk a i + I) (Q + stk a k) (R + stk a m) := by
  have hW : ({i} : Finset V) ⊆ a.targets := singleton_subset_iff.2 hi
  have ne : ({i} : Finset V).Nonempty := singleton_nonempty i
  refine ⟨h.jk, h.jm, h.km, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [active_win hv hW ne, h.act]
    ext w; simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | h1, h2⟩
      · exact Or.inl rfl
      · exact absurd rfl h2
      · exact Or.inr h1
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inl rfl, h.ji⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), h.ik.symm⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), h.im.symm⟩
  · rw [nbr_win ne]; exact ⟨h.jk, j, k, by simp, by simp [h.ik.symm], h.nk⟩
  · rw [nbr_win ne]; exact ⟨h.jm, j, m, by simp, by simp [h.im.symm], h.nm⟩
  · rw [nbr_win ne]
    rintro ⟨-, u, w, h1, h2, h3⟩
    split_ifs at h1 h2 with e1 e2 e2
    · exact h.jk h1
    · exact h.jk h1
    · exact h.jm h2
    · subst h1; subst h2; exact h.okm h3
  · rw [res_att hW, sum_singleton, h.ri]
  · rw [res_other h.jk.symm (by simp [h.ik.symm]), h.rk]
  · rw [res_other h.jm.symm (by simp [h.im.symm]), h.rm]

theorem Fan.mid_two (h : Fan M c j i k m J I Q R) (hv : a.Valid M.G c j) (hi : i ∈ a.targets) (hk : k ∈ a.targets) :
    Duo (after M c j a {i, k}) j m (stk a i + I + (stk a k + Q)) (R + stk a m) := by
  have hW : ({i, k} : Finset V) ⊆ a.targets := insert_subset hi (singleton_subset_iff.2 hk)
  have ne : ({i, k} : Finset V).Nonempty := ⟨i, by simp⟩
  refine ⟨h.jm, ?_, ?_, ?_⟩
  · rw [active_win hv hW ne, h.act]
    ext w; simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, h2⟩
      · exact Or.inl rfl
      · exact absurd (Or.inl rfl) h2
      · exact absurd (Or.inr rfl) h2
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, by simp [h.ji, h.jk]⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by simp [h.im.symm, h.km.symm]⟩
  · rw [res_att hW, sum_pair h.ik, h.ri, h.rk]
  · rw [res_other h.jm.symm (by simp [h.im.symm, h.km.symm]), h.rm]

theorem Fan.mid_all (h : Fan M c j i k m J I Q R) (hv : a.Valid M.G c j) (hW : ({i, k, m} : Finset V) ⊆ a.targets) :
    (after M c j a {i, k, m}).active = {j} ∧ (after M c j a {i, k, m}).res j = J + I + Q + R := by
  have ne : ({i, k, m} : Finset V).Nonempty := ⟨i, by simp⟩
  constructor
  · rw [active_win hv hW ne, h.act]
    ext w; simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | h1, h2⟩
      · rfl
      · exact absurd h1 h2
    · rintro rfl; exact ⟨Or.inl rfl, by simp [h.ji, h.jk, h.jm]⟩
  · have := stk_sum hv (h.targets hv)
    rw [res_att hW]
    have ni : i ∉ ({k, m} : Finset V) := by simp [h.ik, h.im]
    rw [sum_insert ni, sum_pair h.km] at this ⊢
    rw [h.rj] at this
    rw [h.ri, h.rk, h.rm]; linarith

theorem Fan.mid_none (hh : HeirOK M) (h : Fan M c j i k m J I Q R) (hv : a.Valid M.G c j) (hr : M.heir c j a = i) :
    Row M (after M c j a ∅) i k m (I + stk a i) (Q + stk a k) (R + stk a m) := by
  refine ⟨h.ik, h.im, h.km, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [active_lose hh hv, h.act]
    ext w; simp only [mem_erase, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1, rfl | h2⟩
      · exact absurd rfl h1
      · exact h2
    · rintro (rfl | rfl | rfl)
      · exact ⟨h.ji.symm, Or.inr (Or.inl rfl)⟩
      · exact ⟨h.jk.symm, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨h.jm.symm, Or.inr (Or.inr (Or.inr rfl))⟩
  · rw [nbr_lose, hr]; exact ⟨h.ik, j, k, by simp, by simp [h.jk.symm], h.nk⟩
  · rw [nbr_lose, hr]; exact ⟨h.im, j, m, by simp, by simp [h.jm.symm], h.nm⟩
  · rw [nbr_lose, hr]
    rintro ⟨-, u, w, h1, h2, h3⟩
    split_ifs at h1 h2 with e1 e2 e2
    · exact h.ik h1
    · exact h.ik h1
    · exact h.im h2
    · subst h1; subst h2; exact h.okm h3
  · rw [res_other h.ji.symm (by simp), h.ri]
  · rw [res_other h.jk.symm (by simp), h.rk]
  · rw [res_other h.jm.symm (by simp), h.rm]

/-- Every division over the three neighbours can be chosen (fronts with stake zero are left out). -/
theorem Fan.plan (hM : Nice M) (h : Fan M c j i k m J I Q R) {zi zk zm : ℝ} (hi : 0 ≤ zi) (hk : 0 ≤ zk) (hm : 0 ≤ zm) (sum : zi + zk + zm = J)
    (hJ : 0 < J) : ∃ a : Attack V, ValidPlan M j c [a] ∧ stk a i = zi ∧ stk a k = zk ∧ stk a m = zm ∧ (0 < zi → 0 < zk → 0 < zm → a.targets = {i, k, m}) := by
  let z : V → ℝ := fun t => if t = i then zi else if t = k then zk else if t = m then zm else 0
  have ni : i ∉ ({k, m} : Finset V) := by simp [h.ik, h.im]
  have zi' : z i = zi := by simp [z]
  have zk' : z k = zk := by simp [z, h.ik.symm]
  have zm' : z m = zm := by simp [z, h.im.symm, h.km.symm]
  have z0 : ∀ t, 0 ≤ z t := by intro t; simp only [z]; split_ifs <;> first | assumption | exact le_rfl
  let a : Attack V := ⟨({i, k, m} : Finset V).filter fun t => 0 < z t, z⟩
  have st : ∀ t ∈ ({i, k, m} : Finset V), stk a t = z t := by
    intro t ht
    unfold stk
    by_cases e : 0 < z t
    · rw [ite_eq_left (mem_filter.2 ⟨ht, e⟩)]
    · have hn : t ∉ a.targets := fun e' => e (mem_filter.1 e').2
      rw [ite_eq_right hn]; exact le_antisymm (z0 t) (not_lt.1 e)
  have tot : ∑ t ∈ a.targets, a.stake t = J := by
    have : ∑ t ∈ ({i, k, m} : Finset V), z t = J := by rw [sum_insert ni, sum_pair h.km, zi', zk', zm']; linarith
    rw [← this]
    refine sum_subset (filter_subset _ _) fun t ht hn => ?_
    by_contra hne
    exact hn (mem_filter.2 ⟨ht, lt_of_le_of_ne (z0 t) (Ne.symm hne)⟩)
  refine ⟨a, ⟨⟨by rw [h.act]; simp, ?_, ?_, fun t ht => (mem_filter.1 ht).2, by rw [tot, h.rj]⟩, hM.all _ _ _, trivial⟩, ?_, ?_, ?_, ?_⟩
  · by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, sum_empty] at tot; exact hJ.ne tot
  · intro t ht
    have := (mem_filter.1 ht).1
    simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl | rfl
    · exact h.ni
    · exact h.nk
    · exact h.nm
  · rw [st i (by simp), zi']
  · rw [st k (by simp), zk']
  · rw [st m (by simp), zm']
  · intro h1 h2 h3
    refine filter_true_of_mem fun t ht => ?_
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · rw [zi']; exact h1
    · rw [zk']; exact h2
    · rw [zm']; exact h3

end SR04
