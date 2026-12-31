/- SR04X: three rulers in a row.  Payoffs of every plan, and the payoffs of every system when the ruler in the middle attacks and
the two others wait. -/
import SR04W

open Finset

namespace SR04

open SR01 SR03

variable {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c : Config V} {i j x y z b : V} {P W S : Finset V} {a : Attack V}
  {l : List (Attack V)} {K : Config V → Finset V → Set (V → ℝ)} {v A : V → ℝ} {X A' B : ℝ} {f : ℝ → ℝ}

/-- `x` stands between `y` and `z`; resources `X`, `Y`, `Z`. -/
structure Row (M : Model V) (c : Config V) (x y z : V) (X Y Z : ℝ) : Prop where
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z
  act : c.active = {x, y, z}
  ny : Nbr M.G c x y
  nz : Nbr M.G c x z
  no : ¬ Nbr M.G c y z
  rx : c.res x = X
  ry : c.res y = Y
  rz : c.res z = Z

theorem Row.symm {Y Z : ℝ} (h : Row M c x y z X Y Z) : Row M c x z y X Z Y :=
  ⟨h.xz, h.xy, h.yz.symm, by rw [h.act, pair_comm y z], h.nz, h.ny, fun e => h.no (SR01.Nbr.symm e), h.rx, h.rz, h.ry⟩

/-- Who holds the land between, seen from `y`, when the army `s` was sent to `y` and `X - s` to `z`. -/
noncomputable def VV (f : ℝ → ℝ) (X Y Z s : ℝ) : ℝ := win f (s + Y) (X - s + Z)

/-- Share of the total that the middle ruler gets with the division `s`, `X - s`. -/
noncomputable def GG (f : ℝ → ℝ) (X Y Z s : ℝ) : ℝ := win f s Y * VV f X Y Z s + win f (X - s) Z * (1 - VV f X Y Z s)

/-- Shares of the two outer rulers. -/
noncomputable def EY (f : ℝ → ℝ) (X Y Z s : ℝ) : ℝ := (1 - win f s Y) * VV f X Y Z s
noncomputable def EZ (f : ℝ → ℝ) (X Y Z s : ℝ) : ℝ := (1 - win f (X - s) Z) * (1 - VV f X Y Z s)

theorem Row.pos {Y Z : ℝ} (hc : Good c) (h : Row M c x y z X Y Z) : 0 < X ∧ 0 < Y ∧ 0 < Z :=
  ⟨h.rx ▸ hc.pos x (by rw [h.act]; simp), h.ry ▸ hc.pos y (by rw [h.act]; simp), h.rz ▸ hc.pos z (by rw [h.act]; simp)⟩

theorem Row.targets {Y Z : ℝ} (h : Row M c x y z X Y Z) (hv : a.Valid M.G c x) : a.targets ⊆ {y, z} := by
  intro k hk
  have h1 := hv.targets_active hk
  rw [h.act] at h1
  simp only [mem_insert, mem_singleton] at h1 ⊢
  rcases h1 with rfl | h1
  · exact absurd hk hv.not_mem
  · exact h1

theorem stk_sum (hv : a.Valid M.G c x) (hS : a.targets ⊆ S) : ∑ k ∈ S, stk a k = c.res x := by
  rw [← hv.total, ← sum_subset hS (fun k _ hk => by simp [stk, hk])]
  exact sum_congr rfl fun k hk => by simp [stk, hk]

theorem stk_nonneg (hv : a.Valid M.G c x) (k : V) : 0 ≤ stk a k := by
  unfold stk; split_ifs with h
  · exact (hv.pos k h).le
  · exact le_rfl

/-- Resources of a ruler that is neither the attacker nor beaten. -/
theorem res_other (hj : j ≠ x) (hW : j ∉ W) : (after M c x a W).res j = c.res j + stk a j := by
  simp only [after, hj, hW, ite_false, stk]
  split_ifs <;> simp

theorem res_att (hW : W ⊆ a.targets) : (after M c x a W).res x = ∑ k ∈ W, (stk a k + c.res k) := by
  simp only [after, ite_true]
  exact sum_congr rfl fun k hk => by simp [stk, hW hk]

set_option maxHeartbeats 1000000 in
/-- **Payoffs of a plan of the middle ruler.** -/
theorem row_mid (H : Sys M K) (hM : Nice M) (hc : Good c) {Y Z : ℝ} (h : Row M c x y z X Y Z) (hl : ValidPlan M x c (a :: l))
    (hA : A ∈ Phi M (fun c' => K c' ∅) x (a :: l) c) : 0 ≤ stk a y ∧ stk a y ≤ X ∧
    A x = (X + Y + Z) * GG M.f X Y Z (stk a y) ∧ A y = (X + Y + Z) * EY M.f X Y Z (stk a y) ∧
    A z = (X + Y + Z) * EZ M.f X Y Z (stk a y) := by
  have hv := hl.1
  have hS := h.targets hv
  obtain ⟨X0, Y0, Z0⟩ := h.pos hc
  have fp := hM.poor.pos
  have sy := stk_nonneg hv y
  have sz := stk_nonneg hv z
  have sum := stk_sum hv hS
  rw [sum_pair h.yz, h.rx] at sum
  set s := stk a y with hs
  have ez : stk a z = X - s := by linarith
  refine ⟨sy, by linarith, ?_⟩
  obtain ⟨v, h1, h2, h4, h3⟩ := phi_ext (l := l) hM.zero hS hA
  -- after a victory on some fronts and after a total defeat
  have good : ∀ W ⊆ a.targets, Good (after M c x a W) := fun W hW => hc.after hM.heir hv hW
  have yx := h.xy.symm
  have zx := h.xz.symm
  have actW : ∀ W ⊆ a.targets, W.Nonempty → (after M c x a W).active = ({x, y, z} : Finset V) \ W := fun W hW hne => by
    rw [active_win hv hW hne, h.act]
  have ws : ∀ {p q : ℝ}, 0 < p → 0 < q → win M.f q p = 1 - win M.f p q := fun hp hq => win_symm fp hp hq
  set V0 := VV M.f X Y Z s with hV0
  have eV : win M.f (s + Y) (X - s + Z) = V0 := rfl
  have eV' : win M.f (X - s + Z) (s + Y) = 1 - V0 := ws (by linarith) (by linarith)
  have T1 : s + Y + (X - s + Z) = X + Y + Z := by ring
  have T2 : X - s + Z + (s + Y) = X + Y + Z := by ring
  -- both fronts won
  have b2 : ({y, z} : Finset V) ⊆ a.targets → v {y, z} x = X + Y + Z ∧ v {y, z} y = 0 ∧ v {y, z} z = 0 := by
    intro hW
    have et : a.targets = {y, z} := Subset.antisymm hS hW
    have act : (after M c x a a.targets).active = {x} := by
      rw [actW _ subset_rfl hv.nonempty, et]
      ext w; simp only [mem_sdiff, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | h5, h6⟩
        · rfl
        · exact absurd h5 h6
      · rintro rfl; exact ⟨Or.inl rfl, by simp [h.xy, h.xz]⟩
    have := solo_plan act hl.2.2; subst this
    have e := H.solo act h2
    rw [et] at e
    refine ⟨?_, ?_, ?_⟩
    · rw [e, res_att hW, sum_pair h.yz, h.ry, h.rz, ez]; ring
    · rw [e]; simp [after, yx]
    · rw [e]; simp [after, zx]
  -- only the first front won
  have by1 : y ∈ a.targets → v {y} x = (X + Y + Z) * V0 ∧ v {y} y = 0 ∧ v {y} z = (X + Y + Z) * (1 - V0) := by
    intro hW
    have hW' : ({y} : Finset V) ⊆ a.targets := singleton_subset_iff.2 hW
    have D : Duo (after M c x a {y}) x z (s + Y) (X - s + Z) := by
      refine ⟨h.xz, ?_, ?_, ?_⟩
      · rw [actW _ hW' (singleton_nonempty _)]
        ext w; simp only [mem_sdiff, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, h6⟩
          · exact Or.inl rfl
          · exact absurd rfl h6
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, h.xy⟩
          · exact ⟨Or.inr (Or.inr rfl), h.yz.symm⟩
      · rw [res_att hW', sum_singleton, h.ry]
      · rw [res_other zx (by simp [h.yz.symm]), h.rz, ez]; ring
    have out : y ∉ (after M c x a {y}).active := by rw [D.act]; simp [yx, h.yz]
    have key : v {y} x = (s + Y + (X - s + Z)) * win M.f (s + Y) (X - s + Z) ∧ v {y} z = (s + Y + (X - s + Z)) * win M.f (X - s + Z) (s + Y) ∧
        v {y} y = 0 := by
      by_cases e : ({y} : Finset V) = a.targets
      · rw [← e] at h2
        have vp : ValidPlan M x (after M c x a {y}) l := by rw [e]; exact hl.2.2
        have := duo_any H hM (good _ hW') D vp h2
        exact ⟨this.1, this.2, phi_zero hM.heir l _ (fun c' _ _ w hw hz => H.zero hM.heir c' ∅ w hw hz)
          (fun _ w hw hz => H.zero hM.heir _ ∅ w hw hz) (good _ hW') vp _ h2 out⟩
      · have hk := h1 _ hW' e
        have := H.duo hM D hk
        exact ⟨this.1, this.2, H.zero hM.heir _ ∅ _ hk out⟩
    rw [T1, eV, eV'] at key
    exact ⟨key.1, key.2.2, key.2.1⟩
  -- only the second front won
  have bz1 : z ∈ a.targets → v {z} x = (X + Y + Z) * (1 - V0) ∧ v {z} y = (X + Y + Z) * V0 ∧ v {z} z = 0 := by
    intro hW
    have hW' : ({z} : Finset V) ⊆ a.targets := singleton_subset_iff.2 hW
    have D : Duo (after M c x a {z}) x y (X - s + Z) (s + Y) := by
      refine ⟨h.xy, ?_, ?_, ?_⟩
      · rw [actW _ hW' (singleton_nonempty _)]
        ext w; simp only [mem_sdiff, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, h6⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd rfl h6
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, h.xz⟩
          · exact ⟨Or.inr (Or.inl rfl), h.yz⟩
      · rw [res_att hW', sum_singleton, h.rz, ez]
      · rw [res_other yx (by simp [h.yz]), h.ry]; ring
    have out : z ∉ (after M c x a {z}).active := by rw [D.act]; simp [zx, h.yz.symm]
    have key : v {z} x = (X - s + Z + (s + Y)) * win M.f (X - s + Z) (s + Y) ∧ v {z} y = (X - s + Z + (s + Y)) * win M.f (s + Y) (X - s + Z) ∧
        v {z} z = 0 := by
      by_cases e : ({z} : Finset V) = a.targets
      · rw [← e] at h2
        have vp : ValidPlan M x (after M c x a {z}) l := by rw [e]; exact hl.2.2
        have := duo_any H hM (good _ hW') D vp h2
        exact ⟨this.1, this.2, phi_zero hM.heir l _ (fun c' _ _ w hw hz => H.zero hM.heir c' ∅ w hw hz)
          (fun _ w hw hz => H.zero hM.heir _ ∅ w hw hz) (good _ hW') vp _ h2 out⟩
      · have hk := h1 _ hW' e
        have := H.duo hM D hk
        exact ⟨this.1, this.2, H.zero hM.heir _ ∅ _ hk out⟩
    rw [T2, eV, eV'] at key
    exact key
  -- total defeat
  have b0 : v ∅ x = 0 ∧ v ∅ y = (X + Y + Z) * V0 ∧ v ∅ z = (X + Y + Z) * (1 - V0) := by
    have hk := h1 ∅ (empty_subset _) hv.nonempty.ne_empty.symm
    have D : Duo (after M c x a ∅) y z (s + Y) (X - s + Z) := by
      refine ⟨h.yz, ?_, ?_, ?_⟩
      · rw [active_lose hM.heir hv, h.act]
        ext w; simp only [mem_erase, mem_insert, mem_singleton]
        constructor
        · rintro ⟨h5, rfl | h6⟩
          · exact absurd rfl h5
          · exact h6
        · rintro (rfl | rfl)
          · exact ⟨yx, Or.inr (Or.inl rfl)⟩
          · exact ⟨zx, Or.inr (Or.inr rfl)⟩
      · rw [res_other yx (by simp), h.ry]; ring
      · rw [res_other zx (by simp), h.rz, ez]; ring
    have := H.duo hM D hk
    rw [T1, eV, eV'] at this
    exact ⟨H.zero hM.heir _ ∅ _ hk (by rw [D.act]; simp [h.xy, h.xz]), this.1, this.2⟩
  have py : pw M c a y = win M.f s Y := by rw [pw, h.ry]
  have pz' : pw M c a z = win M.f (X - s) Z := by rw [pw, ez, h.rz]
  have wz0 : y ∉ a.targets → win M.f s Y = 0 := fun e => by rw [hs, stk, ite_eq_right e]; simp [win, hM.zero]
  have wz1 : z ∉ a.targets → win M.f (X - s) Z = 0 := fun e => by rw [← ez, stk, ite_eq_right e]; simp [win, hM.zero]
  have tot : ∀ j, A j = (1 - win M.f s Y) * (1 - win M.f (X - s) Z) * v ∅ j + win M.f s Y * (1 - win M.f (X - s) Z) * v {y} j +
      (1 - win M.f s Y) * win M.f (X - s) Z * v {z} j + win M.f s Y * win M.f (X - s) Z * v {y, z} j := fun j => by
    rw [h3 j, pz_two _ _ h.yz, py, pz']
  unfold GG EY EZ
  rw [← hV0, tot x, tot y, tot z, b0.1, b0.2.1, b0.2.2]
  by_cases hy : y ∈ a.targets <;> by_cases hz : z ∈ a.targets
  · obtain ⟨u1, u2, u3⟩ := b2 (insert_subset hy (singleton_subset_iff.2 hz))
    obtain ⟨u4, u5, u6⟩ := by1 hy
    obtain ⟨u7, u8, u9⟩ := bz1 hz
    rw [u1, u2, u3, u4, u5, u6, u7, u8, u9]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  · obtain ⟨u4, u5, u6⟩ := by1 hy
    rw [u4, u5, u6, wz1 hz]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  · obtain ⟨u7, u8, u9⟩ := bz1 hz
    rw [u7, u8, u9, wz0 hy]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  · exfalso
    obtain ⟨k, hk⟩ := hv.nonempty
    have := hS hk
    rw [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl
    · exact hy hk
    · exact hz hk

/-- Every division of the army can be chosen. -/
theorem row_plan (hM : Nice M) (hc : Good c) {Y Z s : ℝ} (h : Row M c x y z X Y Z) (s0 : 0 ≤ s) (s1 : s ≤ X) :
    ∃ a : Attack V, ValidPlan M x c [a] ∧ stk a y = s := by
  obtain ⟨X0, -, -⟩ := h.pos hc
  have ax : x ∈ c.active := by rw [h.act]; simp
  have zy := h.yz.symm
  rcases s0.eq_or_lt with rfl | s0
  · exact ⟨allIn c x z, allIn_valid hM hc h.nz, by simp [stk, allIn, h.yz]⟩
  rcases s1.eq_or_lt with rfl | s1
  · exact ⟨allIn c x y, allIn_valid hM hc h.ny, by simp [stk, allIn, h.rx]⟩
  refine ⟨⟨{y, z}, fun k => if k = y then s else X - s⟩, ⟨⟨ax, by simp, ?_, ?_, ?_⟩, hM.all _ _ _, trivial⟩, by simp [stk]⟩
  · intro k hk
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact h.ny
    · exact h.nz
  · intro k _
    show 0 < if k = y then s else X - s
    split_ifs
    · exact s0
    · linarith
  · show ∑ k ∈ ({y, z} : Finset V), (if k = y then s else X - s) = c.res x
    rw [sum_pair h.yz, h.rx]; simp [zy]

/-- Payoff of an outer ruler who attacks. -/
theorem row_end (H : Sys M K) (hM : Nice M) (hc : Good c) {Y Z : ℝ} (h : Row M c x y z X Y Z) (hl : ValidPlan M y c (a :: l))
    (hA : A ∈ Phi M (fun c' => K c' ∅) y (a :: l) c) : A y = (X + Y + Z) * (win M.f Y X * win M.f (Y + X) Z) := by
  have hv := hl.1
  obtain ⟨X0, Y0, Z0⟩ := h.pos hc
  have ht : a.targets = {x} := by
    have sub : a.targets ⊆ {x} := by
      intro k hk
      have h1 := hv.targets_active hk
      rw [h.act] at h1
      simp only [mem_insert, mem_singleton] at h1 ⊢
      rcases h1 with rfl | rfl | rfl
      · rfl
      · exact absurd hk hv.not_mem
      · exact absurd (hv.nbr _ hk) h.no
    exact (subset_singleton_iff.1 sub).resolve_left hv.nonempty.ne_empty
  have hs : a.stake x = Y := by have := hv.total; rw [ht, sum_singleton, h.ry] at this; exact this
  obtain ⟨v, h1, h2, h3⟩ := hA
  have pw : (a.targets).powerset = {∅, {x}} := by rw [ht]; ext w; simp [subset_singleton_iff]
  have ne : (∅ : Finset V) ≠ {x} := (singleton_nonempty x).ne_empty.symm
  have p1 : prob M c a {x} = win M.f Y X := by simp [prob, ht, hs, h.rx]
  have D : Duo (after M c y a a.targets) y z (Y + X) Z := by
    refine ⟨h.yz, ?_, ?_, ?_⟩
    · rw [active_win hv subset_rfl hv.nonempty, ht, h.act]
      ext w; simp only [mem_sdiff, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, h6⟩
        · exact absurd rfl h6
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), h.xy.symm⟩
        · exact ⟨Or.inr (Or.inr rfl), h.xz.symm⟩
    · simp [after, ht, hs, h.rx]
    · simp [after, ht, h.yz.symm, h.xz.symm, h.rz]
  have w1 := (duo_any H hM (hc.after hM.heir hv subset_rfl) D hl.2.2 h2).1
  have w0 : v ∅ y = 0 := by
    have hk := h1 ∅ (empty_subset _) hv.nonempty.ne_empty.symm
    refine H.zero hM.heir _ ∅ _ hk ?_
    rw [active_lose hM.heir hv]; simp
  rw [h3 y, pw, sum_pair ne, w0, p1, ← ht, w1]; ring

end SR04
