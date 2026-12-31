/- SR04BA: three rulers in a row, all resources one.  The middle ruler always attacks and one outer ruler attacks when only the middle ruler
is left to be asked; the other outer ruler may do either.  Payoffs of every system. -/
import SR04AI

open Finset

namespace SR04

open SR01 SR03

variable {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c : Config V} {x y z : V} {a : Attack V} {P : Finset V}
  {l : List (Attack V)} {K : Config V → Finset V → Set (V → ℝ)} {v w A D : V → ℝ} {C : Set (V → ℝ)} {X Y Z Em Ep Eq b : ℝ} {f : ℝ → ℝ}

/-- Shares when the outer ruler with `Y` attacks the middle ruler with `X`: his own, the middle ruler's, the other outer ruler's. -/
noncomputable def ae (f : ℝ → ℝ) (X Y Z : ℝ) : ℝ := win f Y X * win f (Y + X) Z
noncomputable def am (f : ℝ → ℝ) (X Y Z : ℝ) : ℝ := (1 - win f Y X) * win f (X + Y) Z
noncomputable def ah (f : ℝ → ℝ) (X Y Z : ℝ) : ℝ := win f Z (X + Y)

theorem row_end3 (H : Sys M K) (hM : Nice M) (hc : Good c) (h : Row M c x y z X Y Z) (hT : X + Y + Z = 1) (hl : ValidPlan M y c (a :: l))
    (hA : A ∈ Phi M (fun c' => K c' ∅) y (a :: l) c) : A x = am M.f X Y Z ∧ A y = ae M.f X Y Z ∧ A z = ah M.f X Y Z := by
  have ey := row_end H hM hc h hl hA
  rw [hT, one_mul] at ey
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
  have p0 : prob M c a ∅ = 1 - win M.f Y X := by simp [prob, ht, hs, h.rx]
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
  have g1 := hc.after hM.heir hv (Subset.refl a.targets)
  have w1 := duo_any H hM g1 D hl.2.2 h2
  have wx : v a.targets x = 0 := H.phi_zero hM g1 hl.2.2 h2 (by rw [D.act]; simp [h.xy, h.xz])
  have hk := h1 ∅ (empty_subset _) hv.nonempty.ne_empty.symm
  have D0 : Duo (after M c y a ∅) x z (X + Y) Z := by
    refine ⟨h.xz, ?_, ?_, ?_⟩
    · rw [active_lose hM.heir hv, h.act]
      ext w; simp only [mem_erase, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h5, rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact absurd rfl h5
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨h.xy, Or.inl rfl⟩
        · exact ⟨h.yz.symm, Or.inr (Or.inr rfl)⟩
    · simp [after, h.xy, ht, hs, h.rx]
    · simp [after, ht, h.yz.symm, h.xz.symm, h.rz]
  have w0 := H.duo hM D0 hk
  have e1 : Y + X + Z = 1 := by linarith
  rw [e1, one_mul, one_mul] at w1
  rw [hT, one_mul, one_mul] at w0
  refine ⟨?_, ey, ?_⟩
  · rw [h3 x, pw, sum_pair ne, p0, p1, ← ht, wx, w0.1, am]; ring
  · rw [h3 z, pw, sum_pair ne, p0, p1, ← ht, w1.2, w0.2, ah, add_comm Y X]; ring

/-- An end of the row who can attack can do so with all he has. -/
theorem end_plan (hM : Nice M) (hc : Good c) (h : Row M c x y z X Y Z) : ∃ a, ValidPlan M y c [a] :=
  ⟨_, allIn_valid hM hc (SR01.Nbr.symm h.ny)⟩

/-- A vector with the shares `p`, `q`, `r` of the three rulers. -/
def Is (x y z : V) (v : V → ℝ) (p q r : ℝ) : Prop := v x = p ∧ v y = q ∧ v z = r

/-- Every coordinate of an answer lies above every common lower bound of waiting and attacking. -/
theorem Ask.lower {r t : V} (h : Ask M (fun c' => K c' ∅) C r c D) (hw : ∀ w ∈ C, b ≤ w t) (hA : ∀ a l, ValidPlan M r c (a :: l) →
    ∀ A ∈ Phi M (fun c' => K c' ∅) r (a :: l) c, b ≤ A t) : b ≤ D t := by
  obtain ⟨A, a1, a2, a3, a4, a5⟩ := h
  refine a5 t b fun l hl e => ?_
  rcases l with _ | ⟨a, l⟩
  · exact hw _ ((a1 [] trivial).1 rfl)
  · exact hA a l hl _ ((att_iff.1 (a1 _ hl)).resolve_left (by simp)).2

/-- What the asked ruler gets is at least what waiting and what any attack brings. -/
theorem Ask.ge {r : V} (h : Ask M (fun c' => K c' ∅) C r c D) : (∃ w ∈ C, w r ≤ D r) ∧
    ∀ a l, ValidPlan M r c (a :: l) → ∃ A ∈ Phi M (fun c' => K c' ∅) r (a :: l) c, A r ≤ D r := by
  obtain ⟨A, a1, a2, a3, a4, a5⟩ := h
  exact ⟨⟨_, (a1 [] trivial).1 rfl, a2 _ trivial⟩, fun a l hl => ⟨_, ((att_iff.1 (a1 _ hl)).resolve_left (by simp)).2, a2 _ hl⟩⟩

/-- The three-ruler states in question: `Em`, `Ep`, `Eq` are the shares after the attack of the middle ruler. -/
structure Rd (f : ℝ → ℝ) (X Y Z Em Ep Eq : ℝ) : Prop where
  T : X + Y + Z = 1
  ex : ∃ s, Bst f X Y Z s
  b : ∀ s, Bst f X Y Z s → GG f X Y Z s = Em ∧ EY f X Y Z s = Ep ∧ EZ f X Y Z s = Eq
  m0 : X < Em
  m1 : am f X Y Z < Em
  m2 : am f X Z Y < Em
  q : Eq < ae f X Z Y
  p1 : 2 * ae f X Y Z < Ep + ah f X Z Y
  p2 : Ep ≤ ah f X Z Y

section
variable (H : Sys M K) (hM : Nice M) (hc : Good c) (h : Row M c x y z X Y Z) (R : Rd M.f X Y Z Em Ep Eq)
include H hM hc h R

theorem Rd.post : ∀ P, x ∈ P → ∀ w ∈ K c P, w x < Em := by
  intro P hP w hw
  have hT' : X + Z + Y = 1 := by linarith [R.T]
  have := H.bound (c := c) (t := x) (R := {x}) (b := max X (max (am M.f X Y Z) (am M.f X Z Y))) (by rw [h.rx]; exact le_max_left _ _) (by
    intro r hr hr' A hA
    obtain ⟨⟨a, l, hl, hA⟩, -⟩ := hA
    rw [h.act] at hr
    simp only [mem_insert, mem_singleton] at hr hr'
    rcases hr with rfl | rfl | rfl
    · exact absurd rfl hr'
    · rw [(row_end3 H hM hc h R.T hl hA).1]; exact (le_max_left _ _).trans (le_max_right _ _)
    · rw [(row_end3 H hM hc h.symm hT' hl hA).1]; exact (le_max_right _ _).trans (le_max_right _ _)) P (by simpa using hP) w hw
  exact this.trans_lt (max_lt R.m0 (max_lt R.m1 R.m2))

theorem Rd.askx (_ : x ∉ P) (hD : Ask M (fun c' => K c' ∅) (K c (insert x P)) x c D) : Is x y z D Em Ep Eq := by
  obtain ⟨s0, hs0⟩ := R.ex
  have up : ∀ a l, ValidPlan M x c (a :: l) → ∀ A ∈ Phi M (fun c' => K c' ∅) x (a :: l) c, A x ≤ Em := fun a l hl A hA => by
    obtain ⟨r1, r2, r3, -⟩ := row_mid H hM hc h hl hA
    rw [r3, R.T, one_mul, ← (R.b s0 hs0).1]; exact hs0.2.2 _ r1 r2
  obtain ⟨b1, -, b3, b4, b5⟩ := Ask.attack hD (t := Em) (fun w hw => R.post H hM hc h _ (mem_insert_self _ _) w hw) (by
    obtain ⟨a, ha, hs⟩ := row_plan hM hc h hs0.1 hs0.2.1
    refine ⟨a, [], ha, fun A hA => ?_⟩
    rw [(row_mid H hM hc h ha hA).2.2.1, hs, R.T, one_mul, (R.b s0 hs0).1])
  have eq : D x = Em := by
    obtain ⟨a, l, hl, A, hA, e⟩ := b3
    exact le_antisymm (e ▸ up a l hl A hA) b1
  have bs : ∀ a l, ValidPlan M x c (a :: l) → ∀ A ∈ Phi M (fun c' => K c' ∅) x (a :: l) c, A x = D x → A y = Ep ∧ A z = Eq := by
    intro a l hl A hA e
    obtain ⟨r1, r2, r3, r4, r5⟩ := row_mid H hM hc h hl hA
    rw [R.T, one_mul] at r3 r4 r5
    have B : Bst M.f X Y Z (stk a y) := ⟨r1, r2, fun s' h1 h2 => by
      rw [← r3, e, eq, ← (R.b s0 hs0).1]; exact hs0.2.2 _ h1 h2⟩
    exact ⟨r4.trans (R.b _ B).2.1, r5.trans (R.b _ B).2.2⟩
  exact ⟨eq, le_antisymm (b4 _ _ fun a l hl A hA e => (bs a l hl A hA e).1.le) (b5 _ _ fun a l hl A hA e => (bs a l hl A hA e).1.ge),
    le_antisymm (b4 _ _ fun a l hl A hA e => (bs a l hl A hA e).2.le) (b5 _ _ fun a l hl A hA e => (bs a l hl A hA e).2.ge)⟩

omit R in
theorem asky (hT : X + Y + Z = 1) (hD : Ask M (fun c' => K c' ∅) C y c D) : ae M.f X Y Z ≤ D y ∧
    ((∀ w ∈ C, w y < ae M.f X Y Z) → Is x y z D (am M.f X Y Z) (ae M.f X Y Z) (ah M.f X Y Z)) ∧
    ((∀ w ∈ C, ae M.f X Y Z < w y) → D ∈ C) := by
  obtain ⟨a, ha⟩ := end_plan hM hc h
  refine ⟨?_, fun hw => ?_, fun hw => Ask.wait hD fun a l hl A hA w hw' => by rw [(row_end3 H hM hc h hT hl hA).2.1]; exact hw w hw'⟩
  · obtain ⟨A, hA, e⟩ := (Ask.ge hD).2 a [] ha
    rwa [(row_end3 H hM hc h hT ha hA).2.1] at e
  · obtain ⟨-, -, -, b4, b5⟩ := Ask.attack hD hw ⟨a, [], ha, fun A hA => (row_end3 H hM hc h hT ha hA).2.1.ge⟩
    have g := fun a l hl A hA => row_end3 (a := a) (l := l) (A := A) H hM hc h hT hl hA
    exact ⟨le_antisymm (b4 _ _ fun a l hl A hA _ => (g a l hl A hA).1.le) (b5 _ _ fun a l hl A hA _ => (g a l hl A hA).1.ge),
      le_antisymm (b4 _ _ fun a l hl A hA _ => (g a l hl A hA).2.1.le) (b5 _ _ fun a l hl A hA _ => (g a l hl A hA).2.1.ge),
      le_antisymm (b4 _ _ fun a l hl A hA _ => (g a l hl A hA).2.2.le) (b5 _ _ fun a l hl A hA _ => (g a l hl A hA).2.2.ge)⟩

/-- Only the middle ruler is left. -/
theorem Rd.v1 (hw : w ∈ K c {y, z}) : Is x y z w Em Ep Eq := by
  have e : c.active \ {y, z} = {x} := by
    rw [h.act]; ext t; simp only [mem_sdiff, mem_insert, mem_singleton, not_or]
    constructor
    · rintro ⟨h1 | h1 | h1, h2, h3⟩
      · exact h1
      · exact absurd h1 h2
      · exact absurd h1 h3
    · rintro rfl; exact ⟨Or.inl rfl, h.xy, h.xz⟩
  obtain ⟨D, h1, h2⟩ := H.step c _ w hw (by rw [e]; simp)
  rw [e] at h1 h2
  have := R.askx H hM hc h (by simp [h.xy, h.xz]) (h2 x (mem_singleton_self _))
  simp only [card_singleton, Nat.cast_one, mul_one, sum_singleton] at h1
  exact ⟨by rw [h1]; exact this.1, by rw [h1]; exact this.2.1, by rw [h1]; exact this.2.2⟩

omit R in
/-- Two rulers, `x` and `y`, are left. -/
theorem two_left (hw : w ∈ K c {z}) : ∃ D : V → V → ℝ, (∀ j, 2 * w j = D x j + D y j) ∧
    Ask M (fun c' => K c' ∅) (K c {x, z}) x c (D x) ∧ Ask M (fun c' => K c' ∅) (K c {y, z}) y c (D y) := by
  have e : c.active \ {z} = {x, y} := by
    rw [h.act]; ext t; simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1 | h1 | h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr h1
      · exact absurd h1 h2
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, h.xz⟩
      · exact ⟨Or.inr (Or.inl rfl), h.yz⟩
  obtain ⟨D, h1, h2⟩ := H.step c _ w hw (by rw [e]; simp)
  rw [e] at h1 h2
  refine ⟨D, fun j => ?_, h2 x (by simp), h2 y (by simp)⟩
  have := h1 j
  rw [sum_pair h.xy, card_pair h.xy] at this
  push_cast at this; linarith

omit R in
theorem three_left (hw : w ∈ K c ∅) : ∃ D : V → V → ℝ, (∀ j, 3 * w j = D x j + D y j + D z j) ∧
    Ask M (fun c' => K c' ∅) (K c {x}) x c (D x) ∧ Ask M (fun c' => K c' ∅) (K c {y}) y c (D y) ∧ Ask M (fun c' => K c' ∅) (K c {z}) z c (D z) := by
  have nx : x ∉ ({y, z} : Finset V) := by simp [h.xy, h.xz]
  obtain ⟨D, h1, h2⟩ := H.step c _ w hw (by rw [h.act]; simp)
  rw [sdiff_empty, h.act] at h1 h2
  simp only [insert_empty_eq] at h2
  refine ⟨D, fun j => ?_, h2 x (by simp), h2 y (by simp), h2 z (by simp)⟩
  have := h1 j
  rw [sum_insert nx, sum_pair h.yz, card_insert_of_notMem nx, card_pair h.yz] at this
  push_cast at this; linarith

/-- `x` and `z` are left: `z` attacks. -/
theorem Rd.v2 (hw : w ∈ K c {y}) : Is x y z w ((Em + am M.f X Z Y) / 2) ((Ep + ah M.f X Z Y) / 2) ((Eq + ae M.f X Z Y) / 2) := by
  have hT' : X + Z + Y = 1 := by linarith [R.T]
  obtain ⟨D, d, d1, d2⟩ := two_left H hM hc h.symm hw
  have d1 : Is x y z (D x) Em Ep Eq := R.askx H hM hc h (P := {y}) (by simp [h.xy]) d1
  have d2 := (asky H hM hc h.symm hT' d2).2.1 (fun w hw => by
    rw [pair_comm] at hw
    rw [(R.v1 H hM hc h hw).2.2]; exact R.q)
  refine ⟨?_, ?_, ?_⟩
  · linarith [d x, d1.1, d2.1]
  · linarith [d y, d1.2.1, d2.2.2]
  · linarith [d z, d1.2.2, d2.2.1]

/-- The first outer ruler, asked first, waits. -/
theorem Rd.first (hD : Ask M (fun c' => K c' ∅) (K c {y}) y c D) :
    Is x y z D ((Em + am M.f X Z Y) / 2) ((Ep + ah M.f X Z Y) / 2) ((Eq + ae M.f X Z Y) / 2) :=
  R.v2 H hM hc h ((asky H hM hc h R.T hD).2.2 fun w hw => by rw [(R.v2 H hM hc h hw).2.1]; linarith [R.p1])

/-- The second outer ruler attacks when he is asked first. -/
theorem Rd.up (hq : ∀ w ∈ K c {z}, w z < ae M.f X Z Y) (hw : w ∈ K c ∅) :
    Is x y z w ((Em + am M.f X Z Y) / 2) ((Ep + ah M.f X Z Y) / 2) ((Eq + ae M.f X Z Y) / 2) := by
  have hT' : X + Z + Y = 1 := by linarith [R.T]
  obtain ⟨D, d, d1, d2, d3⟩ := three_left H hM hc h hw
  have d1 : Is x y z (D x) Em Ep Eq := R.askx H hM hc h (P := ∅) (by simp) (by simpa using d1)
  have d2 := R.first H hM hc h d2
  have d3 := (asky H hM hc h.symm hT' d3).2.1 hq
  refine ⟨?_, ?_, ?_⟩
  · linarith [d x, d1.1, d2.1, d3.1]
  · linarith [d y, d1.2.1, d2.2.1, d3.2.2]
  · linarith [d z, d1.2.2, d2.2.2, d3.2.1]

/-- **The first outer ruler would wait** also when only the middle ruler is left. -/
theorem Rd.U (hp : ae M.f X Y Z < Ep) (hw : w ∈ K c ∅) :
    Is x y z w ((Em + am M.f X Z Y) / 2) ((Ep + ah M.f X Z Y) / 2) ((Eq + ae M.f X Z Y) / 2) := by
  refine R.up H hM hc h (fun w hw => ?_) hw
  obtain ⟨D, d, d1, d2⟩ := two_left H hM hc h hw
  have d1 : Is x y z (D x) Em Ep Eq := R.askx H hM hc h (P := {z}) (by simp [h.xz]) d1
  have d2 := R.v1 H hM hc h ((asky H hM hc h R.T d2).2.2 fun w hw => by rw [(R.v1 H hM hc h hw).2.1]; exact hp)
  linarith [d z, d1.2.2, d2.2.2, R.q]

end

end SR04
