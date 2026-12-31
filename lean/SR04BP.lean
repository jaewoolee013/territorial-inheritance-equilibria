/- SR04BP: three rulers in a row, more cases: both outer rulers wait; the middle ruler is large and waits when he is asked last;
upper bounds that hold also when the first outer ruler mixes. -/
import SR04BF

open Finset

namespace SR04

open SR01 SR03

variable {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c : Config V} {x y z : V} {a : Attack V} {P : Finset V}
  {l : List (Attack V)} {K : Config V → Finset V → Set (V → ℝ)} {v w A D : V → ℝ} {C : Set (V → ℝ)} {X Y Z Em Ep Eq b : ℝ} {f : ℝ → ℝ}

/-- The shares after the attack of the middle ruler, and an attack by an outer ruler is worse for the middle ruler than his own. -/
structure Rc (f : ℝ → ℝ) (X Y Z Em Ep Eq : ℝ) : Prop where
  T : X + Y + Z = 1
  ex : ∃ s, Bst f X Y Z s
  b : ∀ s, Bst f X Y Z s → GG f X Y Z s = Em ∧ EY f X Y Z s = Ep ∧ EZ f X Y Z s = Eq
  m1 : am f X Y Z < Em
  m2 : am f X Z Y < Em

/-- The middle ruler gains by attacking, the outer rulers would lose. -/
structure Cl (f : ℝ → ℝ) (X Y Z Em Ep Eq : ℝ) : Prop extends Rc f X Y Z Em Ep Eq where
  m0 : X < Em
  y1 : ae f X Y Z < Ep
  z1 : ae f X Z Y < Eq

section
variable (H : Sys M K) (hM : Nice M) (hc : Good c) (h : Row M c x y z X Y Z) (R : Rc M.f X Y Z Em Ep Eq)
include H hM hc h R

/-- The answer of the middle ruler when waiting is worse for him. -/
theorem Rc.askx (hw : ∀ w ∈ C, w x < Em) (hD : Ask M (fun c' => K c' ∅) C x c D) : Is x y z D Em Ep Eq := by
  obtain ⟨s0, hs0⟩ := R.ex
  have up : ∀ a l, ValidPlan M x c (a :: l) → ∀ A ∈ Phi M (fun c' => K c' ∅) x (a :: l) c, A x ≤ Em := fun a l hl A hA => by
    obtain ⟨r1, r2, r3, -⟩ := row_mid H hM hc h hl hA
    rw [r3, R.T, one_mul, ← (R.b s0 hs0).1]; exact hs0.2.2 _ r1 r2
  obtain ⟨b1, -, b3, b4, b5⟩ := Ask.attack hD (t := Em) hw (by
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

/-- The bound for all states in which the middle ruler has waited, if peace is worse for him. -/
theorem Rc.post (m0 : X < Em) : ∀ P, x ∈ P → ∀ w ∈ K c P, w x < Em := by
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
  exact this.trans_lt (max_lt m0 (max_lt R.m1 R.m2))

omit R in
/-- Only `x` is left. -/
theorem last_x (hw : w ∈ K c {y, z}) : Ask M (fun c' => K c' ∅) (K c {x, y, z}) x c w := by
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
  have := h2 x (mem_singleton_self _)
  simp only [card_singleton, Nat.cast_one, mul_one, sum_singleton] at h1
  have e2 : w = D x := funext h1
  rw [e2]; exact this

omit R in
/-- Only `y` is left. -/
theorem last_y (hw : w ∈ K c {x, z}) : Ask M (fun c' => K c' ∅) (K c {x, y, z}) y c w := by
  have e : c.active \ {x, z} = {y} := by
    rw [h.act]; ext t; simp only [mem_sdiff, mem_insert, mem_singleton, not_or]
    constructor
    · rintro ⟨h1 | h1 | h1, h2, h3⟩
      · exact absurd h1 h2
      · exact h1
      · exact absurd h1 h3
    · rintro rfl; exact ⟨Or.inr (Or.inl rfl), h.xy.symm, h.yz⟩
  obtain ⟨D, h1, h2⟩ := H.step c _ w hw (by rw [e]; simp)
  rw [e] at h1 h2
  have := h2 y (mem_singleton_self _)
  simp only [card_singleton, Nat.cast_one, mul_one, sum_singleton] at h1
  have e2 : w = D y := funext h1
  rw [insert_comm] at this
  rw [e2]; exact this

omit R in
theorem all_done (hw : w ∈ K c {x, y, z}) : w x = X ∧ w y = Y ∧ w z = Z := by
  have hd : c.active \ {x, y, z} = ∅ := by rw [h.act]; simp
  exact ⟨by rw [H.done _ _ _ hw hd, h.rx], by rw [H.done _ _ _ hw hd, h.ry], by rw [H.done _ _ _ hw hd, h.rz]⟩

omit R in
theorem all_sym (hw : w ∈ K c {x, z, y}) : w x = X ∧ w y = Y ∧ w z = Z := by
  rw [show ({x, z, y} : Finset V) = {x, y, z} by rw [pair_comm]] at hw; exact all_done H hM hc h hw

end

section
variable (H : Sys M K) (hM : Nice M) (hc : Good c) (h : Row M c x y z X Y Z)
include H hM hc h

/-- **Both outer rulers wait, the middle ruler attacks.** -/
theorem Cl.val (R : Cl M.f X Y Z Em Ep Eq) (hw : w ∈ K c ∅) : w x = Em := by
  have ax : ∀ {P D}, Ask M (fun c' => K c' ∅) (K c (insert x P)) x c D → Is x y z D Em Ep Eq := fun hD =>
    R.toRc.askx H hM hc h (fun w hw => R.toRc.post H hM hc h R.m0 _ (mem_insert_self _ _) w hw) hD
  have hT' : X + Z + Y = 1 := by linarith [R.T]
  have v1 : ∀ w ∈ K c {y, z}, Is x y z w Em Ep Eq := fun w hw => ax (P := {y, z}) (last_x H hM hc h hw)
  have vz : ∀ w ∈ K c {z}, Is x y z w Em Ep Eq := fun w hw => by
    obtain ⟨D, d, d1, d2⟩ := two_left H hM hc h hw
    have d1 := ax (P := {z}) d1
    have d2 := v1 _ ((asky H hM hc h R.T d2).2.2 fun w hw => by rw [(v1 w hw).2.1]; exact R.y1)
    exact ⟨by linarith [d x, d1.1, d2.1], by linarith [d y, d1.2.1, d2.2.1], by linarith [d z, d1.2.2, d2.2.2]⟩
  have vy : ∀ w ∈ K c {y}, Is x y z w Em Ep Eq := fun w hw => by
    obtain ⟨D, d, d1, d2⟩ := two_left H hM hc h.symm hw
    have d1 := ax (P := {y}) d1
    rw [pair_comm] at d2
    have d2 := v1 _ ((asky H hM hc h.symm hT' d2).2.2 fun w hw => by rw [(v1 w hw).2.2]; exact R.z1)
    exact ⟨by linarith [d x, d1.1, d2.1], by linarith [d y, d1.2.1, d2.2.1], by linarith [d z, d1.2.2, d2.2.2]⟩
  obtain ⟨D, d, d1, d2, d3⟩ := three_left H hM hc h hw
  have d1 := ax (P := ∅) (by simpa using d1)
  have d2 := vy _ ((asky H hM hc h R.T d2).2.2 fun w hw => by rw [(vy w hw).2.1]; exact R.y1)
  have d3 := vz _ ((asky H hM hc h.symm hT' d3).2.2 fun w hw => by rw [(vz w hw).2.2]; exact R.z1)
  linarith [d x, d1.1, d2.1, d3.1]

end

end SR04
