/- SR02Lift: rulers who own several vertices from the start.  Play of the game on a map `V` from a state
in which the vertices are grouped into blocks is play of the game on the map of the blocks. -/
import SR01Claims

open Finset

namespace SR01

variable {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

/-- Blocks: `q v` is the block of the vertex `v`, `e u` the vertex that names the block `u`. -/
structure Blocks (e : U → V) (q : V → U) : Prop where
  id : ∀ u, q (e u) = u

variable {e : U → V} {q : V → U}

theorem Blocks.inj (B : Blocks e q) : Function.Injective e := fun a b h => by
  rw [← B.id a, h, B.id]

/-- State on `V` that corresponds to a state on the blocks. -/
def up (e : U → V) (q : V → U) (c : Config U) : Config V :=
  ⟨fun v => e (c.owner (q v)), fun w => if e (q w) = w then c.res (q w) else 0⟩

/-- The map of the blocks. -/
def quo (G : SimpleGraph V) (q : V → U) : SimpleGraph U where
  Adj a b := a ≠ b ∧ ∃ u v, q u = a ∧ q v = b ∧ G.Adj u v
  symm := ⟨fun _ _ h => ⟨h.1.symm, by obtain ⟨-, u, v, h1, h2, h3⟩ := h; exact ⟨v, u, h2, h1, h3.symm⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {M : Model V} {c c₀ : Config U} {i : U} {s : Profile V}

theorem up_res (B : Blocks e q) (c : Config U) (j : U) : (up e q c).res (e j) = c.res j := by
  simp [up, B.id]

theorem up_active (B : Blocks e q) (c : Config U) : (up e q c).active = c.active.image e := by
  ext w; simp only [Config.active, up, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨v, rfl⟩; exact ⟨_, ⟨q v, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩; exact ⟨e u, by rw [B.id]⟩

end SR01
