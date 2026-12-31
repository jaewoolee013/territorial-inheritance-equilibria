/- SR06ZL: **why the largest-stake rule needs a choice or a draw**: if some ruler has two neighbours and one label is allowed on all his attacks, a land rule that names one
heir for certain has a jump. -/
import SR06D

open Finset Filter Topology

namespace SR06

open Real SR01 SR03

variable {V : Type} [Fintype V] [DecidableEq V] {L : LModel V} {c : Config V} {i j k t : V}

/-- An attack on two neighbours with the stakes `x` and `X - x`. -/
def two (j k : V) (X x : ℝ) : Attack V := ⟨{j, k}, fun v => if v = j then x else X - x⟩

theorem two_valid (hj : Nbr L.G c i j) (hk : Nbr L.G c i k) (jk : j ≠ k) (hi : i ∈ c.active) {x : ℝ} (hx : x ∈ Set.Ioo 0 (c.res i)) : (two j k (c.res i) x).Valid L.G c i where
  active := hi
  nonempty := ⟨j, by simp [two]⟩
  nbr := by
    intro v hv
    simp only [two, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl <;> assumption
  pos := by
    intro v _
    show 0 < (if v = j then x else c.res i - x)
    split_ifs
    · exact hx.1
    · linarith [hx.2]
  total := by
    show ∑ v ∈ ({j, k} : Finset V), (if v = j then x else c.res i - x) = c.res i
    rw [sum_pair jk, ite_eq_left rfl, ite_eq_right jk.symm]; ring

/-- **No rule without jumps names a single heir for every attack.** Some label `t` may be written on every attack of `i`, and under this label the heir is certain (every probability is 0 or 1). If `i` has two
neighbours, the rule is not `Closed`. -/
theorem certain_jumps (hL : Lott L) (hc : Good c) (hi : i ∈ c.active) (hj : Nbr L.G c i j) (hk : Nbr L.G c i k) (jk : j ≠ k)
    (ht : ∀ a, a.Valid L.G c i → L.tag c i a t) (h01 : ∀ a, a.Valid L.G c i → ∀ h ∈ a.targets, L.lot c i (a, t) h = 0 ∨ L.lot c i (a, t) h = 1) : ¬ Closed L := by
  intro H
  set X := c.res i with hX
  have X0 : 0 < X := hc.pos i hi
  let φ : ℝ → ℝ := fun x => L.lot c i (two j k X x, t) j
  have val : ∀ x ∈ Set.Ioo 0 X, (two j k X x).Valid L.G c i := fun x hx => two_valid hj hk jk hi hx
  -- the limit of a sequence of such attacks
  have key : ∀ (u : ℕ → ℝ) (x : ℝ), (∀ n, u n ∈ Set.Ioo 0 X) → Tendsto u atTop (𝓝 x) → ∀ h ∈ ({j, k} : Finset V),
      Tendsto (fun n => L.lot c i (two j k X (u n), t) h) atTop (𝓝 (if h ∈ (limA {j, k} (fun v => if v = j then x else X - x)).targets then
        L.lot c i (limA {j, k} (fun v => if v = j then x else X - x), t) h else 0)) := by
    intro u x hu hux
    refine (H.lim (fun _ => c) c i (fun n => two j k X (u n)) {j, k} _ t ⟨Conv.const hc, hc, fun n => val _ (hu n), fun n => rfl, fun v _ => ?_⟩ fun n => ht _ (val _ (hu n))).2
    show Tendsto (fun n => if v = j then u n else X - u n) atTop (𝓝 (if v = j then x else X - x))
    split_ifs
    · exact hux
    · exact hux.const_sub X
  have co : ContinuousOn φ (Set.Ioo 0 X) := by
    intro x hx
    refine ContinuousAt.continuousWithinAt ?_
    refine tendsto_of_seq_tendsto fun u hu => ?_
    have ev : ∀ᶠ n in atTop, u n ∈ Set.Ioo 0 X := hu.eventually (Ioo_mem_nhds hx.1 hx.2)
    let u' : ℕ → ℝ := fun n => if u n ∈ Set.Ioo 0 X then u n else x
    have e' : u' =ᶠ[atTop] u := ev.mono fun n h => ite_eq_left h
    have := key u' x (fun n => by show (if _ then _ else _) ∈ _; split_ifs with h; exacts [h, hx]) (hu.congr' e'.symm) j (by simp)
    have e : limA {j, k} (fun v => if v = j then x else X - x) = two j k X x := by
      have : ({j, k} : Finset V).filter (fun v => 0 < if v = j then x else X - x) = {j, k} := by
        refine filter_true_of_mem fun v _ => ?_
        split_ifs
        · exact hx.1
        · linarith [hx.2]
      unfold limA two; rw [this]
    rw [e, ite_eq_left (show j ∈ (two j k X x).targets by simp [two])] at this
    refine Tendsto.congr' ?_ this
    exact e'.mono fun n h => by show L.lot c i (two j k X (u' n), t) j = φ (u n); rw [h]
  have lim0 : Tendsto (fun n : ℕ => X / (n + 2 : ℝ)) atTop (𝓝 0) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat X).comp (tendsto_add_atTop_nat 2)
    refine this.congr fun n => ?_
    simp
  have in0 : ∀ n : ℕ, X / (n + 2 : ℝ) ∈ Set.Ioo 0 X := fun n => ⟨by positivity, by
    rw [div_lt_iff₀ (by positivity)]; nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]⟩
  have z0 := key _ 0 in0 lim0 j (by simp)
  rw [ite_eq_right (by simp [limA])] at z0
  have in1 : ∀ n : ℕ, X - X / (n + 2 : ℝ) ∈ Set.Ioo 0 X := fun n => ⟨by linarith [(in0 n).2], by linarith [(in0 n).1]⟩
  have lim1 : Tendsto (fun n : ℕ => X - X / (n + 2 : ℝ)) atTop (𝓝 X) := by simpa using lim0.const_sub X
  have z1 := key _ X in1 lim1 k (by simp)
  rw [ite_eq_right (by simp [limA, jk.symm])] at z1
  have s1 : ∀ n : ℕ, φ (X - X / (n + 2 : ℝ)) = 1 - L.lot c i (two j k X (X - X / (n + 2 : ℝ)), t) k := fun n => by
    have := hL.one c i _ t (val _ (in1 n)) (ht _ (val _ (in1 n)))
    rw [show (two j k X (X - X / (n + 2 : ℝ))).targets = {j, k} from rfl, sum_pair jk] at this
    show L.lot c i _ j = _; linarith
  obtain ⟨n, hn⟩ := (z0.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1 / 2))).exists
  obtain ⟨m, hm⟩ := (z1.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1 / 2))).exists
  obtain ⟨x, hx, e⟩ := isPreconnected_Ioo.intermediate_value (in0 n) (in1 m) co ⟨le_of_lt hn, by rw [s1]; linarith⟩
  have : φ x = 0 ∨ φ x = 1 := h01 _ (val x hx) j (by simp [two])
  rcases this with h | h <;> rw [h] at e <;> norm_num at e

end SR06
