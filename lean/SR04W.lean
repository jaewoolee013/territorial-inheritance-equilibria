/- SR04W: outcomes of attacks written over a fixed set of possible fronts; states with one and with two rulers. -/
import SR04V
import SR01Three
import SR01Tullock

open Finset

namespace SR04

open SR01 SR03

variable {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c : Config V} {i j x y z : V} {P W S : Finset V} {a : Attack V}
  {l : List (Attack V)} {K : Config V → Finset V → Set (V → ℝ)} {v A : V → ℝ}

/-- Probability of winning exactly the fronts in `W` among those in `S`. -/
def pz (p : V → ℝ) (S W : Finset V) : ℝ := (∏ j ∈ W, p j) * ∏ j ∈ S \ W, (1 - p j)

omit [Fintype V] in
theorem pz_two (p : V → ℝ) (g : Finset V → ℝ) (h : x ≠ y) : ∑ W ∈ ({x, y} : Finset V).powerset, pz p {x, y} W * g W =
    (1 - p x) * (1 - p y) * g ∅ + p x * (1 - p y) * g {x} + (1 - p x) * p y * g {y} + p x * p y * g {x, y} := by
  rw [sum_powerset_insert (by simp [h]), ← insert_empty_eq y, sum_powerset_insert (by simp), sum_powerset_insert (by simp)]
  have e1 : ({x, y} : Finset V) \ {x} = {y} := by ext w; simp; constructor
                                                  · rintro ⟨rfl | rfl, h1⟩
                                                    · exact absurd rfl h1
                                                    · rfl
                                                  · rintro rfl; exact ⟨Or.inr rfl, h.symm⟩
  have e2 : ({x, y} : Finset V) \ {y} = {x} := by ext w; simp; constructor
                                                  · rintro ⟨rfl | rfl, h1⟩
                                                    · rfl
                                                    · exact absurd rfl h1
                                                  · rintro rfl; exact ⟨Or.inl rfl, h⟩
  simp only [powerset_empty, sum_singleton, insert_empty_eq, pz, prod_empty, sdiff_empty, one_mul, prod_singleton, e1, e2, sdiff_self,
    prod_pair h, bot_eq_empty, prod_empty]
  ring

omit [Fintype V] in
theorem pz_three (p : V → ℝ) (g : Finset V → ℝ) (h1 : x ≠ y) (h2 : x ≠ z) (h3 : y ≠ z) :
    ∑ W ∈ ({x, y, z} : Finset V).powerset, pz p {x, y, z} W * g W =
    (1 - p x) * (1 - p y) * (1 - p z) * g ∅ + p x * (1 - p y) * (1 - p z) * g {x} + (1 - p x) * p y * (1 - p z) * g {y} +
    (1 - p x) * (1 - p y) * p z * g {z} + p x * p y * (1 - p z) * g {x, y} + p x * (1 - p y) * p z * g {x, z} +
    (1 - p x) * p y * p z * g {y, z} + p x * p y * p z * g {x, y, z} := by
  have nx : x ∉ ({y, z} : Finset V) := by simp [h1, h2]
  rw [sum_powerset_insert nx]
  have a1 : ∀ W ∈ ({y, z} : Finset V).powerset, pz p {x, y, z} W * g W = pz p {y, z} W * ((1 - p x) * g W) := by
    intro W hW
    have hx : x ∉ W := fun e => nx (mem_powerset.1 hW e)
    have : ({x, y, z} : Finset V) \ W = insert x ({y, z} \ W) := insert_sdiff_of_notMem _ hx
    rw [pz, pz, this, prod_insert (fun e => nx (mem_sdiff.1 e).1)]; ring
  have a2 : ∀ W ∈ ({y, z} : Finset V).powerset, pz p {x, y, z} (insert x W) * g (insert x W) = pz p {y, z} W * (p x * g (insert x W)) := by
    intro W hW
    have hx : x ∉ W := fun e => nx (mem_powerset.1 hW e)
    have : ({x, y, z} : Finset V) \ insert x W = {y, z} \ W := by
      rw [insert_sdiff_insert]
      exact sdiff_insert_of_notMem nx W
    rw [pz, pz, this, prod_insert hx]; ring
  rw [sum_congr rfl a1, sum_congr rfl a2, pz_two p _ h3, pz_two p _ h3, insert_empty_eq]
  ring

/-- The stake on every ruler, zero where there is no attack. -/
def stk (a : Attack V) (j : V) : ℝ := if j ∈ a.targets then a.stake j else 0

/-- Chance to win against `j`. -/
noncomputable def pw (M : Model V) (c : Config V) (a : Attack V) (j : V) : ℝ := win M.f (stk a j) (c.res j)

theorem phi_ext (h0 : M.f 0 = 0) (hS : a.targets ⊆ S) {K : Config V → Set (V → ℝ)} (hA : A ∈ Phi M K i (a :: l) c) :
    ∃ v : Finset V → V → ℝ, (∀ W ⊆ a.targets, W ≠ a.targets → v W ∈ K (after M c i a W)) ∧
      v a.targets ∈ Phi M K i l (after M c i a a.targets) ∧ (∀ W, ¬ W ⊆ a.targets → v W = 0) ∧
      ∀ j, A j = ∑ W ∈ S.powerset, pz (pw M c a) S W * v W j := by
  obtain ⟨v, h1, h2, h3⟩ := hA
  refine ⟨fun W => if W ⊆ a.targets then v W else 0, fun W hW e => by simp only [hW, ite_true]; exact h1 W hW e,
    by simp only [subset_rfl, ite_true]; exact h2, fun W hW => ite_eq_right hW, fun j => ?_⟩
  rw [h3 j, ← sum_subset (powerset_mono.2 hS) (fun W _ hW => by
    have : ¬ W ⊆ a.targets := fun e => hW (mem_powerset.2 e)
    simp only [this, ite_false, Pi.zero_apply, mul_zero])]
  refine sum_congr rfl fun W hW => ?_
  have hW := mem_powerset.1 hW
  simp only [hW, ite_true]
  congr 1
  unfold prob pz
  congr 1
  · exact prod_congr rfl fun j hj => by rw [pw, stk, ite_eq_left (hW hj)]
  · refine prod_subset_one_on_sdiff (sdiff_subset_sdiff hS subset_rfl) (fun j hj => ?_) fun j hj => ?_
    · obtain ⟨h4, h5⟩ := mem_sdiff.1 hj
      have : j ∉ a.targets := fun e => h5 (mem_sdiff.2 ⟨e, (mem_sdiff.1 h4).2⟩)
      rw [pw, stk, ite_eq_right this]; simp [win, h0]
    · rw [pw, stk, ite_eq_left (mem_sdiff.1 hj).1]

/-! ### Zero for rulers that are out -/

theorem phi_zero (hh : HeirOK M) {K : Config V → Set (V → ℝ)} : ∀ (l : List (Attack V)) (c : Config V),
    (∀ c', Good c' → c'.active.card < c.active.card → ∀ w ∈ K c', z ∉ c'.active → w z = 0) →
    (l = [] → ∀ w ∈ K c, z ∉ c.active → w z = 0) → Good c → ValidPlan M i c l → ∀ w ∈ Phi M K i l c, z ∉ c.active → w z = 0
  | [], c, _, h, _, _ => h rfl
  | a :: l, c, h, _, hc, hv => by
      rintro w ⟨v, h1, h2, h3⟩ hz
      rw [h3 z]
      refine sum_eq_zero fun W hW => ?_
      have hW := mem_powerset.1 hW
      have lt := card_after_lt hh hv.1 hW
      have gd := hc.after hh hv.1 hW
      have nz : z ∉ (after M c i a W).active := fun e => hz (active_after_subset hh hv.1 hW e)
      suffices v W z = 0 by rw [this, mul_zero]
      by_cases e : W = a.targets
      · subst e
        exact phi_zero hh l _ (fun c' g' l' => h c' g' (l'.trans lt)) (fun _ => h _ gd lt) gd hv.2.2 _ h2 nz
      · exact h _ gd lt _ (h1 W hW e) nz

theorem Sys.zero (H : Sys M K) (hh : HeirOK M) : ∀ c P, ∀ v ∈ K c P, z ∉ c.active → v z = 0 := by
  refine state_ind fun c P ih1 ih2 v hv hz => ?_
  have hc := H.good c P v hv
  by_cases hd : c.active \ P = ∅
  · rw [H.done c P v hv hd]; exact hc.zero z hz
  obtain ⟨D, h1, h2⟩ := H.step c P v hv hd
  have hcard : ((c.active \ P).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 (ne_empty_iff_nonempty.1 hd)).ne'
  have : ∑ i ∈ c.active \ P, D i z = 0 := by
    refine sum_eq_zero fun i hi => ?_
    obtain ⟨A, a1, -, -, a4, a5⟩ := h2 i hi
    obtain ⟨hi, hiP⟩ := mem_sdiff.1 hi
    have key : ∀ l, ValidPlan M i c l → A l z = 0 := by
      intro l hl
      rcases att_iff.1 (a1 l hl) with h | h
      · exact ih2 i hi hiP _ h.2 hz
      · exact phi_zero hh l c (fun c' _ hc' w hw hz' => ih1 c' hc' ∅ w hw hz') (fun e => absurd e h.1) hc hl _ h.2 hz
    exact le_antisymm (a4 z 0 fun l hl _ => (key l hl).le) (a5 z 0 fun l hl _ => (key l hl).ge)
  have h3 := h1 z
  rw [this] at h3
  exact (mul_eq_zero.1 h3).resolve_right hcard

theorem Sys.box (H : Sys M K) (hM : Nice M) : ∀ c P, ∀ v ∈ K c P, ∀ j, 0 ≤ v j ∧ v j ≤ sumR c := by
  refine state_ind fun c P ih1 ih2 v hv j => ?_
  have hc := H.good c P v hv
  by_cases hd : c.active \ P = ∅
  · rw [H.done c P v hv hd]; exact ⟨good_nonneg hc j, good_le_sumR hc j⟩
  obtain ⟨D, h1, h2⟩ := H.step c P v hv hd
  have hcard : (0:ℝ) < ((c.active \ P).card : ℝ) := by exact_mod_cast (card_pos.2 (ne_empty_iff_nonempty.1 hd))
  have : ∀ i ∈ c.active \ P, 0 ≤ D i j ∧ D i j ≤ sumR c := by
    intro i hi
    obtain ⟨A, a1, -, -, a4, a5⟩ := h2 i hi
    obtain ⟨hi, hiP⟩ := mem_sdiff.1 hi
    have key : ∀ l, ValidPlan M i c l → 0 ≤ A l j ∧ A l j ≤ sumR c := by
      intro l hl
      rcases att_iff.1 (a1 l hl) with h | h
      · exact ih2 i hi hiP _ h.2 j
      · exact phi_box hM l c (fun c' _ hc' w hw j => ih1 c' hc' ∅ w hw j) (fun e => absurd e h.1) hc hl _ h.2 j
    exact ⟨a5 j 0 fun l hl _ => (key l hl).1, a4 j _ fun l hl _ => (key l hl).2⟩
  have h3 := h1 j
  constructor
  · by_contra e
    have : 0 ≤ ∑ i ∈ c.active \ P, D i j := sum_nonneg fun i hi => (this i hi).1
    have : v j * ((c.active \ P).card : ℝ) < 0 := mul_neg_of_neg_of_pos (not_le.1 e) hcard
    linarith
  · have : ∑ i ∈ c.active \ P, D i j ≤ ((c.active \ P).card : ℝ) * sumR c := by
      rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun i hi => (this i hi).2
    rw [← h3, mul_comm] at this
    exact le_of_mul_le_mul_left this hcard

/-! ### One ruler -/

theorem solo_plan (hA : c.active = {x}) (hl : ValidPlan M x c l) : l = [] := by
  cases l with
  | nil => rfl
  | cons a l =>
    obtain ⟨k, hk⟩ := hl.1.nonempty
    have h1 := hl.1.targets_active hk
    rw [hA, mem_singleton] at h1
    exact absurd (h1 ▸ hk) hl.1.not_mem

theorem Sys.solo (H : Sys M K) (hA : c.active = {x}) (hv : v ∈ K c ∅) : v = c.res := by
  have e : c.active \ ∅ = {x} := by rw [hA]; simp
  obtain ⟨D, h1, h2⟩ := H.step c ∅ v hv (by rw [e]; simp)
  rw [e] at h1 h2
  obtain ⟨A, a1, -, -, a4, a5⟩ := h2 x (mem_singleton_self _)
  funext j
  have h3 := h1 j
  simp only [card_singleton, Nat.cast_one, mul_one, sum_singleton] at h3
  rw [h3]
  have key : ∀ l, ValidPlan M x c l → A l j = c.res j := by
    intro l hl
    have := solo_plan hA hl; subst this
    have := (a1 [] hl).1 rfl
    rw [H.done c _ _ this (by rw [hA]; simp)]
  exact le_antisymm (a4 j _ fun l hl _ => (key l hl).le) (a5 j _ fun l hl _ => (key l hl).ge)

/-! ### Two rulers -/

/-- Exactly the rulers `x` and `y` are left, with resources `X` and `Y`. -/
structure Duo (c : Config V) (x y : V) (X Y : ℝ) : Prop where
  ne : x ≠ y
  act : c.active = {x, y}
  rx : c.res x = X
  ry : c.res y = Y

theorem Duo.symm {X Y : ℝ} (h : Duo c x y X Y) : Duo c y x Y X := ⟨h.ne.symm, by rw [h.act, pair_comm], h.ry, h.rx⟩

theorem win_symm {f : ℝ → ℝ} (hf : ∀ x, 0 < x → 0 < f x) {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) : win f Y X = 1 - win f X Y :=
  (one_sub_win hf hX hY).symm

theorem two_nbr (hG : M.G.Connected) (hij : i ≠ j) (hA : c.active = {i, j}) : Nbr M.G c i j := by
  obtain ⟨u, hu, w, hw, hw', hn⟩ := exists_nbr (c := c) hG {i} ⟨i, by rw [hA]; simp, by simp⟩
    ⟨j, by rw [hA]; simp, by simpa using hij.symm⟩
  rw [mem_singleton] at hu hw'
  subst hu
  rw [hA, mem_insert, mem_singleton] at hw
  rcases hw with rfl | rfl
  · exact absurd rfl hw'
  · exact hn

/-- Every attack plan in a duel pays the same. -/
theorem duo_phi (H : Sys M K) (hM : Nice M) (hc : Good c) {X Y : ℝ} (h : Duo c x y X Y) (hl : ValidPlan M x c (a :: l))
    (hA : A ∈ Phi M (fun c' => K c' ∅) x (a :: l) c) : A x = (X + Y) * win M.f X Y ∧ A y = (X + Y) * win M.f Y X := by
  have ht : a.targets = {y} := by
    refine Subset.antisymm (fun k hk => ?_) ?_
    · have h1 := hl.1.targets_active hk
      rw [h.act, mem_insert, mem_singleton] at h1
      rcases h1 with rfl | rfl
      · exact absurd hk hl.1.not_mem
      · exact mem_singleton_self _
    · obtain ⟨k, hk⟩ := hl.1.nonempty
      have h1 := hl.1.targets_active hk
      rw [h.act, mem_insert, mem_singleton] at h1
      rcases h1 with rfl | rfl
      · exact absurd hk hl.1.not_mem
      · exact singleton_subset_iff.2 hk
  have hs : a.stake y = X := by have := hl.1.total; rw [ht, sum_singleton, h.rx] at this; exact this
  obtain ⟨v, h1, h2, h3⟩ := hA
  have X0 : 0 < X := h.rx ▸ hc.pos x (by rw [h.act]; simp)
  have Y0 : 0 < Y := h.ry ▸ hc.pos y (by rw [h.act]; simp)
  have aw : (after M c x a a.targets).active = {x} := by
    rw [active_win hl.1 subset_rfl hl.1.nonempty, ht, h.act]
    ext w; simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, h4⟩
      · rfl
      · exact absurd rfl h4
    · rintro rfl; exact ⟨Or.inl rfl, h.ne⟩
  have al : (after M c x a ∅).active = {y} := by
    rw [active_lose hM.heir hl.1, h.act]
    ext w; simp only [mem_erase, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h4, rfl | rfl⟩
      · exact absurd rfl h4
      · rfl
    · rintro rfl; exact ⟨h.ne.symm, Or.inr rfl⟩
  have tl := solo_plan aw hl.2.2; subst tl
  have vw := H.solo aw h2
  have vl := H.solo al (h1 ∅ (empty_subset _) (by rw [ht]; exact (singleton_nonempty y).ne_empty.symm))
  have wx : v a.targets x = X + Y := by rw [vw]; simp [after, ht, hs, h.ry]
  have wy : v a.targets y = 0 := by rw [vw]; simp [after, ht, h.ne.symm]
  have lx : v ∅ x = 0 := by rw [vl]; simp [after]
  have ly : v ∅ y = X + Y := by rw [vl]; simp [after, ht, h.ne.symm, hs, h.ry]; ring
  have pw : (a.targets).powerset = {∅, {y}} := by rw [ht]; ext w; simp [subset_singleton_iff]
  have ne : (∅ : Finset V) ≠ {y} := (singleton_nonempty y).ne_empty.symm
  have p1 : prob M c a {y} = win M.f X Y := by simp [prob, ht, hs, h.ry]
  have p0 : prob M c a ∅ = win M.f Y X := by
    rw [win_symm hM.poor.pos X0 Y0]; simp [prob, ht, hs, h.ry]
  rw [ht] at wx wy
  constructor
  · rw [h3 x, pw, sum_pair ne, p0, p1, lx, wx]; ring
  · rw [h3 y, pw, sum_pair ne, p0, p1, ly, wy]; ring

/-- The attack with everything. -/
def allIn (c : Config V) (x y : V) : Attack V := ⟨{y}, fun _ => c.res x⟩

theorem allIn_valid (hM : Nice M) (hc : Good c) (h : Nbr M.G c x y) : ValidPlan M x c [allIn c x y] := by
  have ax : x ∈ c.active := by obtain ⟨-, u, _, h2, -, -⟩ := h; exact mem_active.2 ⟨u, h2⟩
  exact ⟨⟨ax, singleton_nonempty _, fun j hj => by rw [allIn, mem_singleton] at hj; exact hj ▸ h, fun j _ => hc.pos x ax,
    by simp [allIn]⟩, hM.all _ _ _, trivial⟩

theorem gain (hM : Nice M) {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) (h : X ≤ Y) : X ≤ (X + Y) * win M.f X Y := by
  rcases h.eq_or_lt with rfl | h
  · have := hM.poor.pos X hX
    rw [win]; field_simp; linarith
  · exact (hM.poor.poor X Y hX h).le

theorem Sys.duo (H : Sys M K) (hM : Nice M) {X Y : ℝ} (h : Duo c x y X Y) (hv : v ∈ K c ∅) :
    v x = (X + Y) * win M.f X Y ∧ v y = (X + Y) * win M.f Y X := by
  have hc := H.good _ _ _ hv
  -- the weaker side first
  have main : ∀ {x y : V} {X Y : ℝ}, Duo c x y X Y → X ≤ Y → v x = (X + Y) * win M.f X Y ∧ v y = (X + Y) * win M.f Y X := by
    intro x y X Y h hXY
    have X0 : 0 < X := h.rx ▸ hc.pos x (by rw [h.act]; simp)
    have Y0 : 0 < Y := h.ry ▸ hc.pos y (by rw [h.act]; simp)
    have g := gain hM X0 Y0 hXY
    have ws := win_symm hM.poor.pos X0 Y0
    have nxy := two_nbr hM.conn h.ne h.act
    have nyx := SR01.Nbr.symm nxy
    set wx := (X + Y) * win M.f X Y with hwx
    set wy := (X + Y) * win M.f Y X with hwy
    have sum : wx + wy = X + Y := by rw [hwx, hwy, ws]; ring
    -- everybody at peace
    have pe : ∀ P w, w ∈ K c P → c.active \ P = ∅ → w x = X ∧ w y = Y := fun P w hw hd => by
      rw [H.done _ _ _ hw hd]; exact ⟨h.rx, h.ry⟩
    -- `x` alone is left
    have kx : ∀ P, ∀ w ∈ K c P, c.active \ P = {x} → w x = wx ∧ w y = wy := by
      intro P w hw hP
      obtain ⟨D, h1, h2⟩ := H.step c P w hw (by rw [hP]; simp)
      rw [hP] at h1 h2
      obtain ⟨A, a1, a2, a3, a4, a5⟩ := h2 x (mem_singleton_self _)
      have val : ∀ l, ValidPlan M x c l → A l x ≤ wx ∧ (A l x = wx → A l y = wy) := by
        intro l hl
        rcases l with _ | ⟨a, l⟩
        · have hp := pe _ _ ((a1 [] hl).1 rfl) (by
            have := hP
            ext k; simp only [mem_sdiff, mem_insert, notMem_empty, iff_false, not_and, not_not]
            intro hk; by_cases e : k ∈ P
            · exact Or.inr e
            · have : k ∈ c.active \ P := mem_sdiff.2 ⟨hk, e⟩
              rw [hP, mem_singleton] at this; exact Or.inl this)
          rw [hp.1, hp.2]; exact ⟨g, fun e => by linarith⟩
        · have := duo_phi H hM hc h hl ((att_iff.1 (a1 _ hl)).resolve_left (by simp)).2
          exact ⟨this.1.le, fun _ => this.2⟩
      have hd : D x x = wx := by
        obtain ⟨l, h3, h4⟩ := a3
        refine le_antisymm (h4 ▸ (val l h3).1) ?_
        have hv := allIn_valid hM hc nxy
        have := duo_phi H hM hc h hv ((att_iff.1 (a1 _ hv)).resolve_left (by simp)).2
        exact this.1.symm.le.trans (a2 _ hv)
      have hd' : D x y = wy := le_antisymm (a4 y _ fun l hl e => ((val l hl).2 (e.trans hd)).le)
        (a5 y _ fun l hl e => ((val l hl).2 (e.trans hd)).ge)
      have e1 := h1 x; have e2 := h1 y
      simp only [card_singleton, Nat.cast_one, mul_one, sum_singleton] at e1 e2
      exact ⟨e1.trans hd, e2.trans hd'⟩
    have a0 : c.active \ ∅ = {x, y} := by rw [h.act]; simp
    obtain ⟨D, h1, h2⟩ := H.step c ∅ v hv (by rw [a0]; simp)
    rw [a0] at h1 h2
    -- `x` is asked
    have hx : D x x = wx ∧ D x y = wy := by
      obtain ⟨A, a1, a2, a3, a4, a5⟩ := h2 x (by simp)
      have hvx := allIn_valid hM hc nxy
      have lo : wx ≤ D x x := by
        have := duo_phi H hM hc h hvx ((att_iff.1 (a1 _ hvx)).resolve_left (by simp)).2
        exact this.1.symm.le.trans (a2 _ hvx)
      -- after `x` waits
      have wait : ∀ w ∈ K c {x}, w x ≤ wx ∧ (w x = wx → w y = wy) := by
        intro w hw
        have hP : c.active \ {x} = {y} := by
          rw [h.act]; ext k; simp only [mem_sdiff, mem_insert, mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, h4⟩
            · exact absurd rfl h4
            · rfl
          · rintro rfl; exact ⟨Or.inr rfl, h.ne.symm⟩
        obtain ⟨D', b1, b2⟩ := H.step c {x} w hw (by rw [hP]; simp)
        rw [hP] at b1 b2
        obtain ⟨A', c1, c2, c3, c4, c5⟩ := b2 y (mem_singleton_self _)
        have e1 := b1 x; have e2 := b1 y
        simp only [card_singleton, Nat.cast_one, mul_one, sum_singleton] at e1 e2
        have val : ∀ l, ValidPlan M y c l → A' l x ≤ wx ∧ A' l x + A' l y = X + Y := by
          intro l hl
          rcases l with _ | ⟨a, l⟩
          · have hp := pe _ _ ((c1 [] hl).1 rfl) (by rw [h.act]; ext k; simp; tauto)
            rw [hp.1, hp.2]; exact ⟨g, rfl⟩
          · have := duo_phi H hM hc h.symm hl ((att_iff.1 (c1 _ hl)).resolve_left (by simp)).2
            rw [this.1, this.2, add_comm Y X]
            exact ⟨le_rfl, sum⟩
        rw [e1, e2]
        refine ⟨c4 x _ fun l hl _ => (val l hl).1, fun e => ?_⟩
        have s1 : D' y x ≤ X + Y - D' y y := c4 x _ fun l hl e => by rw [← e]; linarith [(val l hl).2]
        have s2 : X + Y - D' y y ≤ D' y x := c5 x _ fun l hl e => by rw [← e]; linarith [(val l hl).2]
        linarith
      have val : ∀ l, ValidPlan M x c l → A l x ≤ wx ∧ (A l x = wx → A l y = wy) := by
        intro l hl
        rcases l with _ | ⟨a, l⟩
        · exact wait _ ((a1 [] hl).1 rfl)
        · have := duo_phi H hM hc h hl ((att_iff.1 (a1 _ hl)).resolve_left (by simp)).2
          exact ⟨this.1.le, fun _ => this.2⟩
      have hd : D x x = wx := le_antisymm (by obtain ⟨l, h3, h4⟩ := a3; rw [← h4]; exact (val l h3).1) lo
      exact ⟨hd, le_antisymm (a4 y _ fun l hl e => ((val l hl).2 (e.trans hd)).le)
        (a5 y _ fun l hl e => ((val l hl).2 (e.trans hd)).ge)⟩
    -- `y` is asked
    have hy : D y x = wx ∧ D y y = wy := by
      obtain ⟨A, a1, a2, a3, a4, a5⟩ := h2 y (by simp)
      have val : ∀ l, ValidPlan M y c l → A l x = wx ∧ A l y = wy := by
        intro l hl
        rcases l with _ | ⟨a, l⟩
        · refine kx _ _ ((a1 [] hl).1 rfl) ?_
          rw [h.act]; ext k; simp only [mem_sdiff, mem_insert, mem_singleton, notMem_empty, or_false]
          constructor
          · rintro ⟨rfl | rfl, h4⟩
            · rfl
            · exact absurd rfl h4
          · rintro rfl; exact ⟨Or.inl rfl, h.ne⟩
        · have := duo_phi H hM hc h.symm hl ((att_iff.1 (a1 _ hl)).resolve_left (by simp)).2
          rw [add_comm Y X] at this
          exact ⟨this.2, this.1⟩
      exact ⟨le_antisymm (a4 x _ fun l hl _ => (val l hl).1.le) (a5 x _ fun l hl _ => (val l hl).1.ge),
        le_antisymm (a4 y _ fun l hl _ => (val l hl).2.le) (a5 y _ fun l hl _ => (val l hl).2.ge)⟩
    have e1 := h1 x; have e2 := h1 y
    rw [card_pair h.ne, sum_pair h.ne] at e1 e2
    push_cast at e1 e2
    rw [hx.1, hy.1] at e1; rw [hx.2, hy.2] at e2
    exact ⟨by linarith, by linarith⟩
  rcases le_total X Y with e | e
  · exact main h e
  · have := main h.symm e
    rw [add_comm Y X] at this
    exact ⟨this.2, this.1⟩

/-- In a duel every plan, peace included, gives the same. -/
theorem duo_any (H : Sys M K) (hM : Nice M) (hc : Good c) {X Y : ℝ} (h : Duo c x y X Y) (hl : ValidPlan M x c l)
    (hA : A ∈ Phi M (fun c' => K c' ∅) x l c) : A x = (X + Y) * win M.f X Y ∧ A y = (X + Y) * win M.f Y X := by
  cases l with
  | nil => exact H.duo hM h hA
  | cons a l => exact duo_phi H hM hc h hl hA

end SR04
