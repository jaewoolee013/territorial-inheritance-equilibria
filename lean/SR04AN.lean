/- SR04AN: five rulers, the fork-shaped tree.  States after every attack of the first ruler. -/
import SR04AL

open Finset

namespace SR04

open SR01 SR03

variable {V : Type} [Fintype V] [DecidableEq V] {M : Model V} {c : Config V} {o u s k m r t : V} {P W R : Finset V} {a : Attack V}
  {l : List (Attack V)} {K : Config V → Finset V → Set (V → ℝ)} {v A : V → ℝ} {O U S Q R' b : ℝ}

/-- `s` borders `o`, `k`, `m`; `o` also borders `u`; no other borders. -/
structure Five (M : Model V) (c : Config V) (o u s k m : V) (O U S Q R' : ℝ) : Prop where
  ou : o ≠ u
  os : o ≠ s
  ok : o ≠ k
  om : o ≠ m
  us : u ≠ s
  uk : u ≠ k
  um : u ≠ m
  sk : s ≠ k
  sm : s ≠ m
  km : k ≠ m
  act : c.active = {o, u, s, k, m}
  nou : Nbr M.G c o u
  nos : Nbr M.G c o s
  nsk : Nbr M.G c s k
  nsm : Nbr M.G c s m
  xok : ¬ Nbr M.G c o k
  xom : ¬ Nbr M.G c o m
  xuk : ¬ Nbr M.G c u k
  xum : ¬ Nbr M.G c u m
  xkm : ¬ Nbr M.G c k m
  ro : c.res o = O
  ru : c.res u = U
  rs : c.res s = S
  rk : c.res k = Q
  rm : c.res m = R'

theorem Five.targets (h : Five M c o u s k m O U S Q R') (hv : a.Valid M.G c o) : a.targets ⊆ {u, s} := by
  intro t ht
  have h1 := hv.targets_active ht
  rw [h.act] at h1
  simp only [mem_insert, mem_singleton] at h1 ⊢
  rcases h1 with rfl | rfl | rfl | rfl | rfl
  · exact absurd ht hv.not_mem
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd (hv.nbr _ ht) h.xok
  · exact absurd (hv.nbr _ ht) h.xom

/-- Both neighbours are taken: `o` lies between `k` and `m`. -/
theorem Five.both (h : Five M c o u s k m O U S Q R') (hv : a.Valid M.G c o) (hu : u ∈ a.targets) (hs : s ∈ a.targets) :
    Row M (after M c o a {u, s}) o k m (O + U + S) Q R' := by
  have hW : ({u, s} : Finset V) ⊆ a.targets := insert_subset hu (singleton_subset_iff.2 hs)
  have ne : ({u, s} : Finset V).Nonempty := ⟨u, by simp⟩
  have sum := stk_sum hv (h.targets hv)
  rw [sum_pair h.us, h.ro] at sum
  have tk : k ∉ a.targets := fun e => h.xok (hv.nbr _ e)
  have tm : m ∉ a.targets := fun e => h.xom (hv.nbr _ e)
  refine ⟨h.ok, h.om, h.km, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [active_win hv hW ne, h.act]
    ext w; simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | h1, h2⟩
      · exact Or.inl rfl
      · exact absurd (Or.inl rfl) h2
      · exact absurd (Or.inr rfl) h2
      · exact Or.inr h1
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inl rfl, by simp [h.ou, h.os]⟩
      · exact ⟨by simp, by simp [h.uk.symm, h.sk.symm]⟩
      · exact ⟨by simp, by simp [h.um.symm, h.sm.symm]⟩
  · rw [nbr_win ne]; exact ⟨h.ok, s, k, by simp, by simp [h.uk.symm, h.sk.symm], h.nsk⟩
  · rw [nbr_win ne]; exact ⟨h.om, s, m, by simp, by simp [h.um.symm, h.sm.symm], h.nsm⟩
  · rw [nbr_win ne]
    rintro ⟨-, p, q, h1, h2, h3⟩
    split_ifs at h1 h2 with e1 e2 e2
    · exact h.ok h1
    · exact h.ok h1
    · exact h.om h2
    · subst h1; subst h2; exact h.xkm h3
  · rw [res_att hW, sum_pair h.us, h.ru, h.rs]; linarith
  · rw [res_other h.ok.symm (by simp [h.uk.symm, h.sk.symm]), h.rk, stk, ite_eq_right tk, add_zero]
  · rw [res_other h.om.symm (by simp [h.um.symm, h.sm.symm]), h.rm, stk, ite_eq_right tm, add_zero]

/-- Only the large neighbour is taken: `s` lies between `o`, `k` and `m`. -/
theorem Five.one_u (h : Five M c o u s k m O U S Q R') (hv : a.Valid M.G c o) (hu : u ∈ a.targets) :
    Fan M (after M c o a {u}) s o k m (S + stk a s) (stk a u + U) Q R' := by
  have hW : ({u} : Finset V) ⊆ a.targets := singleton_subset_iff.2 hu
  have ne : ({u} : Finset V).Nonempty := singleton_nonempty u
  have tk : k ∉ a.targets := fun e => h.xok (hv.nbr _ e)
  have tm : m ∉ a.targets := fun e => h.xom (hv.nbr _ e)
  refine ⟨h.os.symm, h.sk, h.sm, h.ok, h.om, h.km, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [active_win hv hW ne, h.act]
    ext w; simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | h1, h2⟩
      · exact Or.inr (Or.inl rfl)
      · exact absurd rfl h2
      · exact Or.inl rfl
      · exact Or.inr (Or.inr h1)
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨by simp, h.us.symm⟩
      · exact ⟨by simp, h.ou⟩
      · exact ⟨by simp, h.uk.symm⟩
      · exact ⟨by simp, h.um.symm⟩
  · rw [nbr_win ne]; exact ⟨h.os.symm, s, o, by simp [h.us.symm], by simp [h.ou], SR01.Nbr.symm h.nos⟩
  · rw [nbr_win ne]; exact ⟨h.sk, s, k, by simp [h.us.symm], by simp [h.uk.symm], h.nsk⟩
  · rw [nbr_win ne]; exact ⟨h.sm, s, m, by simp [h.us.symm], by simp [h.um.symm], h.nsm⟩
  · rw [nbr_win ne]
    rintro ⟨-, p, q, h1, h2, h3⟩
    split_ifs at h1 h2 with e1 e2 e2
    · exact h.ok h2
    · subst h2; rw [mem_singleton] at e1; subst e1; exact h.xuk h3
    · exact h.ok h2
    · subst h1; subst h2; exact h.xok h3
  · rw [nbr_win ne]
    rintro ⟨-, p, q, h1, h2, h3⟩
    split_ifs at h1 h2 with e1 e2 e2
    · exact h.om h2
    · subst h2; rw [mem_singleton] at e1; subst e1; exact h.xum h3
    · exact h.om h2
    · subst h1; subst h2; exact h.xom h3
  · rw [nbr_win ne]
    rintro ⟨-, p, q, h1, h2, h3⟩
    split_ifs at h1 h2 with e1 e2 e2
    · exact h.ok h1
    · exact h.ok h1
    · exact h.om h2
    · subst h1; subst h2; exact h.xkm h3
  · rw [res_other h.os.symm (by simp [h.us.symm]), h.rs]
  · rw [res_att hW, sum_singleton, h.ru]
  · rw [res_other h.ok.symm (by simp [h.uk.symm]), h.rk, stk, ite_eq_right tk, add_zero]
  · rw [res_other h.om.symm (by simp [h.um.symm]), h.rm, stk, ite_eq_right tm, add_zero]

/-- Only the small neighbour is taken: `o` lies between `u`, `k` and `m`. -/
theorem Five.one_s (h : Five M c o u s k m O U S Q R') (hv : a.Valid M.G c o) (hs : s ∈ a.targets) :
    Fan M (after M c o a {s}) o u k m (stk a s + S) (U + stk a u) Q R' := by
  have hW : ({s} : Finset V) ⊆ a.targets := singleton_subset_iff.2 hs
  have ne : ({s} : Finset V).Nonempty := singleton_nonempty s
  have tk : k ∉ a.targets := fun e => h.xok (hv.nbr _ e)
  have tm : m ∉ a.targets := fun e => h.xom (hv.nbr _ e)
  refine ⟨h.ou, h.ok, h.om, h.uk, h.um, h.km, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [active_win hv hW ne, h.act]
    ext w; simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | h1, h2⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd rfl h2
      · exact Or.inr (Or.inr h1)
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨by simp, h.os⟩
      · exact ⟨by simp, h.us⟩
      · exact ⟨by simp, h.sk.symm⟩
      · exact ⟨by simp, h.sm.symm⟩
  · rw [nbr_win ne]; exact ⟨h.ou, o, u, by simp, by simp [h.us], h.nou⟩
  · rw [nbr_win ne]; exact ⟨h.ok, s, k, by simp, by simp [h.sk.symm], h.nsk⟩
  · rw [nbr_win ne]; exact ⟨h.om, s, m, by simp, by simp [h.sm.symm], h.nsm⟩
  · rw [nbr_win ne]
    rintro ⟨-, p, q, h1, h2, h3⟩
    split_ifs at h1 h2 with e1 e2 e2
    · exact h.ou h1
    · exact h.ou h1
    · exact h.ok h2
    · subst h1; subst h2; exact h.xuk h3
  · rw [nbr_win ne]
    rintro ⟨-, p, q, h1, h2, h3⟩
    split_ifs at h1 h2 with e1 e2 e2
    · exact h.ou h1
    · exact h.ou h1
    · exact h.om h2
    · subst h1; subst h2; exact h.xum h3
  · rw [nbr_win ne]
    rintro ⟨-, p, q, h1, h2, h3⟩
    split_ifs at h1 h2 with e1 e2 e2
    · exact h.ok h1
    · exact h.ok h1
    · exact h.om h2
    · subst h1; subst h2; exact h.xkm h3
  · rw [res_att hW, sum_singleton, h.rs]
  · rw [res_other h.ou.symm (by simp [h.us]), h.ru]
  · rw [res_other h.ok.symm (by simp [h.sk.symm]), h.rk, stk, ite_eq_right tk, add_zero]
  · rw [res_other h.om.symm (by simp [h.sm.symm]), h.rm, stk, ite_eq_right tm, add_zero]

/-- Every division over the two neighbours can be chosen. -/
theorem Five.plan (hM : Nice M) (h : Five M c o u s k m O U S Q R') {z x : ℝ} (hz : 0 < z) (hx : 0 < x) (sum : z + x = O) :
    ∃ a : Attack V, ValidPlan M o c [a] ∧ stk a u = z ∧ stk a s = x ∧ u ∈ a.targets ∧ s ∈ a.targets := by
  refine ⟨⟨{u, s}, fun t => if t = u then z else x⟩, ⟨⟨by rw [h.act]; simp, ⟨u, by simp⟩, ?_, ?_, ?_⟩, hM.all _ _ _, trivial⟩, ?_, ?_, by simp, by simp⟩
  · intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact h.nou
    · exact h.nos
  · intro t _; simp only; split_ifs <;> assumption
  · rw [sum_pair h.us, h.ro]; simp [h.us.symm, sum]
  · simp [stk]
  · simp [stk, h.us.symm]

end SR04
