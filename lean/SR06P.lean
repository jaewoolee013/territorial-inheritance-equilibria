/- SR06P: the payoffs of the star with two nearly equal leaves are Lipschitz functions of the armies, uniformly in all of them. -/
import SR06O
import SR06M
import SR06HA

open Filter Topology

set_option linter.unusedSectionVars false

namespace SR06

open Real SR03 SR04 SR05
open SR01 hiding stk

variable {γ : ℝ}

/-- Armies of the leaf `Q`, the leaf `S`, the third neighbour `J`, and the shift `y`. -/
abbrev P4 := ℝ × ℝ × ℝ × ℝ

/-- Four times the payoff of the leaf with `Q` when he inherits. -/
noncomputable def WH (γ : ℝ) (p : P4) : ℝ := CkH γ (1 / 2 - p.2.2.1 / 2 + p.2.2.2) (1 / 2 - p.2.2.1 / 2 - p.2.2.2) p.1 p.2.1 p.2.2.1 +
  (oth γ p.2.2.1 p.1 p.2.1 + own γ p.1 p.2.2.1 p.2.1 + oth γ p.2.1 p.1 p.2.2.1)
/-- The same when he does not inherit. -/
noncomputable def WN (γ : ℝ) (p : P4) : ℝ := CkN γ (1 / 2 - p.2.2.1 / 2 + p.2.2.2) p.1 p.2.2.1 +
  (oth γ p.2.2.1 p.1 p.2.1 + own γ p.1 p.2.2.1 p.2.1 + oth γ p.2.1 p.1 p.2.2.1)
/-- Four times the payoff of the middle ruler. -/
noncomputable def WM (γ : ℝ) (p : P4) : ℝ := 1 - (fC γ p.2.2.1 (p.2.2.1 ^ γ) + Nt γ p.1 p.2.1 p.2.2.1 p.2.2.2) +
  (mid γ p.2.2.1 p.1 p.2.1 + mid γ p.1 p.2.2.1 p.2.1 + mid γ p.2.1 p.2.2.1 p.1)

section
variable (h0 : 0 < γ) (h1 : γ < 1)
include h0 h1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem LL.Lw {f g h : E → ℝ} {p : E} (hf : LL f p) (hg : LL g p) (hh : LL h p) (a : 0 < f p) (b : f p + g p + h p < 1) : LL (fun x => Lw γ (f x) (g x) (h x)) p :=
  LL.win h0 h1 hf ((((LL.const 1).sub hf).sub hg).sub hh) a (by linarith)

theorem LL.group {f g h : E → ℝ} {p : E} (hf : LL f p) (hg : LL g p) (hh : LL h p) (a : 0 < f p) (b : 0 < g p) (c : 0 < h p) (s : f p + g p + h p < 1)
    (u : LL (fun x => us γ (g x) (h x)) p) : LL (fun x => own γ (f x) (g x) (h x)) p ∧ LL (fun x => mid γ (f x) (g x) (h x)) p ∧ LL (fun x => oth γ (f x) (g x) (h x)) p := by
  have L := LL.Lw h0 h1 hf hg hh a s
  obtain ⟨u1, u2⟩ := us_mem h0 h1 b c (by linarith)
  have l1 : LL (fun x => SR05.lo γ (g x) (us γ (g x) (h x))) p := LL.lo h0 h1 hg u b u1 (by linarith)
  have l2 : LL (fun x => SR05.lo γ (h x) (1 - us γ (g x) (h x))) p := LL.lo h0 h1 hh ((LL.const 1).sub u) c (by linarith) (by linarith)
  have X := ((LL.const (p := p) (1:ℝ)).sub hg).sub hh
  have ev : LL (fun x => Ev γ (g x) (h x)) p := (LL.const 1).sub (l1.add l2)
  have X0 : 0 < 1 - g p - h p := by linarith
  have third : LL (fun _ : E => (3:ℝ)) p := LL.const 3
  exact ⟨L.mul ev, ((LL.const 1).sub L).mul (((ev.add (LL.am h0 h1 X hg hh X0 b c)).add (LL.am h0 h1 X hh hg X0 c b)).div third (by norm_num)),
    (L.mul l1).add (((LL.const 1).sub L).mul (((l1.add (LL.ae h0 h1 X hg hh X0 b c)).add (LL.ah h0 h1 X hh hg X0 c b)).div third (by norm_num)))⟩

theorem LL.xq {f g : E → ℝ} {p : E} (hf : LL f p) (hg : LL g p) (a : 0 < g p) (b : g p < f p) : LL (fun x => xq γ (f x) (g x) (g x ^ γ)) p := by
  have e := hg.rpow (γ := γ) a
  unfold SR06.xq pr
  exact e.mul ((LL.const 1).div (e.add ((hf.sub hg).rpow (by linarith))) (by
    have := rpow_pos_of_pos a γ; have := rpow_pos_of_pos (by linarith : 0 < f p - g p) γ; positivity))

theorem LL.fC {g : E → ℝ} {p : E} (hg : LL g p) (a : 0 < g p) (b : g p < 1) : LL (fun x => fC γ (g x) (g x ^ γ)) p := by
  simp only [fC_self]; exact LL.ph h0 h1 hg a b

theorem LL.aa {f g : E → ℝ} {p : E} (hf : LL f p) (hg : LL g p) (a : 0 < f p) (b : 0 < g p) (s : f p + g p < 1) (u : LL (fun x => us γ (f x) (g x)) p) :
    LL (fun x => aa γ (f x) (us γ (f x) (g x)) (g x) (g x ^ γ)) p := by
  obtain ⟨u1, u2⟩ := us_mem h0 h1 a b s
  have l1 : LL (fun x => SR05.lo γ (f x) (us γ (f x) (g x))) p := LL.lo h0 h1 hf u a u1 (by linarith)
  have l2 : LL (fun x => SR05.lo γ (g x) (1 - us γ (f x) (g x))) p := LL.lo h0 h1 hg ((LL.const 1).sub u) b (by linarith) (by linarith)
  have X := ((LL.const (p := p) (1:ℝ)).sub hf).sub hg
  have w1 := LL.win h0 h1 X hf (by linarith) a
  have w2 := LL.win h0 h1 ((LL.const (p := p) (1:ℝ)).sub hg) hg (by linarith) b
  refine LL.congr (f := fun x => (SR05.lo γ (f x) (us γ (f x) (g x)) + SR05.lo γ (g x) (1 - us γ (f x) (g x)) + 1 - SR01.win (tullock γ) (1 - f x - g x) (f x) * SR01.win (tullock γ) (1 - g x) (g x)) / 2)
    ((((l1.add l2).add (LL.const 1)).sub (w1.mul w2)).div (LL.const 2) (by norm_num)) ?_
  have ev : ∀ᶠ x in 𝓝 p, 0 < f x ∧ 0 < g x ∧ f x + g x < 1 :=
    (continuousAt_const.eventually_lt hf.cont a).and ((continuousAt_const.eventually_lt hg.cont b).and ((hf.cont.add hg.cont).eventually_lt continuousAt_const s))
  filter_upwards [ev] with x hx
  obtain ⟨x1, x2, x3⟩ := hx
  obtain ⟨u3, u4⟩ := us_mem h0 h1 x1 x2 x3
  unfold SR05.aa; rw [cutl_eq h0 x1 x2 u3.le u4.le]; unfold cut SR01.win; simp only [tullock_app]
  rw [add_comm ((1 - g x) ^ γ)]

theorem LL.hv {f g : E → ℝ} {p : E} (hf : LL f p) (hg : LL g p) (a : 0 < f p) (b : 0 < g p) (s : f p + g p < 1) (u : LL (fun x => us γ (f x) (g x)) p) :
    LL (fun x => hv γ (f x) (g x)) p := by
  obtain ⟨u1, u2⟩ := us_mem h0 h1 a b s
  have l2 : LL (fun x => SR05.lo γ (g x) (1 - us γ (f x) (g x))) p := LL.lo h0 h1 hg ((LL.const 1).sub u) b (by linarith) (by linarith)
  exact (LL.aa h0 h1 hf hg a b s u).sub ((l2.add (LL.ph h0 h1 hg b (by linarith))).div (LL.const 2) (by norm_num))

/-- All payoffs near a star with two equal leaves `ε`. -/
theorem star_LL : ∃ r > 0, ∀ ε J : ℝ, 0 < ε → ε < r → 0 < J → J < r → |J ^ γ / ε ^ γ - b0 γ| < r →
    LL (WH γ) (ε, ε, J, 0) ∧ LL (WN γ) (ε, ε, J, 0) ∧ LL (WM γ) (ε, ε, J, 0) ∧ LL (fun p : P4 => fC γ p.2.2.1 (p.2.2.1 ^ γ) + Nt γ p.1 p.2.1 p.2.2.1 p.2.2.2) (ε, ε, J, 0) := by
  have bp := b0_pos h0 h1
  obtain ⟨r1, hr1, H1⟩ := LL.us_half h0 h1 (E := P4)
  obtain ⟨r2, hr2, H2⟩ := LL.us_dust h0 h1 (E := P4) (b := 1) (by norm_num)
  obtain ⟨r3, hr3, H3⟩ := LL.us_dust h0 h1 (E := P4) bp
  refine ⟨min (min r1 r2) (min r3 (1 / 16)), by positivity, fun ε J hε hεr hJ hJr hb => ?_⟩
  have m1 := (min_le_left (min r1 r2) (min r3 (1 / 16))).trans (min_le_left _ _); have m2 := (min_le_left (min r1 r2) (min r3 (1 / 16))).trans (min_le_right _ _)
  have m3 := (min_le_right (min r1 r2) (min r3 (1 / 16))).trans (min_le_left _ _); have m4 := (min_le_right (min r1 r2) (min r3 (1 / 16))).trans (min_le_right _ _)
  set p : P4 := (ε, ε, J, 0) with hp
  have cQ : LL (fun p : P4 => p.1) p := LL.of_cd (by fun_prop)
  have cS : LL (fun p : P4 => p.2.1) p := LL.of_cd (by fun_prop)
  have cJ : LL (fun p : P4 => p.2.2.1) p := LL.of_cd (by fun_prop)
  have cA : LL (fun p : P4 => 1 / 2 - p.2.2.1 / 2 + p.2.2.2) p := LL.of_cd (by fun_prop)
  have cB : LL (fun p : P4 => 1 / 2 - p.2.2.1 / 2 - p.2.2.2) p := LL.of_cd (by fun_prop)
  have e0 := rpow_pos_of_pos hε γ
  have vA : 1 / 2 - p.2.2.1 / 2 + p.2.2.2 = 1 / 2 - J / 2 := by simp [hp]
  have vB : 1 / 2 - p.2.2.1 / 2 - p.2.2.2 = 1 / 2 - J / 2 := by simp [hp]
  have dA : |1 / 2 - J / 2 - 1 / 2| < r1 := by rw [show 1 / 2 - J / 2 - 1 / 2 = -(J / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith
  have uA := H1 cA cJ (by rw [vA]; exact dA) hJ (by simp only [hp]; linarith)
  have uB := H1 cB cJ (by rw [vB]; exact dA) hJ (by simp only [hp]; linarith)
  have uQS := H2 cQ cS hε (by simp only [hp]; linarith) hε (by simp only [hp]; linarith) (by simp only [hp]; rw [div_self e0.ne', sub_self, abs_zero]; exact hr2)
  have uJS := H3 cJ cS hJ (by simp only [hp]; linarith) hε (by simp only [hp]; linarith) (by simp only [hp]; linarith)
  have uJQ := H3 cJ cQ hJ (by simp only [hp]; linarith) hε (by simp only [hp]; linarith) (by simp only [hp]; linarith)
  have uQJ : LL (fun p : P4 => us γ p.1 p.2.2.1) p := by
    refine LL.congr ((LL.const 1).sub uJQ) ?_
    have ev : ∀ᶠ x : P4 in 𝓝 p, 0 < x.1 ∧ 0 < x.2.2.1 ∧ x.2.2.1 + x.1 < 1 :=
      (continuousAt_const.eventually_lt cQ.cont hε).and ((continuousAt_const.eventually_lt cJ.cont hJ).and ((cJ.cont.add cQ.cont).eventually_lt continuousAt_const (by change J + ε < 1; linarith)))
    filter_upwards [ev] with x hx
    exact us_symm h0 h1 hx.2.1 hx.1 hx.2.2
  have g1 := LL.group h0 h1 cJ cQ cS hJ hε hε (by simp only [hp]; linarith) uQS
  have g2 := LL.group h0 h1 cQ cJ cS hε hJ hε (by simp only [hp]; linarith) uJS
  have g3 := LL.group h0 h1 cS cQ cJ hε hε hJ (by simp only [hp]; linarith) uQJ
  have g4 := LL.group h0 h1 cS cJ cQ hε hJ hε (by simp only [hp]; linarith) uJQ
  have xA := LL.xq h0 h1 cA cQ hε (by rw [vA]; simp only [hp]; linarith)
  have xB := LL.xq h0 h1 cB cS hε (by rw [vB]; simp only [hp]; linarith)
  have aA := LL.aa h0 h1 cA cJ (by rw [vA]; linarith) hJ (by rw [vA]; simp only [hp]; linarith) uA
  have aB := LL.aa h0 h1 cB cJ (by rw [vB]; linarith) hJ (by rw [vB]; simp only [hp]; linarith) uB
  have hA := LL.hv h0 h1 cA cJ (by rw [vA]; linarith) hJ (by rw [vA]; simp only [hp]; linarith) uA
  have fJ := LL.fC h0 h1 cJ hJ (by simp only [hp]; linarith)
  have kpart := (g1.2.2.add g2.1).add g3.2.2
  have mpart := (g1.2.1.add g2.2.1).add g4.2.1
  have one := LL.const (p := p) (1:ℝ)
  have loss : LL (fun p : P4 => fC γ p.2.2.1 (p.2.2.1 ^ γ) + Nt γ p.1 p.2.1 p.2.2.1 p.2.2.2) p := by
    refine fJ.add ?_
    have := ((((xA.mul aA).add (xB.mul aB)).sub (fJ.mul (xA.add xB))).add ((one.add fJ).mul (xA.mul xB))).sub ((xA.mul xB).mul (aA.add aB))
    exact this
  refine ⟨?_, ?_, (one.sub loss).add mpart, loss⟩
  · exact (((xA.mul xB).mul (one.sub aB)).add ((xA.mul (one.sub xB)).mul hA)).add kpart
  · exact (xA.mul hA).add kpart

end

end SR06
