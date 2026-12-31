#!/usr/bin/env python3
"""Error injection.  Each case changes one place of one source module.  The unchanged module (control) must be accepted, the changed one
must be rejected.  If the module itself is still accepted, the modules that depend on it are rebuilt in order until one is rejected.
usage: python3 -I mutate.py LEAN_SOURCE_DIR LEAN_PATH LEAN_BINARY WORK_DIR [jobs]
  LEAN_PATH: compiled modules of the package and of its libraries, as printed by `lake env printenv LEAN_PATH`.
Kinds.  F: the changed statement is false; Witness.lean proves the negation of the cases marked with a name W.. (the others say why).
        H: a hypothesis or a definition is changed and nothing is claimed about the changed statement; a rejection shows only that the
           proof uses the original one.
Exit code 0 only if every control and every change of form (SAME) is accepted, every pattern occurs exactly once and every case is rejected with a Lean
error message that lies outside the changed text (an error inside it means that Lean did not understand the change; UNTYPED tests that this is noticed)."""
import subprocess,sys,os,time,re,glob,shutil
from concurrent.futures import ThreadPoolExecutor
src,lp,lean,out=sys.argv[1:5];jobs=int(sys.argv[5]) if len(sys.argv)>5 else 2
IFF=lambda g,k,s='SR03.':f"∃ σ, {s}IsSPE ({g} (tullock γ)) (start r, ∅) σ) ↔ n ≤ {k} := by"
CASES=[
 # C07
 ("C07-1","SR06F","F","W1","guarantee up to five rulers for every rule","theorem exists_spe_le_four (R : Rule L) (hf : Reg L.f) (hp : PoorRewarding L.f) (hG : L.G.Connected) (h0 : Good c₀) (h4 : c₀.active.card ≤ 4)","theorem exists_spe_le_four (R : Rule L) (hf : Reg L.f) (hp : PoorRewarding L.f) (hG : L.G.Connected) (h0 : Good c₀) (h4 : c₀.active.card ≤ 5)"),
 ("C07-2","SR06F","F","W2","guarantee up to five rulers, one heir","theorem exists_spe_le_four' {M : Model V} (N : Nice M) (hcont : ContinuousOn M.f (Set.Ici 0)) (h0 : Good c₀) (h4 : c₀.active.card ≤ 4)","theorem exists_spe_le_four' {M : Model V} (N : Nice M) (hcont : ContinuousOn M.f (Set.Ici 0)) (h0 : Good c₀) (h4 : c₀.active.card ≤ 5)"),
 ("C07-3","SR06F","H","","connected map dropped","(hp : PoorRewarding L.f) (hG : L.G.Connected) (h0 : Good c₀) (h4 : c₀.active.card ≤ 4) :\n    ∃ σ, IsSPE L (c₀, ∅) σ","(hp : PoorRewarding L.f) (hG : True) (h0 : Good c₀) (h4 : c₀.active.card ≤ 4) :\n    ∃ σ, IsSPE L (c₀, ∅) σ"),
 ("C07-4","SR06F","H","","no label need be allowed on an attack","  tag : ∀ c i a, a.Valid L.G c i → ∃ t, L.tag c i a t","  tag : ∀ (c : Config V) (i : V) (a : Attack V), a.Valid L.G c i → True"),
 # C08
 ("C08-1","SR06YK","F","W3","boundary five",IFF("gameS χ G",4),IFF("gameS χ G",5)),
 ("C08-2","SR06YK","F","W4","open failure from four rulers","theorem gameS_open (h0 : 0 < γ) (h1 : γ < 1) (h2 : 1 / 2 ≤ γ) (hn : 5 ≤ n)","theorem gameS_open (h0 : 0 < γ) (h1 : γ < 1) (h2 : 1 / 2 ≤ γ) (hn : 4 ≤ n)"),
 ("C08-3","SR06YN","F","W4","open failure from four rulers, all exponents","theorem gameS_open_all (h0 : 0 < γ) (h1 : γ < 1) (hn : 6 ≤ n)","theorem gameS_open_all (h0 : 0 < γ) (h1 : γ < 1) (hn : 4 ≤ n)"),
 ("C08-4","SR06YN","H","","open failure from five rulers, all exponents (not claimed)","theorem gameS_open_all (h0 : 0 < γ) (h1 : γ < 1) (hn : 6 ≤ n)","theorem gameS_open_all (h0 : 0 < γ) (h1 : γ < 1) (hn : 5 ≤ n)"),
 ("C08-5","SR06YK","H","","exponent 1/2 dropped","theorem gameS_open (h0 : 0 < γ) (h1 : γ < 1) (h2 : 1 / 2 ≤ γ)","theorem gameS_open (h0 : 0 < γ) (h1 : γ < 1) (h2 : 0 ≤ γ)"),
 ("C08-6","SR06YK","H","","the heir need not be an attacked ruler","T.Nonempty → χ i T ∈ T","T.Nonempty → χ i T ∈ insert i T"),
 ("C08-7","SR06YK","F","at exponent 1 every plan keeps the expected army, so peace is an equilibrium for every n","exponent 1 allowed","theorem gameS_exists_spe_iff (h0 : 0 < γ) (h1 : γ < 1)","theorem gameS_exists_spe_iff (h0 : 0 < γ) (h1 : γ ≤ 1)"),
 # C09
 ("C09-1","SR06X","F","W5","largest stake: boundary five",IFF("gameL G",4),IFF("gameL G",5)),
 ("C09-2","SR06RX","F","W6","scores: boundary five",IFF("gameB φ G",4),IFF("gameB φ G",5)),
 ("C09-3","SR06RX","F","W7","score_open from four rulers","theorem score_open (h0 : 0 < γ) (h1 : γ < 1) (hn : 5 ≤ n)","theorem score_open (h0 : 0 < γ) (h1 : γ < 1) (hn : 4 ≤ n)"),
 ("C09-4","SR06RX","H","","choice at ties need not be symmetric","(hs : ∀ x y, τ x y = τ y x) :","(hs : ∀ x y, τ x y = τ x y) :"),
 ("C09-5","SR06RX","H","","score may depend on the unit","(hφ : Up φ ∨ Down φ) (hu : Unit φ) :","(hφ : Up φ ∨ Down φ) (hu : True) :"),
 ("C09-6","SR06RX","H","","no monotonicity in one direction","(hn : 5 ≤ n) (hφ : Up φ ∨ Down φ) (hτ","(hn : 5 ≤ n) (hφ : Up φ ∨ True) (hτ"),
 ("C09-7","SR06ZQ","F","W8","draw at ties: open failure from four rulers","theorem gameC_open (h0 : 0 < γ) (h1 : γ < 1) (hn : 5 ≤ n)","theorem gameC_open (h0 : 0 < γ) (h1 : γ < 1) (hn : 4 ≤ n)"),
 ("C09-8","SR06ZQ","F","W8","draw at ties: boundary five",IFF("gameC φ χ G",4,''),IFF("gameC φ χ G",5,'')),
 # C10
 ("C10-1","SR06ZJ","F","W9","lottery: boundary five",IFF("lotS χ G",4,''),IFF("lotS χ G",5,'')),
 ("C10-2","SR06ZJ","F","W10","lottery: open failure from four rulers","theorem lotS_open (h0 : 0 < γ) (h1 : γ < 1) (h2 : 1 / 2 ≤ γ) (hn : 5 ≤ n)","theorem lotS_open (h0 : 0 < γ) (h1 : γ < 1) (h2 : 1 / 2 ≤ γ) (hn : 4 ≤ n)"),
 ("C10-3","SR06ZK","F","W10","lottery: open failure from four rulers, all exponents","theorem lotS_open_all (h0 : 0 < γ) (h1 : γ < 1) (hn : 6 ≤ n)","theorem lotS_open_all (h0 : 0 < γ) (h1 : γ < 1) (hn : 4 ≤ n)"),
 ("C10-4","SR06ZJ","H","","probabilities need not add up to one","T.Nonempty → ∑ h ∈ T, χ i T h = 1","T.Nonempty → ∑ h ∈ T, χ i T h ≤ 1"),
 ("C10-5","SR06ZJ","H","","probabilities may be negative","T.Nonempty → h ∈ T → 0 ≤ χ i T h","T.Nonempty → h ∈ T → -1 ≤ χ i T h"),
 # C11
 ("C11-1","SR06C","F","W11","existence without `Closed`","theorem exists_spe (hM : Lott L) (hf : Reg L.f) (hL : Closed L)","theorem exists_spe (hM : Lott L) (hf : Reg L.f) (hL : Lott L)"),
 ("C11-2","SR06D","F","W12","equal probabilities in place of the proportional ones","  lot _ _ b h := b.1.stake h / ∑ k ∈ b.1.targets, b.1.stake k","  lot _ _ b h := 1 / (b.1.targets.card : ℝ)"),
 ("C11-3","SR06D","F","C17 for the smallest stake (SP01.C17_two_rules)","the smallest stake inherits, named by the attacker","  tag _ _ a t := t ∈ a.targets ∧ ∀ k ∈ a.targets, a.stake k ≤ a.stake t","  tag _ _ a t := t ∈ a.targets ∧ ∀ k ∈ a.targets, a.stake t ≤ a.stake k"),
 ("C11-4","SR06ZL","F","W13","certain_jumps with one neighbour","(hk : Nbr L.G c i k) (jk : j ≠ k)\n    (ht","(hk : Nbr L.G c i k) (jk : j = j)\n    (ht"),
 ("C11-5","SR06ZL","F","W14","certain_jumps without certainty","(h01 : ∀ a, a.Valid L.G c i → ∀ h ∈ a.targets, L.lot c i (a, t) h = 0 ∨ L.lot c i (a, t) h = 1)","(h01 : ∀ a, a.Valid L.G c i → ∀ h ∈ a.targets, 0 ≤ L.lot c i (a, t) h)"),
 ("C11-6","SR06B","H","","contest function need not be continuous","  cont : ContinuousOn f (Set.Ici 0)","  cont : ContinuousOn f (Set.Ioi 0)"),
 ("C11-7","SR06B","H","","no condition on heirs whose stake vanishes","(𝓝 (if h ∈ (limA S x).targets then L.lot c i (limA S x, t) h else 0))","(𝓝 (L.lot c i (limA S x, t) h))"),
 # C17
 ("C17-1","SR06ZS","F","W15","attacker names the heir at ties: boundary five",IFF("gameA φ G",4,'')+"\n  constructor",IFF("gameA φ G",5,'')+"\n  constructor"),
 ("C17-2","SR06ZS","F","W16","open failure from four rulers","theorem gameA_open (h0 : 0 < γ) (h1 : γ < 1) (hn : 5 ≤ n)","theorem gameA_open (h0 : 0 < γ) (h1 : γ < 1) (hn : 4 ≤ n)"),
 ("C17-3","SR06ZS","H","","open failure for five rulers and all exponents (not claimed)","(hn : 5 ≤ n) (h : 1 / 2 ≤ γ ∨ 6 ≤ n)","(hn : 5 ≤ n) (h : 1 / 2 ≤ γ ∨ 5 ≤ n)"),
 ("C17-4","SR06ZS","F","W17","score that rises with army and stake","r < r' → x < x' → φ r' x' < φ r x","r < r' → x < x' → φ r x < φ r' x'"),
 ("C17-5","SR06ZS","H","","score need not fall strictly","r < r' → x < x' → φ r' x' < φ r x","r < r' → x < x' → φ r' x' ≤ φ r x"),
 # the model
 ("M-1","SR06A","F","a profile would have to be best for each ruler among all profiles, also of the others","the other rulers are not held fixed","  opt : ∀ i τ, FeasH L z τ → (∀ h j, j ≠ i → τ h j = σ h j) → ∀ h, Legal L z h →","  opt : ∀ i τ, FeasH L z τ → (∀ h j, j ≠ i → σ h j = σ h j) → ∀ h, Legal L z h →"),
 ("M-2","SR06A","H","","optimality only at the start (no subgame perfection)","(∀ h j, j ≠ i → τ h j = σ h j) → ∀ h, Legal L z h →","(∀ h j, j ≠ i → τ h j = σ h j) → ∀ h, h = [] →"),
 ("M-3","SR06A","H","","plans need be possible only at the start","  ∀ h, Legal L z h → ∀ i ∈ (cur z h).1.active","  ∀ h, h = [] → ∀ i ∈ (cur z h).1.active"),
 ("M-4","SR03V","H","","one heir: optimality only at the start","(∀ h j, j ≠ i → τ h j = σ h j) → ∀ h, Legal M z h →","(∀ h j, j ≠ i → τ h j = σ h j) → ∀ h, h = [] →"),
 ("M-5","SR01Defs","H","","the defender keeps nothing of a lost stake","    else if j ∈ a.targets then c.res j + a.stake j else c.res j","    else if j ∈ a.targets then c.res j else c.res j"),
 ("M-6","SR01Defs","H","","win probabilities of attacker and defender exchanged","noncomputable def win (f : ℝ → ℝ) (x y : ℝ) : ℝ := f x / (f x + f y)","noncomputable def win (f : ℝ → ℝ) (x y : ℝ) : ℝ := f y / (f x + f y)"),
 ("M-7","SR01Defs","H","","no heir after a total defeat","    else if W = ∅ ∧ c.owner v = i then M.heir c i a else c.owner v","    else if W = ∅ ∧ c.owner v = i then i else c.owner v"),
 # the restatements: a statement that differs from the source theorem
 ("S-1","SP01Statements","F","W3","restatement of C08 with boundary five","∃ σ, SR03.IsSPE (gameS χ G (tullock γ)) (start r, ∅) σ) ↔ n ≤ 4","∃ σ, SR03.IsSPE (gameS χ G (tullock γ)) (start r, ∅) σ) ↔ n ≤ 5"),
 ("S-2","SP01Statements","F","W11","restatement of C11 without `Closed`","(hM : Lott L) (hf : SR06.Reg L.f) (hL : Closed L)","(hM : Lott L) (hf : SR06.Reg L.f) (hL : Lott L)"),
]
# the added modules (SP01Vectors to SP01Checks)
CASES+=[
 ("N-1","SP01Vectors","H","","payoff vectors: the other plans of the ruler are not compared","∀ l', ValidPlan M i c l' → ∃ w' ∈ Att M K C i l' c, w' i ≤ w i","∀ l', ValidPlan M i c l' → ∃ w' ∈ Att M K C i l' c, w' i ≤ w' i"),
 ("N-2","SP01Twin","H","","the same move with other stakes against the targets","a'.targets = a.targets ∧ ∀ j ∈ a.targets, a'.stake j = a.stake j","a'.targets = a.targets ∧ ∀ j ∈ a.targets, a'.stake j = a'.stake j"),
 ("N-3","SP01Twin","H","","twin moves with other probabilities of the heirs","  lot : ∀ h ∈ b.1.targets, L'.lot c i b' h = L.lot c i b h\n","  lot : ∀ h ∈ b.1.targets, L'.lot c i b' h = L'.lot c i b' h\n"),
 ("N-4","SP01Twin","H","","twins in one direction only","theorem spe_twin (H : Into L L') (H' : Into L' L)","theorem spe_twin (H : Into L L') (H' : Into L L')"),
 ("N-5","SP01Sure","H","","the heir named by `Model` need not have probability one","L.lot c i b h = if h = M.heir c i a then 1 else 0","0 ≤ L.lot c i b h"),
 ("N-6","SP01Back","H","","converse without equilibria in the smaller states (not claimed)","    (ne : ∀ c', Good c' → c'.active.card < c.active.card → (EqS L c' ∅).Nonempty) : (∃ σ, IsSPE L (c, P) σ)","    (ne : ∀ c' : Config V, Good c' → c'.active.card < c.active.card → True) : (∃ σ, IsSPE L (c, P) σ)"),
 ("N-7","SP01Markov","H","","mixed Markov equilibrium with labels compared at the start only","    ∀ c, ReachA L c₀ c → ∀ P, P ⊆ c.active → i ∈ c.active → i ∉ P → EmA L σ' (fun c' => c'.res i) c P ≤ EmA L σ (fun c' => c'.res i) c P","    ∀ c, c = c₀ → ∀ P, P ⊆ c.active → i ∈ c.active → i ∉ P → EmA L σ' (fun c' => c'.res i) c P ≤ EmA L σ (fun c' => c'.res i) c P"),
 ("N-8","SP01OneL","H","","only waiting is compared, not every single plan","  best : ∀ c, ReachA L c₀ c → ∀ P ⊆ c.active, ∀ i ∈ c.active, i ∉ P → ∀ l, VP L i c l →","  best : ∀ c, ReachA L c₀ c → ∀ P ⊆ c.active, ∀ i ∈ c.active, i ∉ P → ∀ l, l = [] →"),
 ("N-9","SP01Rules","H","","one heir and labels together up to six rulers (not claimed)","(hc : Good c) (h5 : c.active.card ≤ 5)","(hc : Good c) (h5 : c.active.card ≤ 6)"),
 ("N-10","SP01Rules","F","W18","Theorem 4 (iii) from four rulers","theorem score_open_labels (h0 : 0 < γ) (h1 : γ < 1) (hn : 5 ≤ n)","theorem score_open_labels (h0 : 0 < γ) (h1 : γ < 1) (hn : 4 ≤ n)"),
 ("N-11","SP01Rules","H","","Theorem 4 (iii), choice at ties need not be symmetric","(hs : ∀ x y, τ x y = τ y x) :","(hs : ∀ x y, τ x y = τ x y) :"),
 ("N-12","SP01Rules","H","","Theorem 4 (iii), the heir may depend on the unit","a.Valid G c i → h (sc t c) i (sa t a) = h c i a\n","a.Valid G c i → h c i a = h c i a\n"),
 ("N-13","SP01Rules","H","","Theorem 4 (iii), nothing is said about ties of two","φ (c.res x) (a.stake x) = φ (c.res y) (a.stake y) → h c i a = τ x y","φ (c.res x) (a.stake x) = φ (c.res y) (a.stake y) → h c i a = x ∨ h c i a = y"),
 ("N-14","SP01Rules","H","","up on positive numbers without a strict part","0 < r' → 0 < x → r' < r → x < x' → φ r' x' < φ r x) ∧ ∀ r r' x x', 0 < r → 0 < x' → r ≤ r'","0 < r' → 0 < x → r' < r → x < x' → φ r' x' ≤ φ r x) ∧ ∀ r r' x x', 0 < r → 0 < x' → r ≤ r'"),
 ("N-15","SP01Offer","H","","a game may leave out offered distributions","q ∈ Q c i a → ∃ a' t, Same a a' ∧ L.tag c i a' t ∧ ∀ k ∈ a.targets, L.lot c i (a', t) k = q k","q ∈ Q c i a → ∃ a' t, Same a a' ∧ L.tag c i a' t ∧ ∀ k ∈ a.targets, L.lot c i (a', t) k = L.lot c i (a', t) k"),
 ("N-16","SP01Offer","H","","a game may add other distributions","L.tag c i a t → ∃ q ∈ Q c i a, ∀ k ∈ a.targets, L.lot c i (a, t) k = q k","L.tag c i a t → ∃ q ∈ (Set.univ : Set (V → ℝ)), ∀ k ∈ a.targets, L.lot c i (a, t) k = q k"),
 ("N-17","SP01Paper","F","W19","rules R2 to R6: boundary five","Guarantee n (sureQ (topH φ)) (tullock γ) ↔ n ≤ 4 :=","Guarantee n (sureQ (topH φ)) (tullock γ) ↔ n ≤ 5 :="),
 ("N-18","SP01Paper","F","W20","rule R11: boundary five","Guarantee n (pickQ φ) (tullock γ) ↔ n ≤ 4 := by","Guarantee n (pickQ φ) (tullock γ) ↔ n ≤ 5 := by"),
 ("N-19","SP01Paper","F","W21","rule R8 with the uniform draw","theorem R8_exists {L : LModel (Fin n)} {r : Fin n → ℝ} (H : Offers propQ L)","theorem R8_exists {L : LModel (Fin n)} {r : Fin n → ℝ} (H : Offers (lotQ unif) L)"),
 ("N-20","SP01Paper","F","W22","rule R7 with the smallest stake","(H : Offers (pickQ fun _ x => x) L) (hf","(H : Offers (pickQ fun _ x => -x) L) (hf"),
 ("N-21","SP01Paper","F","W23","rule R9: open failure from four rulers","theorem R9_open (h0 : 0 < γ) (h1 : γ < 1) (hn : 5 ≤ n ∧ 1 / 2 ≤ γ ∨ 6 ≤ n)","theorem R9_open (h0 : 0 < γ) (h1 : γ < 1) (hn : 4 ≤ n ∧ 1 / 2 ≤ γ ∨ 6 ≤ n)"),
]
# Changes of form that must be ACCEPTED.  They show that a rejection above is due to the content and not to the way the change is written.
SAME=[
 ("C07-4 typed","SR06F","the field of C07-4 with explicit types and its original content","  tag : ∀ c i a, a.Valid L.G c i → ∃ t, L.tag c i a t","  tag : ∀ (c : Config V) (i : V) (a : Attack V), a.Valid L.G c i → ∃ t, L.tag c i a t"),
 ("N-6 typed","SP01Back","the hypothesis of N-6 with an explicit type and its original content","    (ne : ∀ c', Good c' → c'.active.card < c.active.card → (EqS L c' ∅).Nonempty) : (∃ σ, IsSPE L (c, P) σ)","    (ne : ∀ c' : Config V, Good c' → c'.active.card < c.active.card → (EqS L c' ∅).Nonempty) : (∃ σ, IsSPE L (c, P) σ)"),
]
# A change that Lean does not understand (the types of the bound variables cannot be found).  It must be reported as such and not as a rejection.
FORM='CHANGED TEXT NOT UNDERSTOOD'
UNTYPED=[("C07-4 untyped","SR06F","H","","the change of C07-4 without types","  tag : ∀ c i a, a.Valid L.G c i → ∃ t, L.tag c i a t","  tag : ∀ c i a, a.Valid L.G c i → True")]
mods={os.path.basename(f)[:-5]:open(f,encoding='utf-8').read() for f in glob.glob(os.path.join(src,'*.lean'))}
imp={m:[x for x in re.findall(r'^import (\S+)',s,re.M) if x in mods] for m,s in mods.items()}
def below(m,memo={}):
    if m not in memo:
        s={m}
        for x in imp[m]: s|=below(x)
        memo[m]=s
    return memo[m]
order=sorted(mods,key=lambda m:(len(below(m)),m))
OPT=["-DmaxHeartbeats=400000","-DautoImplicit=false","-Dlinter.unusedSectionVars=false"]
def lean_run(d,mod,text):
    p=os.path.join(d,mod+'.lean');open(p,'w',encoding='utf-8').write(text);t=time.time()
    try: r=subprocess.run([lean,*OPT,'-o',os.path.join(d,mod+'.olean'),p],env={**os.environ,'LEAN_PATH':d+':'+lp,'LEAN_NUM_THREADS':'2'},capture_output=True,text=True,timeout=1500,cwd=d)
    except subprocess.TimeoutExpired: return None,[],time.time()-t
    m=re.split(r'(?m)^(?=\S+\.lean:\d+:\d+: )',(r.stdout+r.stderr).replace(d+'/',''))
    e=[re.sub(r'\s+',' ',b).strip() for b in m if re.match(r'\S+:\d+:\d+: error',b)]
    return r.returncode,e,time.time()-t
def control(mod):
    d=os.path.join(out,'control-'+mod);os.makedirs(d,exist_ok=True);rc,e,t=lean_run(d,mod,mods[mod]);shutil.rmtree(d)
    return mod,rc,e,t
def same(c):
    cid,mod,what,a,b=c;s=mods[mod]
    if s.count(a)!=1: return c,1,['pattern %d times'%s.count(a)],0
    d=os.path.join(out,'same-'+cid.replace(' ','-'));os.makedirs(d,exist_ok=True);rc,e,t=lean_run(d,mod,s.replace(a,b));shutil.rmtree(d)
    return c,rc,e,t
def inside(s,a,b,e):
    """Is the first error inside the changed text itself?  Then Lean has not understood the change, and the rejection says nothing about the proof."""
    q=re.match(r'\S+\.lean:(\d+):(\d+): ',e);L=s.replace(a,b).split('\n');k=sum(len(l)+1 for l in L[:int(q[1])-1])+int(q[2]);i=s.index(a)
    return i<=k<i+len(b)
def case(c):
    cid,mod,kind,ev,what,a,b=c;s=mods[mod]
    if s.count(a)!=1: return c,'pattern %d times'%s.count(a),'','',0
    d=os.path.join(out,cid);os.makedirs(d,exist_ok=True);T=0
    todo=[mod]+[m for m in order if m!=mod and mod in below(m)]
    res='ACCEPTED by all %d modules'%len(todo);where=err=''
    for m in todo:
        rc,e,t=lean_run(d,m,s.replace(a,b) if m==mod else mods[m]);T+=t
        if rc is None: res='TIMEOUT';where=m;break
        if rc:
            res='rejected' if e else 'FAILED WITHOUT A LEAN ERROR';where=m;err=e[0] if e else ''
            if e and m==mod and inside(s,a,b,e[0]): res=FORM
            break
    shutil.rmtree(d);return c,res,where,err,T
if __name__=='__main__':
    os.makedirs(out,exist_ok=True);bad=0
    with ThreadPoolExecutor(jobs) as ex:
        for mod,rc,e,t in ex.map(control,dict.fromkeys(c[1] for c in CASES)):
            print(f"control\t{mod}\t{'accepted' if rc==0 else 'REJECTED '+(e[0] if e else '')}\t{t:.0f} s",flush=True);bad+=rc!=0
        for (cid,mod,what,a,b),rc,e,t in ex.map(same,SAME):
            print(f"same\t{cid}\t{mod}\t{what}\t{'accepted' if rc==0 else 'REJECTED '+(e[0] if e else '')}\t{t:.0f} s",flush=True);bad+=rc!=0
        for (cid,mod,kind,ev,what,a,b),res,where,err,t in ex.map(case,CASES):
            err=err[:400]
            print(f"case\t{cid}\t{mod}\t{kind}\t{what}\t{res}\t{where}\t{t:.0f} s\t{err}\t{ev}",flush=True);bad+=res!='rejected'
        for (cid,mod,kind,ev,what,a,b),res,where,err,t in ex.map(case,UNTYPED):
            print(f"form\t{cid}\t{mod}\t{what}\t{res}\t{t:.0f} s\t{err[:400]}",flush=True);bad+=res!=FORM
    print(f"summary: {len(CASES)} cases ({sum(c[2]=='F' for c in CASES)} F, {sum(c[2]=='H' for c in CASES)} H), {len(dict.fromkeys(c[1] for c in CASES))} controls, {len(SAME)} changes of form, {len(UNTYPED)} change that is not understood, problems {bad}")
    sys.exit(1 if bad else 0)
