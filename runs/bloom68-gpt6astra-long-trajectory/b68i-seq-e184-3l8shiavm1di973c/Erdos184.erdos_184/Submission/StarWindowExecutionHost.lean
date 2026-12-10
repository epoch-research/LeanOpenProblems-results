import Submission.StarWindowExecutionCommitted
import Submission.StarWindowDietData

/-!
# Constructed adaptive whole-host experiment

For an actual fixed outside system at every color, this file constructs ALL
kernels on the unused reference and applies the inclusive M6 theorem. There
is no local-law, edge-envelope, mean, or favorable-host premise. The selected
complete history has actual cycles with pairwise disjoint reference edges.
Only that history is selected after the unconditioned expectation bound.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 0
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowExecution
open SimpleGraph FiniteLaw StarWindow StarWindowMatrix StarWindowGraphMatrix StarWindowSweep
open StarWindowRouting StarWindowLocal StarWindowCutoff
variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
variable {R : SimpleGraph V} [DecidableRel R.Adj] {G : SimpleGraph A} [DecidableRel G.Adj]
variable (C : GraphCopy R G) (S : ScaleData) (n : ℕ)
variable (I : ℕ → Type*) [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]

/-- A frozen actual host input: paths, full-color diets, and the single
complete endpoint source. No probabilistic or geometric output is a field. -/
structure FrozenHost where
  paths : ∀ j, PathSystem G (I j)
  terminals : ℕ → Finset V
  shadows : ℕ → Finset V
  gates : Gates S
  connected : R.Connected
  order : Fintype.card V ≤ S.N
  minimum : ∀ v, S.dStar ≤ (R.degree v : ℝ)
  gap : HasGap R S.lambdaStar
  slots : n ≤ S.Q
  diet : ∀ j < n, StarWindowDiet.Control R (terminals j) (shadows j)
  outside : ∀ j < n, StarWindowClosureLaw.Outside (T := terminals j) (D := shadows j) C (paths j)
  source : ∀ v, (frozenEndpointCount (Finset.range n) terminals v : ℝ) / R.degree v ≤ 5 * p

namespace FrozenHost
variable {C S n I} (F : FrozenHost C S n I)
abbrev Outcome (_F : FrozenHost C S n I) := ClosureOutcome G V

def increment := graphIncrement R F.gates.lambdaStar_pos F.gap (Prod.snd : F.Outcome → SimpleGraph V)
def J := committed R F.gates.lambdaStar_pos F.gap (Prod.snd : F.Outcome → SimpleGraph V)
def LegalPast := Legal R F.gates.lambdaStar_pos F.gap (Prod.snd : F.Outcome → SimpleGraph V)

/-- Current committed-energy control is proved from the inclusive past test. -/
theorem localData (j : ℕ) (hj : j < n) (h : History F.Outcome j) (hh : F.LegalPast j h) :
    LocalData R (F.J j h) (F.terminals j) (F.shadows j) S.N S.dStar S.lambdaStar S.g S.kStar := by
  apply localData_of_cutoff R (F.J j h) F.gates (F.terminals j) (F.shadows j)
    F.connected (by exact_mod_cast F.order) F.minimum F.gap
    (F.diet j hj).disjoint (F.diet j hj).row (F.diet j hj).spectral
  · exact (F.diet j hj).column
  · exact committed_energy R F.gates.lambdaStar_pos F.gap Prod.snd j h hh

/-- Every legal earlier history invokes a NEW local S* law on R minus its
actual committed edge union. There is no conditioning on any future success. -/
def localKernel (j : ℕ) (hj : j < n) (h : History F.Outcome j) (hh : F.LegalPast j h) :=
  StarWindowClosureLaw.localLaw C (F.paths j) (F.localData j hj h hh) (F.outside j hj)

/-- Stopped/irrelevant histories use a normalized literal empty outcome. -/
def kernel (j : ℕ) (h : History F.Outcome j) : Distribution F.Outcome :=
  if hj : j < n then
    if hh : F.LegalPast j h then (F.localKernel j hj h hh).law
    else Distribution.pointMass (⊥,⊥)
  else Distribution.pointMass (⊥,⊥)

lemma kernel_at_legal (j : ℕ) (hj : j < n) (h : History F.Outcome j) (hh : F.LegalPast j h) :
    F.kernel j h = (F.localKernel j hj h hh).law := by simp only [kernel, dif_pos hj, dif_pos hh]

lemma supported (j : ℕ) (hj : j < n) (h : History F.Outcome j) (hh : F.LegalPast j h)
    (o : F.Outcome) (ho : 0 < (F.kernel j h).weight o) :
    ClosureValid (J := F.J j h) C (F.paths j) (F.shadows j) o := by
  rw [F.kernel_at_legal j hj h hh] at ho
  exact (F.localKernel j hj h hh).supported o ho

lemma bounded_supported (j : ℕ) (hj : j < n) (h : History F.Outcome j) (hh : F.LegalPast j h)
    (o : F.Outcome) (ho : 0 < (F.kernel j h).weight o) : boundedGraph R o.2 = o.2 := by
  have hv := F.supported j hj h hh o ho
  exact boundedGraph_eq R o.2 (hv.unused.trans sdiff_le) hv.degree

/-- Fixed observable sanitization does not alter any positive local outcome. -/
lemma marginal (j : ℕ) (hj : j < n) (h : History F.Outcome j) (hh : F.LegalPast j h)
    (a b : V) (hab : R.Adj a b) :
    (F.kernel j h).prob (fun o => (boundedGraph R o.2).Adj a b) ≤
      endpointTariff R (F.terminals j) (bridgeBulk S) a b := by
  have hm : (F.kernel j h).prob (fun o => (boundedGraph R o.2).Adj a b) ≤
      (F.kernel j h).prob (fun o => o.2.Adj a b) := by
    apply StarWindowFiniteKernel.prob_mono_support
    intro o ho he
    rwa [F.bounded_supported j hj h hh o ho] at he
  apply hm.trans
  rw [F.kernel_at_legal j hj h hh, ← edgeRate_cutoff R S (F.terminals j) a b]
  exact (F.localKernel j hj h hh).marginal a b hab

/-- All numerical M6 inputs are discharged by the once-fixed cutoff gates.
The complete frozen source is used only once across BOTH palettes. -/
theorem exists_complete : ∃ h : History F.Outcome n,
    0 < (StarWindowMatrix.historyLaw F.kernel n).weight h ∧
    CompleteVisit F.increment ((1/8 : ℝ) • 1) n h ∧
    Loewner (partialSum F.increment n h)
      ((320 * p + n * bridgeBulk S + 1/16) • 1) := by
  apply exists_complete_host_of_frozen_source R F.gates.lambdaStar_pos F.gap
    F.gates.g_pos (reference_window_risk (D := S) le_rfl) p_pos.le bridgeBulk_nonneg
    F.kernel (fun _ _ o => boundedGraph R o.2) (fun j _ => F.terminals j) F.terminals n
  · intro j _ _
    exact Finset.Subset.refl _
  · exact F.source
  · intro j hj h hh o v
    exact boundedGraph_degree R o.2 v
  · intro j hj h hh o ho
    exact boundedGraph_le R o.2
  · intro j hj h hh a b hab
    exact F.marginal j hj h hh a b hab
  · exact complete_compensator_small F.gates F.slots
  · exact host_polynomial_gate F.gates F.order F.slots

/-- Literal support certificates for every included local draw. This is an
OUTPUT predicate of the constructed experiment, never a kernel premise. -/
def ValidPrefix : (j : ℕ) → History F.Outcome j → Prop
  | 0, _ => True
  | j+1, h => ValidPrefix j (Fin.init h) ∧
      ClosureValid (J := F.J j (Fin.init h)) C (F.paths j) (F.shadows j) (h (Fin.last j))

lemma validPrefix_of_complete (j : ℕ) (hj : j ≤ n) (h : History F.Outcome j)
    (hp : 0 < (StarWindowMatrix.historyLaw F.kernel j).weight h)
    (hc : CompleteVisit F.increment ((1/8 : ℝ) • 1) j h) : F.ValidPrefix j h := by
  induction j with
  | zero => trivial
  | succ j ih =>
    rw [← StarWindowFiniteKernel.historyLaw_eq_matrix_history] at hp
    obtain ⟨hprev,hlast⟩ := StarWindowFiniteKernel.historyLaw_pos_init F.kernel j h hp
    rw [StarWindowFiniteKernel.historyLaw_eq_matrix_history] at hprev
    exact ⟨ih (by omega) (Fin.init h) hprev hc.1,
      F.supported j (by omega) (Fin.init h) hc.2 (h (Fin.last j)) hlast⟩

lemma validPrefix_bounded (j : ℕ) (h : History F.Outcome j) (hv : F.ValidPrefix j h)
    (i : Fin j) : boundedGraph R (h i).2 = (h i).2 := by
  induction j with
  | zero => exact i.elim0
  | succ j ih =>
    refine Fin.lastCases ?_ (fun k => ?_) i
    · exact boundedGraph_eq R _ (hv.2.unused.trans sdiff_le) hv.2.degree
    · exact ih (Fin.init h) hv.1 k

lemma validPrefix_valid (j : ℕ) (h : History F.Outcome j) (hv : F.ValidPrefix j h)
    (i : Fin j) : ClosureValid (J := (⊥ : SimpleGraph V)) C (F.paths i) (F.shadows i) (h i) := by
  induction j with
  | zero => exact i.elim0
  | succ j ih =>
    refine Fin.lastCases ?_ (fun k => ?_) i
    · exact { hv.2 with unused := fun _ _ he => ⟨(hv.2.unused he).1, fun h => h.elim⟩ }
    · exact ih (Fin.init h) hv.1 k

/-- R minus J gives genuine cross-color edge-disjointness, not an assumption
that the separately selected successful local cycles happen to be disjoint. -/
theorem validPrefix_disjoint (j : ℕ) (h : History F.Outcome j)
    (hv : F.ValidPrefix j h) (hc : CompleteVisit F.increment ((1/8 : ℝ) • 1) j h) :
    Pairwise fun a b : Fin j => Disjoint (h a).2.edgeSet (h b).2.edgeSet := by
  induction j with
  | zero => intro i; exact i.elim0
  | succ j ih =>
    have hd := ih (Fin.init h) hv.1 hc.1
    have hlast (i : Fin j) : Disjoint (h i.castSucc).2.edgeSet (h (Fin.last j)).2.edgeSet := by
      apply Set.disjoint_left.mpr
      intro e he hi
      induction e using Sym2.ind with | _ a b =>
        have hmem := complete_mem_committed R F.gates.lambdaStar_pos F.gap
          (Prod.snd : F.Outcome → SimpleGraph V) j (Fin.init h) hc.1 i
        rw [F.validPrefix_bounded j (Fin.init h) hv.1 i] at hmem
        exact (hv.2.unused hi).2 (hmem he)
    intro a b
    refine Fin.lastCases ?_ (fun a => ?_) a
    · refine Fin.lastCases ?_ (fun b => ?_) b
      · intro hab; exact (hab rfl).elim
      · intro _; exact (hlast b).symm
    · refine Fin.lastCases ?_ (fun b => ?_) b
      · intro _; exact hlast a
      · intro hab; exact hd (fun he => hab (congrArg Fin.castSucc he))

/-- A successful COMPLETE host visit with all physical output and unused-edge
certificates. Its probability is not renormalized or reused at the next host. -/
theorem exists_complete_physical : ∃ h : History F.Outcome n,
    0 < (StarWindowMatrix.historyLaw F.kernel n).weight h ∧
    CompleteVisit F.increment ((1/8 : ℝ) • 1) n h ∧
    F.ValidPrefix n h ∧
    (∀ i : Fin n, ClosureValid (J := (⊥ : SimpleGraph V)) C (F.paths i) (F.shadows i) (h i)) ∧
    (Pairwise fun i j : Fin n => Disjoint (h i).2.edgeSet (h j).2.edgeSet) ∧
    Loewner (partialSum F.increment n h) ((320 * p + n * bridgeBulk S + 1/16) • 1) := by
  obtain ⟨h,hp,hc,hb⟩ := F.exists_complete
  have hv := F.validPrefix_of_complete n le_rfl h hp hc
  exact ⟨h,hp,hc,hv,F.validPrefix_valid n h hv,F.validPrefix_disjoint n h hv hc,hb⟩
end FrozenHost
end StarWindowExecution
