import Submission.StarWindowPreprocessReturned
import Submission.StarWindowSampleLaw

/-! # The actual two-return experiment for a fixed passing original sample

The original atomization is frozen BEFORE these two history draws. The law
contains every history, not a normalized subset of bounded histories. A
passing supported history computes its physical returned family directly.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
open scoped BigOperators Classical
noncomputable section
namespace StarWindowPreprocess
open FiniteLaw StarWindowFiniteKernel
open StarWindowAtom StarWindowAtom.Prepared StarWindowSource StarWindowColor StarWindowReturn
open StarWindowSample StarWindowCutoff
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {Ω P : Finset V} (D : ScaleData)
variable (Q : StarWindow.ScaledFullStarPreparation G Ω P D.h StarWindow.plannedRetuning)

abbrev OriginalAtoms (z : V → Bool) :=
  Atomization G (selectedSet z) (retainedCross G (selectedSet z) (exceptions G Q) (home G Q))
    (reservationRow G (selectedSet z) (exceptions G Q) (home G Q)) (spokeClass (exceptions G Q) (home G Q))

/-- Deterministic original partition, chosen before either return history. -/
theorem exists_original_atoms (T : Gates D) (hN : Ω.card = D.N) (hP : P ⊆ Ω)
    (hclosed : ∀ v ∈ P, ∀ w, G.Adj v w → w ∈ Ω) (heven : PhysicalGraph.EvenGraph G)
    (z : V → Bool) (hz : 0 < (law (anchors G Q)).weight z) (hp : Passing G D Q z) :
    Nonempty (OriginalAtoms G D Q z) := by
  have hcard : 0 < (selectedSet z).card := by
    have hc : 0 < ((selectedSet z).card : ℝ) :=
      lt_of_lt_of_le (by positivity [p_pos,N_pos T]) hp.size_lower
    exact_mod_cast hc
  letI : Nonempty V := ⟨(Finset.card_pos.mp hcard).choose⟩
  have tests := originalTests G D Q T hN hP hclosed z hz hp
  exact Prepared.exists_atomization G Q hP hclosed heven (selectedSet z) tests.selected_anchors
    (p := p) (s := D.s) (by norm_num [p]) (reservation_margin T) (by
      intro v hv
      have hs := tests.internal_scalar v
      have hd : oldDegree G Q v ≤ (internalRow G (home G Q) v).card := by
        unfold oldDegree
        apply Nat.cast_le.mpr
        apply Finset.card_le_card
        intro w hw
        obtain ⟨ha,hh⟩ := (mem_internalRow _ _ _ _).mp hw
        exact (mem_internalRow _ _ _ _).mpr ⟨ha.1,hh⟩
      have hm := mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*p by positivity [p_pos])
      linarith)

namespace ReturnExperiment
variable (z : V → Bool) (B : OriginalAtoms G D Q z)
variable (hhost : ∀ v ∈ selectedSet z, ∃ j, home G Q v = some j) (fallback : V)

abbrev NormalHistory := History V (Roster.size (Assembly.normal G (anchors G Q) (selectedSet z) (exceptions G Q) (home G Q) B))
abbrev ExceptionalHistory := History V (Roster.size (Assembly.exceptional G (anchors G Q) (selectedSet z) (exceptions G Q) (home G Q) B))
abbrev Outcome := NormalHistory G D Q z B × ExceptionalHistory G D Q z B

def normalLaw : Distribution (NormalHistory G D Q z B) :=
  historyLaw (Assembly.normalKernel G (anchors G Q) (selectedSet z) (exceptions G Q) (home G Q) B fallback) _
def exceptionalLaw : Distribution (ExceptionalHistory G D Q z B) :=
  historyLaw (Assembly.exceptionalKernel G (anchors G Q) (selectedSet z) (exceptions G Q) (home G Q) B hhost fallback) _

/-- Independent random seeds for the two real adaptive roster laws; requests
WITHIN either law are not declared independent. -/
def returnLaw : Distribution (Outcome G D Q z B) :=
  joint (normalLaw G D Q z B fallback) (fun _ => exceptionalLaw G D Q z B hhost fallback)

def Pass (r : Outcome G D Q z B) : Prop :=
  (0 < (normalLaw G D Q z B fallback).weight r.1) ∧
  (0 < (exceptionalLaw G D Q z B hhost fallback).weight r.2) ∧
  (∀ y ∈ anchors G Q, (targetCount r.1 y : ℝ) ≤ D.Bret) ∧
  (∀ y ∈ anchors G Q, (targetCount r.2 y : ℝ) ≤ D.Bret)

def run (r : Outcome G D Q z B) (hr : Pass G D Q z B hhost fallback r) :
    Assembly.Run G (anchors G Q) (selectedSet z) (exceptions G Q) (home G Q) B hhost fallback :=
  ⟨r.1,hr.1,r.2,hr.2.1⟩

variable (tests : OriginalTests G (anchors G Q) (selectedSet z) (exceptions G Q) (home G Q)
  p D.t D.s D.d0 D.h D.q (oldDegree G Q) (refDegree G Q z))

/-- The physical output is a function of the actual return outcome, with no
color choice or future-event dependence. -/
def output (r : Outcome G D Q z B) (hr : Pass G D Q z B hhost fallback r) : Returned G D Q z := by
  let R := run G D Q z B hhost fallback r hr
  let F₀ := R.frozen tests.exceptions_disjoint tests.selected_anchors
  let F := F₀.enumerate
  refine {
    atoms := B
    size := Fintype.card (Assembly.kept G (anchors G Q) (selectedSet z) (exceptions G Q) (home G Q) B)
    family := F
    geometry := F₀.enumerate_geometry (R.frozen_geometry tests.exceptions_disjoint tests.selected_anchors)
    fresh := F₀.enumerate_fresh (R.frozen_fresh tests.exceptions_disjoint tests.selected_anchors)
    normal_load := ?_
    exceptional_load := ?_
    original_coverage := ?_
    atom_range := ?_ }
  · intro y hy
    have hc := R.normal_returned_count tests.exceptions_disjoint tests.selected_anchors y
    have hc' : ((F₀.returnedCount F₀.sharedList y) : ℝ) ≤ (targetCount r.1 y : ℝ) := by exact_mod_cast hc
    simpa only [F,F₀.enumerate_normalCount] using hc'.trans (hr.2.2.1 y hy)
  · intro y hy
    have hc := R.exceptional_returned_count tests.exceptions_disjoint tests.selected_anchors y
    have hc' : ((F₀.returnedCount F₀.exceptionalList y) : ℝ) ≤ (targetCount r.2 y : ℝ) := by exact_mod_cast hc
    simpa only [F,F₀.enumerate_exceptionalCount] using hc'.trans (hr.2.2.2 y hy)
  · intro e he
    exact (F₀.reindex_edge_coverage (Fintype.equivFin _).symm e).trans
      (R.original_edge_coverage tests.exceptions_disjoint tests.selected_anchors e he)
  · intro a
    constructor
    · rintro ⟨i,hi⟩
      have hm := ((Fintype.equivFin _).symm i).property
      exact hi ▸ hm
    · intro ha
      let K := Assembly.kept G (anchors G Q) (selectedSet z) (exceptions G Q) (home G Q) B
      let e := Fintype.equivFin K
      refine ⟨e ⟨a,ha⟩,?_⟩
      change (e.symm (e ⟨a,ha⟩)).val = a
      rw [Equiv.symm_apply_apply]

include tests in
/-- Support-sized finite receiver union for both actual return history laws. -/
theorem failure (hAN : (anchors G Q).card ≤ D.N) :
    (returnLaw G D Q z B hhost fallback).prob (fun r => ¬Pass G D Q z B hhost fallback r) ≤
      2 * (D.N : ℝ) * Real.exp (-D.s) := by
  let mu := normalLaw G D Q z B fallback
  let nu := exceptionalLaw G D Q z B hhost fallback
  let Nbad := fun r : NormalHistory G D Q z B => ∃ y ∈ anchors G Q, D.Bret < (targetCount r y : ℝ)
  let Xbad := fun r : ExceptionalHistory G D Q z B => ∃ y ∈ anchors G Q, D.Bret < (targetCount r y : ℝ)
  have hN : mu.prob Nbad ≤ ((anchors G Q).card : ℝ) * Real.exp (-D.s) := by
    apply (prob_union_le mu (anchors G Q) _).trans
    calc
      _ ≤ ∑ _y ∈ anchors G Q, Real.exp (-D.s) := by
        apply Finset.sum_le_sum
        intro y hy
        exact Assembly.normal_target_tail G (anchors G Q) (selectedSet z) (exceptions G Q) (home G Q)
          B fallback tests.selected_anchors y (tests.normal_source y hy)
      _ = _ := by simp
  have hX : nu.prob Xbad ≤ ((anchors G Q).card : ℝ) * Real.exp (-D.s) := by
    apply (prob_union_le nu (anchors G Q) _).trans
    calc
      _ ≤ ∑ _y ∈ anchors G Q, Real.exp (-D.s) := by
        apply Finset.sum_le_sum
        intro y hy
        obtain ⟨i,hi⟩ := tests.anchors_hosted y hy
        exact Assembly.exceptional_target_tail G (anchors G Q) (selectedSet z) (exceptions G Q) (home G Q)
          B hhost fallback tests.selected_anchors tests.p_nonneg tests.t_nonneg tests.s_nonneg i y hi
          (tests.exceptional_source i y hy hi)
      _ = _ := by simp
  have hm : (returnLaw G D Q z B hhost fallback).prob (fun r => ¬Pass G D Q z B hhost fallback r) ≤
      (joint mu (fun _ => nu)).prob (fun r => Nbad r.1 ∨ Xbad r.2) := by
    apply prob_mono_support
    intro r hr hn
    have hp := (nonneg_mul_pos_iff (mu.nonneg r.1) (nu.nonneg r.2)).mp hr
    by_contra hb
    simp only [not_or] at hb
    apply hn
    exact ⟨hp.1,hp.2,
      fun y hy => le_of_not_gt (fun hbad => hb.1 ⟨y,hy,hbad⟩),
      fun y hy => le_of_not_gt (fun hbad => hb.2 ⟨y,hy,hbad⟩)⟩
  have hf := prob_joint_fst_event mu (fun _ => nu) Nbad
  have hs : (joint mu (fun _ => nu)).prob (fun r => Xbad r.2) = nu.prob Xbad := by
    rw [prob_joint]
    exact expect_const mu (nu.prob Xbad)
  have hu := prob_or_le (joint mu (fun _ => nu)) (fun r => Nbad r.1) (fun r => Xbad r.2)
  rw [hf,hs] at hu
  have horder : ((anchors G Q).card : ℝ) ≤ D.N := by exact_mod_cast hAN
  have hscalar := mul_le_mul_of_nonneg_right horder (Real.exp_pos (-D.s)).le
  linarith
end ReturnExperiment
end StarWindowPreprocess
