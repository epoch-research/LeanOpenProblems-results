import Submission.StarWindowRoutingSubgraph
import Submission.StarWindowFiniteKernelMatrixBridge

/-!
# Actual committed edge unions at all host histories

The observable is a fixed graph function on the finite outcome alphabet.
Invalid zero-support graphs are replaced by the empty graph; it does not
condition any probability law. The committed graph is the literal union of
whole included draws, including the first crossing draw. Its energy is
bounded by the inclusive stopped sum even at unreachable histories.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowExecution
open SimpleGraph Matrix StarWindow StarWindowMatrix StarWindowGraphMatrix StarWindowSweep
variable {V O : Type*} [Fintype V] [DecidableEq V]

/-- Fixed-alphabet sanitization, before any probability law is evaluated. -/
def boundedGraph (R A : SimpleGraph V) : SimpleGraph V :=
  if A ≤ R ∧ ∀ v, A.degree v ≤ 2 then A else ⊥

lemma boundedGraph_eq (R A : SimpleGraph V) (hsub : A ≤ R) (hdeg : ∀ v, A.degree v ≤ 2) :
    boundedGraph R A = A := if_pos ⟨hsub,hdeg⟩

lemma boundedGraph_le (R A : SimpleGraph V) : boundedGraph R A ≤ R := by
  unfold boundedGraph
  split_ifs with h
  · exact h.1
  · exact bot_le

lemma boundedGraph_degree (R A : SimpleGraph V) (v : V) : (boundedGraph R A).degree v ≤ 2 := by
  by_cases h : A ≤ R ∧ ∀ v, A.degree v ≤ 2
  · rw [boundedGraph_eq R A h.1 h.2]
    exact h.2 v
  · have he : boundedGraph R A = ⊥ := if_neg h
    rw [he]
    simp

@[simp] lemma boundedGraph_bot (R : SimpleGraph V) : boundedGraph R ⊥ = ⊥ := by
  unfold boundedGraph
  split_ifs <;> rfl

lemma energy_sup_le (A B : SimpleGraph V) (f : V → ℝ) :
    energy (A ⊔ B) f ≤ energy A f + energy B f := by
  have hp (v w : V) : edgeEnergy (A ⊔ B) f v w ≤ edgeEnergy A f v w + edgeEnergy B f v w := by
    by_cases ha : A.Adj v w <;> by_cases hb : B.Adj v w <;>
      simp [edgeEnergy, ha, hb, sq_nonneg]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun v _ =>
    Finset.sum_le_sum (s := Finset.univ) fun w _ => hp v w
  simp only [Finset.sum_add_distrib] at hs
  unfold energy starEnergy
  linarith

lemma laplacian_sup_le (A B : SimpleGraph V) :
    Loewner ((A ⊔ B).lapMatrix ℝ) (A.lapMatrix ℝ + B.lapMatrix ℝ) := by
  apply (loewner_iff_quadratic (SimpleGraph.posSemidef_lapMatrix ℝ _).isHermitian
    ((SimpleGraph.posSemidef_lapMatrix ℝ A).isHermitian.add
      (SimpleGraph.posSemidef_lapMatrix ℝ B).isHermitian)).mpr
  intro f
  simp only [Matrix.add_mulVec, dotProduct_add, ← energy_eq_dotProduct]
  exact energy_sup_le A B f

variable (R : SimpleGraph V) [DecidableRel R.Adj] {gamma : ℝ}
variable (hg : 0 < gamma) (hgap : HasGap R gamma)

/-- The fixed coordinate observable has no varying decision-instance argument. -/
def white (A : SimpleGraph V) : Matrix V V ℝ := whitenedLaplacian R hg hgap A

@[simp] lemma whitened_bot : white R hg hgap ⊥ = 0 := by
  have hz : Matrix.of (-(fun _ _ : V => (0 : ℝ))) = (0 : Matrix V V ℝ) := by
    ext v w
    simp
  simp [white, whitenedLaplacian, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
    SimpleGraph.adjMatrix, hz]

lemma whitened_sup_le (A B : SimpleGraph V) :
    Loewner (white R hg hgap (A ⊔ B))
      (white R hg hgap A + white R hg hgap B) := by
  have hh := loewner_conjugate (laplacian_sup_le A B) (gauge R hg hgap)
  simp only [Matrix.mul_add, Matrix.add_mul] at hh
  unfold white whitenedLaplacian
  convert hh using 1 <;> congr!

variable (graph : O → SimpleGraph V)

def graphIncrement (_n : ℕ) (_h : History O _n) (o : O) : Matrix V V ℝ :=
  white R hg hgap (boundedGraph R (graph o))

/-- The active test is measured before the WHOLE next color is drawn. -/
def Legal (n : ℕ) (h : History O n) : Prop :=
  Loewner (stoppedSum (graphIncrement R hg hgap graph) ((1/8 : ℝ) • 1) n h) ((1/8 : ℝ) • 1)

/-- A graph union, not a sum of edge multiplicities or of future successes. -/
def committed : (n : ℕ) → History O n → SimpleGraph V
  | 0, _ => ⊥
  | n+1, h => if Legal R hg hgap graph n (Fin.init h)
      then committed n (Fin.init h) ⊔ boundedGraph R (graph (h (Fin.last n)))
      else committed n (Fin.init h)

lemma committed_le (n : ℕ) (h : History O n) : committed R hg hgap graph n h ≤ R := by
  induction n with
  | zero => exact bot_le
  | succ n ih =>
    unfold committed
    split_ifs
    · exact sup_le (ih (Fin.init h)) (boundedGraph_le _ _)
    · exact ih (Fin.init h)

/-- The graph inequality is valid at EVERY history, including null histories.
Overlapping raw increments only make their matrix sum larger. -/
lemma committed_stopped_le (n : ℕ) (h : History O n) :
    Loewner (white R hg hgap (committed R hg hgap graph n h))
      (stoppedSum (graphIncrement R hg hgap graph) ((1/8 : ℝ) • 1) n h) := by
  induction n with
  | zero =>
    rw [committed, stoppedSum, whitened_bot]
    exact loewner_refl _
  | succ n ih =>
    rw [committed, stoppedSum]
    by_cases hh : Legal R hg hgap graph n (Fin.init h)
    · simp only [Legal] at hh ⊢
      simp only [if_pos hh]
      exact loewner_trans (whitened_sup_le R hg hgap _ _)
        (loewner_add (ih (Fin.init h)) (loewner_refl _))
    · simp only [Legal] at hh ⊢
      simp only [if_neg hh, add_zero]
      exact ih (Fin.init h)

/-- This is the actual committed-energy input to the newly constructed S* law. -/
lemma committed_energy (n : ℕ) (h : History O n) (hh : Legal R hg hgap graph n h) :
    ∀ f, energy (committed R hg hgap graph n h) f ≤ (1/8 : ℝ) * energy R f :=
  (whitenedLaplacian_le_iff R hg hgap _ (by norm_num)).mp
    (loewner_trans (committed_stopped_le R hg hgap graph n h) hh)

/-- On a complete history, every previous raw connector belongs to J. -/
lemma complete_mem_committed (n : ℕ) (h : History O n)
    (hc : CompleteVisit (graphIncrement R hg hgap graph) ((1/8 : ℝ) • 1) n h)
    (i : Fin n) : boundedGraph R (graph (h i)) ≤ committed R hg hgap graph n h := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [committed, if_pos (show Legal R hg hgap graph n (Fin.init h) from hc.2)]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact le_sup_right
    · exact (ih (Fin.init h) hc.1 j).trans le_sup_left

/-- After the first crossing there are no further committed edges. -/
lemma committed_after_crossing (n : ℕ) (h : History O n) (o : O)
    (hh : ¬ Legal R hg hgap graph n h) :
    committed R hg hgap graph (n+1) (Fin.snoc h o) = committed R hg hgap graph n h := by
  simp only [committed, Fin.init_snoc, if_neg hh]
end StarWindowExecution
