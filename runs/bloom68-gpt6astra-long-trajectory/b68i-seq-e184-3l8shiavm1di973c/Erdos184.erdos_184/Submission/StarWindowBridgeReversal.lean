import Submission.StarWindowBridgeTrace

/-!
# Pathwise current-degree time reversal

The reciprocal terminal factor cancels the telescoping CURRENT degree ratio.
The normalizer and the entire finite bridge law are consequently reversible.
-/

set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowBridge
open StarWindowMixing
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (B : SimpleGraph V) [DecidableRel B.Adj]

/-- Reverse all recorded vertices, including both endpoints. -/
def reverseTrace {n : ℕ} (w : Trace V n) : Trace V n := fun i => w i.rev

@[simp] lemma reverseTrace_zero {n : ℕ} (w : Trace V n) :
    reverseTrace w 0 = w (Fin.last n) := by simp [reverseTrace]

@[simp] lemma reverseTrace_last {n : ℕ} (w : Trace V n) :
    reverseTrace w (Fin.last n) = w 0 := by simp [reverseTrace]

@[simp] lemma reverseTrace_reverse {n : ℕ} (w : Trace V n) :
    reverseTrace (reverseTrace w) = w := by funext i; simp [reverseTrace]

def reverseEquiv (n : ℕ) : Trace V n ≃ Trace V n where
  toFun := reverseTrace
  invFun := reverseTrace
  left_inv := reverseTrace_reverse
  right_inv := reverseTrace_reverse

lemma reverseTrace_cons {n : ℕ} (a : V) (w : Trace V n) :
    reverseTrace (Fin.cons a w) = Fin.snoc (reverseTrace w) a := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [reverseTrace, Fin.rev_last, Fin.cons_zero, Fin.snoc_last]
  · simp only [reverseTrace, Fin.rev_castSucc, Fin.cons_succ, Fin.snoc_castSucc]

lemma pathWeight_snoc {n : ℕ} (w : Trace V n) (a : V) :
    pathWeight B (Fin.snoc w a) = pathWeight B w * transition B (w (Fin.last n)) a := by
  unfold pathWeight
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.succ_castSucc, Fin.snoc_castSucc]
  congr 2
  change (Fin.snoc w a : Trace V (n + 1)) (Fin.last (n + 1)) = a
  simp only [Fin.snoc_last]

/-- The telescoping degree identity holds for each literal trace, even if its weight is zero. -/
theorem pathWeight_balance (hpos : ∀ v, 0 < B.degree v) (n : ℕ) (w : Trace V n) :
    degree B (w 0) * pathWeight B w =
      degree B (w (Fin.last n)) * pathWeight B (reverseTrace w) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hc : w = Fin.cons (w 0) (Fin.tail w) := (Fin.cons_self_tail w).symm
    rw [hc, pathWeight_cons, Fin.cons_zero, cons_last, reverseTrace_cons, pathWeight_snoc,
      reverseTrace_last]
    calc
      degree B (w 0) * (transition B (w 0) (Fin.tail w 0) * pathWeight B (Fin.tail w)) =
          transition B (Fin.tail w 0) (w 0) *
            (degree B (Fin.tail w 0) * pathWeight B (Fin.tail w)) := by
        rw [← mul_assoc, degree_balance B hpos]
        ring
      _ = _ := by rw [ih]; ring

/-- Raw reciprocal-current-degree bridge weight. -/
def bridgeWeight (α β : V → ℝ) {n : ℕ} (w : Trace V n) : ℝ :=
  traceWeight B α (fun v => β v / degree B v) w

/-- Exact reversal, with terminal rows exchanged. -/
theorem bridgeWeight_reverse (hpos : ∀ v, 0 < B.degree v) (α β : V → ℝ)
    (n : ℕ) (w : Trace V n) :
    bridgeWeight B α β w = bridgeWeight B β α (reverseTrace w) := by
  have h₀ : degree B (w 0) ≠ 0 := ne_of_gt (by exact_mod_cast hpos (w 0))
  have h₁ : degree B (w (Fin.last n)) ≠ 0 := ne_of_gt (by exact_mod_cast hpos (w (Fin.last n)))
  have hb := pathWeight_balance B hpos n w
  simp only [bridgeWeight, traceWeight, reverseTrace_zero, reverseTrace_last]
  field_simp
  nlinarith [congrArg (fun z => α (w 0) * β (w (Fin.last n)) * z) hb]

/-- The finite normalizer, not an unspecified normalization constant. -/
def normalizer (α β : V → ℝ) (n : ℕ) : ℝ := ∑ w : Trace V n, bridgeWeight B α β w

lemma normalizer_eq (α β : V → ℝ) (n : ℕ) :
    normalizer B α β n = ∑ u, α u * action B n (fun v => β v / degree B v) u :=
  sum_traceWeight B α _ n

/-- Reversing the requests does not change the normalizer. -/
theorem normalizer_reverse (hpos : ∀ v, 0 < B.degree v) (α β : V → ℝ) (n : ℕ) :
    normalizer B α β n = normalizer B β α n := by
  unfold normalizer
  simp_rw [bridgeWeight_reverse B hpos α β n]
  exact (reverseEquiv (V := V) n).sum_comp (bridgeWeight B β α)

end StarWindowBridge
