import Submission.StarWindowBridgePath
import Submission.StarWindowFiniteKernelUniform

/-!
# Exact finite trace sums

A trace is a function on `Fin (n+1)`. Its weight is the literal product of
actual lazy transitions. The endpoint and single-step cylinder formulas are
finite-sum identities, not assumed Markov or conditional-expectation laws.
-/

set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowBridge
open StarWindowMixing FiniteLaw StarWindowFiniteKernel
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (B : SimpleGraph V) [DecidableRel B.Adj]

lemma sum_cons {n : ℕ} (f : (Fin (n + 1) → V) → ℝ) :
    (∑ w, f w) = ∑ a, ∑ w : Fin n → V, f (Fin.cons a w) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => V)).sum_comp f, Fintype.sum_prod_type]
  rfl

lemma sum_trace_zero (f : Trace V 0 → ℝ) :
    (∑ w, f w) = ∑ a, f (fun _ => a) := by
  rw [sum_cons]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Fintype.sum_unique]
  congr 1
  funext i
  fin_cases i
  rfl

/-- The literal product over all `n` transitions. -/
def pathWeight {n : ℕ} (w : Trace V n) : ℝ :=
  ∏ j : Fin n, transition B (w j.castSucc) (w j.succ)

@[simp] lemma pathWeight_zero (w : Trace V 0) : pathWeight B w = 1 := by simp [pathWeight]

lemma pathWeight_cons {n : ℕ} (a : V) (w : Trace V n) :
    pathWeight B (Fin.cons a w) = transition B a (w 0) * pathWeight B w := by
  unfold pathWeight
  rw [Fin.prod_univ_succ]
  simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, Fin.castSucc_succ]

lemma pathWeight_nonneg {n : ℕ} (w : Trace V n) : 0 ≤ pathWeight B w :=
  Finset.prod_nonneg fun _ _ => transition_nonneg B _ _

lemma pathWeight_legal (hpos : ∀ v, 0 < B.degree v) {n : ℕ} (w : Trace V n)
    (hw : 0 < pathWeight B w) : Legal B w := by
  intro j
  have hj : 0 < transition B (w j.castSucc) (w j.succ) := by
    have hn : transition B (w j.castSucc) (w j.succ) ≠ 0 :=
      (Finset.prod_ne_zero_iff.mp (ne_of_gt hw)) j (Finset.mem_univ _)
    exact lt_of_le_of_ne (transition_nonneg B _ _) (Ne.symm hn)
  exact (transition_pos_iff B hpos _ _).mp hj

/-- Arbitrary initial and terminal factors; the reciprocal-degree bridge is a specialization. -/
def traceWeight (α β : V → ℝ) {n : ℕ} (w : Trace V n) : ℝ :=
  α (w 0) * pathWeight B w * β (w (Fin.last n))

lemma cons_last {n : ℕ} (a : V) (w : Trace V n) :
    (Fin.cons a w : Trace V (n + 1)) (Fin.last (n + 1)) = w (Fin.last n) := rfl

lemma traceWeight_cons (α β : V → ℝ) {n : ℕ} (a : V) (w : Trace V n) :
    traceWeight B α β (Fin.cons a w) = α a * traceWeight B (transition B a) β w := by
  simp only [traceWeight, pathWeight_cons, Fin.cons_zero, cons_last]
  ring

/-- Exact normalization sum, expressed by the actual finite scalar powers. -/
theorem sum_traceWeight (α β : V → ℝ) (n : ℕ) :
    (∑ w : Trace V n, traceWeight B α β w) = ∑ u, α u * action B n β u := by
  induction n generalizing α with
  | zero =>
    rw [sum_trace_zero]
    simp [traceWeight]
  | succ n ih =>
    rw [sum_cons]
    simp_rw [traceWeight_cons, ← Finset.mul_sum, ih]
    apply Finset.sum_congr rfl
    intro u _
    rw [action_succ]

/-- The exact starting-point cylinder. -/
lemma start_cylinder (α β : V → ℝ) (n : ℕ) (u : V) :
    (∑ w : Trace V n, if w 0 = u then traceWeight B α β w else 0) = α u * action B n β u := by
  have he : (∑ w : Trace V n, if w 0 = u then traceWeight B α β w else 0) =
      ∑ w : Trace V n, traceWeight B (fun v => if v = u then α v else 0) β w := by
    apply Finset.sum_congr rfl
    intro w _
    simp only [traceWeight, ite_mul, zero_mul]
  rw [he, sum_traceWeight]
  simp [ite_mul]

/-- Forward mass from an arbitrary initial row. -/
def forward (α : V → ℝ) (n : ℕ) (u : V) : ℝ := ∑ a, α a * power B n a u

@[simp] lemma forward_zero (α : V → ℝ) (u : V) : forward B α 0 u = α u := by
  simp [forward, power_zero, mul_ite]

lemma forward_succ (α : V → ℝ) (n : ℕ) (u : V) :
    forward B α (n + 1) u = ∑ a, α a * forward B (transition B a) n u := by
  simp only [forward, power_succ_left]

/-- The exact final-point cylinder. -/
lemma end_cylinder (α β : V → ℝ) (n : ℕ) (v : V) :
    (∑ w : Trace V n, if w (Fin.last n) = v then traceWeight B α β w else 0) =
      forward B α n v * β v := by
  have he : (∑ w : Trace V n, if w (Fin.last n) = v then traceWeight B α β w else 0) =
      ∑ w : Trace V n, traceWeight B α (fun u => if u = v then β u else 0) w := by
    apply Finset.sum_congr rfl
    intro w _
    simp only [traceWeight, mul_ite, mul_zero]
  rw [he, sum_traceWeight]
  simp only [action, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    ← mul_assoc, ← Finset.sum_mul, forward]

/-- Split a finite trace into its first vertex and remaining trace, retaining
an arbitrary observable of the remaining trace. -/
lemma sum_tail_observable (α β : V → ℝ) {n : ℕ} (H : Trace V n → ℝ) :
    (∑ w : Trace V (n + 1), traceWeight B α β w * H (Fin.tail w)) =
      ∑ a, α a * ∑ w : Trace V n, traceWeight B (transition B a) β w * H w := by
  rw [sum_cons]
  simp only [traceWeight_cons, Fin.tail_cons, mul_assoc, Finset.mul_sum]

/-- The first directed transition cylinder, including all endpoint weights. -/
lemma first_step_cylinder (α β : V → ℝ) (n : ℕ) (u v : V) :
    (∑ w : Trace V (n + 1), if w 0 = u ∧ w 1 = v then traceWeight B α β w else 0) =
      α u * transition B u v * action B n β v := by
  rw [sum_cons]
  simp only [Fin.cons_zero, Fin.cons_one, traceWeight_cons]
  calc
    (∑ a, ∑ w : Trace V n, if a = u ∧ w 0 = v then α a * traceWeight B (transition B a) β w else 0) =
        α u * ∑ w : Trace V n, if w 0 = v then traceWeight B (transition B u) β w else 0 := by
      rw [Finset.sum_comm]
      simp only [ite_and, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum, mul_ite, mul_zero]
    _ = _ := by rw [start_cylinder]; ring

/-- Exact directed-step cylinder for EVERY step; both halves remain explicit. -/
theorem step_cylinder (α β : V → ℝ) (n : ℕ) (j : Fin n) (u v : V) :
    (∑ w : Trace V n,
      if w j.castSucc = u ∧ w j.succ = v then traceWeight B α β w else 0) =
        forward B α j.val u * transition B u v * action B (n - j.val - 1) β v := by
  induction n generalizing α with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa using first_step_cylinder B α β n u v
    · have hi := sum_tail_observable B α β
        (fun w : Trace V n => if w i.castSucc = u ∧ w i.succ = v then (1 : ℝ) else 0)
      simp only [mul_ite, mul_one, mul_zero] at hi
      have he : (∑ w : Trace V (n + 1),
          if w i.succ.castSucc = u ∧ w i.succ.succ = v then traceWeight B α β w else 0) =
          ∑ a, α a * ∑ w : Trace V n,
            if w i.castSucc = u ∧ w i.succ = v then traceWeight B (transition B a) β w else 0 := by
        simpa only [Fin.tail, Fin.castSucc_succ] using hi
      rw [he]
      simp_rw [ih]
      simp only [Fin.val_succ, Nat.succ_sub_succ_eq_sub, forward_succ,
        mul_assoc, Finset.sum_mul]

end StarWindowBridge
