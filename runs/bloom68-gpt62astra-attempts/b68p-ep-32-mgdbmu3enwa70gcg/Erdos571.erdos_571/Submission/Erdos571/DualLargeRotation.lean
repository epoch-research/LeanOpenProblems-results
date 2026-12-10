import Submission.Erdos571.DualCensus

/-! Antipodal rotation, stated for arbitrary real test functions.  The two
halves are ordered and have the same ordered endpoints. No simplicity or
cleanliness restriction is imposed before rotating. -/
namespace E571Work.Dual.Large
open Finset Matrix
noncomputable section
open scoped Classical
variable {V M : Type} [Fintype V] (H : Host V M)

abbrev first {s : ℕ} (p : Route V (s+1)) : V := p 1
abbrev penult {s : ℕ} (p : Route V (s+1)) : V := p (Fin.last s).castSucc

private lemma count_slot {k : ℕ} (i : Fin k) (x y : V) (S : V → V → Prop) :
    (((routes H k x y).filter (fun p ↦ S (p i.castSucc) (p i.succ))).card : ℝ) =
      ((adjM H)^i.val * Census.stepM (fun u v ↦ H.G.Adj u v ∧ S u v) *
        (adjM H)^(k-1-i.val)) x y := by
  let R (t : Fin k) (u v : V) := H.G.Adj u v ∧ (t = i → S u v)
  have hr : (routes H k x y).filter (fun p ↦ S (p i.castSucc) (p i.succ)) =
      univ.filter (Census.accepts R x y) := by
    unfold routes; rw [filter_filter]; apply filter_congr; intro p _
    simp only [Census.accepts, adjRoute, R, forall_and, forall_eq, and_assoc]; tauto
  have ht (t : Fin k) : Census.stepM (R t) = if t = i then
      Census.stepM (fun u v ↦ H.G.Adj u v ∧ S u v) else adjM H := by
    ext u v; by_cases h : t = i <;> simp [Census.stepM, R, h, adjM, SimpleGraph.adjMatrix_apply]
  rw [hr, Census.card_path_word]; simp_rw [ht]; rw [Census.word_oneSlot]

lemma first_fibre (s : ℕ) (x y a : V) :
    (((routes H (s+1) x y).filter (fun p ↦ first p = a)).card : ℝ) =
      adjM H x a * ((adjM H)^s) a y := by
  have h := count_slot H (0 : Fin (s+1)) x y (fun _ v ↦ v = a)
  have hn (z : V) : Census.stepM (fun u v ↦ H.G.Adj u v ∧ v = a) x z =
      if z = a then adjM H x a else 0 := by
    by_cases hz : z = a <;> simp [Census.stepM, hz, adjM, SimpleGraph.adjMatrix_apply]
  have he : (routes H (s+1) x y).filter (fun p ↦ first p = a) =
      (routes H (s+1) x y).filter (fun p ↦ p (0 : Fin (s+1)).succ = a) :=
    filter_congr (fun p _ ↦ by rw [Fin.succ_zero_eq_one])
  rw [he, h]; simp only [Fin.val_zero, pow_zero, one_mul, Nat.add_sub_cancel,
    Nat.sub_zero, Matrix.mul_apply, hn, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]

lemma penult_fibre (s : ℕ) (x y b : V) :
    (((routes H (s+1) x y).filter (fun p ↦ penult p = b)).card : ℝ) =
      ((adjM H)^s) x b * adjM H b y := by
  have h := count_slot H (Fin.last s) x y (fun u _ ↦ u = b)
  have hn (z : V) : Census.stepM (fun u v ↦ H.G.Adj u v ∧ u = b) z y =
      if z = b then adjM H b y else 0 := by
    by_cases hz : z = b <;> simp [Census.stepM, hz, adjM, SimpleGraph.adjMatrix_apply]
  have he : (routes H (s+1) x y).filter (fun p ↦ penult p = b) =
      (routes H (s+1) x y).filter (fun p ↦ p (Fin.last s).castSucc = b) := filter_congr (fun _ _ ↦ Iff.rfl)
  rw [he, h]; simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
  simp only [Matrix.mul_apply, hn, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]

private lemma group_sum {T : Type} (A : Finset T) (f : T → V) (w : V → ℝ) :
    (∑ t ∈ A, w (f t)) = ∑ a, ((A.filter (fun t ↦ f t = a)).card : ℝ) * w a := by
  simpa only [sum_const, nsmul_eq_mul] using (sum_fiberwise' A f w).symm

/-- Unnormalized law of the two new antipodes. Normalizing both sides by
`W H (s+1)` gives the claimed distribution whenever this moment is positive. -/
theorem antipodal_rotation (hf : WalkFormula H) (s : ℕ) (w : V → V → ℝ) :
    (∑ x, ∑ y, ∑ p ∈ routes H (s+1) x y, ∑ q ∈ routes H (s+1) x y,
      w (first p) (penult q)) = ∑ a, ∑ b, μ H (s+1) a b ^ 2 * w a b := by
  let A := adjM H
  let f (x y a b : V) := (A x a * (A^s) a y) * ((A^s) x b * A b y)
  have loc (x y : V) :
      (∑ p ∈ routes H (s+1) x y, ∑ q ∈ routes H (s+1) x y, w (first p) (penult q)) =
      ∑ a, ∑ b, f x y a b * w a b := by
    rw [group_sum (routes H (s+1) x y) first (fun a ↦ ∑ q ∈ routes H (s+1) x y, w a (penult q))]
    apply sum_congr rfl; intro a _
    rw [first_fibre, group_sum (routes H (s+1) x y) penult (w a), mul_sum]
    apply sum_congr rfl; intro b _; rw [penult_fibre]; exact (mul_assoc ..).symm
  have mass (a b : V) : (∑ x, ∑ y, f x y a b) = μ H (s+1) a b ^ 2 := by
    have h₁ : (∑ x, A a x * (A^s) x b) = μ H (s+1) a b := by
      rw [hf, pow_succ', Matrix.mul_apply]
    have h₂ : (∑ y, (A^s) a y * A y b) = μ H (s+1) a b := by
      rw [hf, pow_succ, Matrix.mul_apply]
    calc _ = (∑ x, A a x * (A^s) x b) * (∑ y, (A^s) a y * A y b) := by
              rw [sum_mul]; apply sum_congr rfl; intro x _; rw [mul_sum]
              apply sum_congr rfl; intro y _; dsimp only [f]
              have ha : A.IsSymm := adjM_isSymm H
              rw [ha.apply a x, ha.apply y b]; ring
         _ = _ := by rw [h₁, h₂, sq]
  simp_rw [loc]
  rw [sum_comm_cycle]; apply sum_congr rfl; intro a _
  rw [sum_comm_cycle]; apply sum_congr rfl; intro b _
  simp_rw [← sum_mul]; rw [mass]

end
end E571Work.Dual.Large
