import Submission.EightCoreJoinCounting

/-!
# A proved `3/2` family among the eight-vertex patterns

The rooted-link argument gives a uniform cubic edge-square bound for the
join of a root edge with `P₆`, and hence for every ordinary subgraph. Any such
subgraph containing a four-cycle has two-sided `Θ(n^(3/2))` growth. In
particular, both `JoinP6` and `CubeMinus` are settled without assuming that a
leading coefficient exists.
-/
open SimpleGraph Filter Asymptotics
namespace Erdos713EightCoreJoin
open Erdos713EightCore

open scoped Classical in
/-- The cubic inequality holds for the actual extremal number, for every
    order, including the empty-supremum convention. -/
theorem extremal_JoinP6_sq_le (n : ℕ) :
    4 * (extremalNumber n JoinP6) ^ 2 ≤ 40 * n ^ 3 := by
  classical
  have hmono : Monotone (fun m : ℕ => 4 * m ^ 2) := by
    intro a b hab
    exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hab 2)
  unfold extremalNumber
  change (fun m : ℕ => 4 * m ^ 2)
    (Finset.sup {G : SimpleGraph (Fin n) | JoinP6.Free G}
      (fun G => G.edgeFinset.card)) ≤ _
  calc
    _ = Finset.sup {G : SimpleGraph (Fin n) | JoinP6.Free G}
          (fun G => 4 * G.edgeFinset.card ^ 2) :=
      Finset.apply_sup_eq_sup_comp_of_linearOrder (fun m : ℕ => 4 * m ^ 2) hmono (by simp)
    _ ≤ _ := by
      apply Finset.sup_le
      intro G hG
      have hfree : JoinP6.Free G := by simpa using hG
      simpa only [Fintype.card_fin] using free_edge_sq_le G hfree

/-- All ordinary subgraphs inherit the same explicit extremal inequality. -/
theorem extremal_subgraph_sq_le {W : Type*} (H : SimpleGraph W) (hsub : H ⊑ JoinP6)
    (n : ℕ) : 4 * (extremalNumber n H) ^ 2 ≤ 40 * n ^ 3 := by
  have hmono : extremalNumber n H ≤ extremalNumber n JoinP6 := hsub.extremalNumber_le
  calc
    4 * (extremalNumber n H) ^ 2 ≤ 4 * (extremalNumber n JoinP6) ^ 2 := by gcongr
    _ ≤ 40 * n ^ 3 := extremal_JoinP6_sq_le n

/-- A uniform `O(n^(3/2))` bound for any subgraph of the path join. -/
theorem extremal_subgraph_isBigO {W : Type*} (H : SimpleGraph W) (hsub : H ⊑ JoinP6) :
    IsBigO atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) := by
  refine IsBigO.of_bound (Real.sqrt (40 : ℝ) / 2) (Eventually.of_forall ?_)
  intro n
  simpa only [Real.norm_eq_abs, Nat.abs_cast,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _), Nat.cast_ofNat] using
    Erdos713ThreeSide.real_rpow_bound_of_sq_le (extremalNumber n H) n 40
      (extremal_subgraph_sq_le H hsub n)

/-- Every subgraph of the path join that contains a four-cycle has full
    `Θ(n^(3/2))` extremal growth. -/
theorem subgraph_contains_C4_isTheta {W : Type*} (H : SimpleGraph W)
    (hsub : H ⊑ JoinP6) (hc4 : cycleGraph 4 ⊑ H) :
    IsTheta atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) :=
  Erdos713Exceptional.contains_C4_isTheta_of_upper H hc4 (extremal_subgraph_isBigO H hsub)

/-- The cube with one edge removed is an ordinary spanning subgraph of the
    path join under the chosen matrix labels. -/
theorem CubeMinus_le_JoinP6 : CubeMinus ≤ JoinP6 := by
  intro x y h
  cases x with
  | inl i =>
    cases y with
    | inl j => exact False.elim h
    | inr j =>
      fin_cases i <;> fin_cases j <;>
        first
        | exact (by decide)
        | exact False.elim ((by decide : ¬ CubeMinus.Adj _ _) h)
  | inr j =>
    cases y with
    | inl i =>
      fin_cases i <;> fin_cases j <;>
        first
        | exact (by decide)
        | exact False.elim ((by decide : ¬ CubeMinus.Adj _ _) h)
    | inr i => exact False.elim h

/-- The cube-minus-edge graph contains a four-cycle. -/
theorem cycle4_contained_CubeMinus : cycleGraph 4 ⊑ CubeMinus := by
  exact contains_C4_of_test (patternRows 7) (by decide)

/-- The path join contains a four-cycle. -/
theorem cycle4_contained_JoinP6 : cycleGraph 4 ⊑ JoinP6 :=
  cycle4_contained_CubeMinus.trans (SimpleGraph.IsContained.of_le CubeMinus_le_JoinP6)

/-- The path-join pattern has `Θ(n^(3/2))` extremal growth. -/
theorem JoinP6_isTheta :
    IsTheta atTop (fun n : ℕ => (extremalNumber n JoinP6 : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) :=
  subgraph_contains_C4_isTheta JoinP6 (SimpleGraph.IsContained.refl _) cycle4_contained_JoinP6

/-- The cube-minus-edge pattern also has `Θ(n^(3/2))` extremal growth. -/
theorem CubeMinus_isTheta :
    IsTheta atTop (fun n : ℕ => (extremalNumber n CubeMinus : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) :=
  subgraph_contains_C4_isTheta CubeMinus (SimpleGraph.IsContained.of_le CubeMinus_le_JoinP6)
    cycle4_contained_CubeMinus

#print axioms extremal_JoinP6_sq_le
#print axioms subgraph_contains_C4_isTheta
#print axioms CubeMinus_le_JoinP6
#print axioms JoinP6_isTheta
#print axioms CubeMinus_isTheta
end Erdos713EightCoreJoin
