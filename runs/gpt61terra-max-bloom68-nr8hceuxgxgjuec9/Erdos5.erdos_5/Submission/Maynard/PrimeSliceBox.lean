import Submission.Maynard.PrimeSliceReindex
import Submission.Maynard.MixedCollisions
import Submission.Maynard.MassDiagonalEvaluation

/-!
# Independent box model for a squared prime-coordinate slice

The two copies of the selected coordinate are placed first, and the
remaining coordinates follow.  This module prepares an exact finite
comparison between the principal prime diagonal and a mixed harmonic/
effective independent box sum.  It does not assume the prime-slice limit.
-/

open Filter Finset Set Real Classical
open scoped BigOperators Topology BoundedContinuousFunction

namespace Maynard.PrimeSliceBox

open Maynard.CoefficientSupport Maynard.PrimeSlice Maynard.PrimeSliceDiagonal
open Maynard.PrimeSliceReindex Maynard.PrimeEffectiveWeight Maynard.CollisionBudget
open Maynard.MixedWheelProductLimit Maynard.MixedCollisions Maynard.MassDiagonalEvaluation
open GPY.DivisorHarmonic

/-- Splitting off the first coordinate of a finite divisor box. -/
theorem sum_box_succ (m R : ℕ) (f : (Fin (m + 1) → ℕ) → ℝ) :
    (∑ u ∈ boxTuples (m + 1) R, f u) =
      ∑ a ∈ Finset.Icc 1 R, ∑ v ∈ boxTuples m R, f (Fin.cons a v) := by
  classical
  calc
    _ = ∑ p ∈ (Finset.Icc 1 R).product (boxTuples m R), f (Fin.cons p.1 p.2) := by
      apply Finset.sum_bij' (fun u _ => (u 0, Fin.tail u)) (fun p _ => Fin.cons p.1 p.2)
      case hi =>
        intro u hu
        have hu' := Fintype.mem_piFinset.mp hu
        refine Finset.mem_product.mpr ⟨hu' 0, ?_⟩
        apply Fintype.mem_piFinset.mpr
        intro j
        exact hu' j.succ
      case hj =>
        intro p hp
        have hp' := Finset.mem_product.mp hp
        apply Fintype.mem_piFinset.mpr
        intro j
        refine Fin.cases ?_ (fun a => ?_) j
        · simpa using hp'.1
        · simpa using Fintype.mem_piFinset.mp hp'.2 a
      case left_neg =>
        intro u hu
        exact Fin.cons_self_tail u
      case right_neg =>
        intro p hp
        cases p
        simp
      case h =>
        intro u hu
        rw [Fin.cons_self_tail]
    _ = _ := Finset.sum_product _ _ _

/-- The first two coordinates use harmonic weights; the remaining
coordinates use effective weights. -/
def sliceKind (m : ℕ) : Fin (m + 2) → Bool :=
  Fin.cons false (Fin.cons false (fun _ => true))

/-- The continuous test produced by squaring a coordinate slice. -/
noncomputable def sliceTest {m : ℕ} (i : Fin (m + 1))
    (F : (Fin (m + 1) → ℝ) → ℝ) (z : Fin (m + 2) → ℝ) : ℝ :=
  F (i.insertNth (z 0) (Fin.tail (Fin.tail z))) *
    F (i.insertNth ((Fin.tail z) 0) (Fin.tail (Fin.tail z)))

/-- A bounded continuous input gives a bounded continuous squared-slice
box test. -/
noncomputable def sliceTestBCF {m : ℕ} (i : Fin (m + 1))
    (F : (Fin (m + 1) → ℝ) →ᵇ ℝ) : (Fin (m + 2) → ℝ) →ᵇ ℝ :=
  (F.compContinuous ⟨fun z => i.insertNth (z 0) (Fin.tail (Fin.tail z)), by fun_prop⟩) *
    (F.compContinuous ⟨fun z => i.insertNth ((Fin.tail z) 0) (Fin.tail (Fin.tail z)), by fun_prop⟩)

theorem sliceTestBCF_apply {m : ℕ} (i : Fin (m + 1))
    (F : (Fin (m + 1) → ℝ) →ᵇ ℝ) (z : Fin (m + 2) → ℝ) :
    sliceTestBCF i F z = sliceTest i F z := rfl

theorem sliceTest_bounds {m : ℕ} (i : Fin (m + 1))
    (F : (Fin (m + 1) → ℝ) → ℝ) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (z : Fin (m + 2) → ℝ) : 0 ≤ sliceTest i F z ∧ sliceTest i F z ≤ 1 := by
  unfold sliceTest
  constructor
  · exact mul_nonneg (hF _).1 (hF _).1
  · calc
      _ ≤ (1 : ℝ) * 1 := mul_le_mul (hF _).2 (hF _).2 (hF _).1 (by norm_num)
      _ = 1 := by norm_num

/-- A pointwise scalar map commutes with insertion of one coordinate. -/
theorem map_insertNth {m : ℕ} {α β : Type*} (f : α → β) (i : Fin (m + 1))
    (a : α) (v : Fin m → α) :
    (fun j => f (i.insertNth (α := fun _ => α) a v j)) =
      i.insertNth (α := fun _ => β) (f a) (fun j => f (v j)) := by
  apply funext
  rw [Fin.forall_iff_succAbove i]
  constructor
  · simp
  · intro j
    simp

/-- Exact mixed scalar-weight factor for a pair and a remaining vector. -/
theorem vectorMixedWeight_cons_cons {m W : ℕ} (a b : ℕ) (v : Fin m → ℕ) :
    vectorMixedWeight (sliceKind m) W (Fin.cons a (Fin.cons b v)) =
      harmonicWeight W a * harmonicWeight W b *
        ∏ j : Fin m, effectiveWeight W (v j) := by
  unfold vectorMixedWeight
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp [sliceKind, mixedWeight]
  <;> ring

/-- Splitting the first two coordinates, with the remaining vector
summed first. -/
theorem sum_box_two (m R : ℕ) (f : (Fin (m + 2) → ℕ) → ℝ) :
    (∑ u ∈ boxTuples (m + 2) R, f u) =
      ∑ v ∈ boxTuples m R, ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
        f (Fin.cons a (Fin.cons b v)) := by
  calc
    _ = ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R, ∑ v ∈ boxTuples m R,
        f (Fin.cons a (Fin.cons b v)) := by
      rw [sum_box_succ]
      apply Finset.sum_congr rfl
      intro a ha
      exact sum_box_succ m R (fun q => f (Fin.cons a q))
    _ = _ := by
      have heq (a : ℕ) :
          (∑ b ∈ Finset.Icc 1 R, ∑ v ∈ boxTuples m R, f (Fin.cons a (Fin.cons b v))) =
            ∑ v ∈ boxTuples m R, ∑ b ∈ Finset.Icc 1 R, f (Fin.cons a (Fin.cons b v)) :=
        Finset.sum_comm
      simp_rw [heq]
      rw [Finset.sum_comm]

/-- Sampling the squared-slice test at a box point gives the product of
the two original sampled tests. -/
theorem sampledY_sliceTest_cons_cons {m R : ℕ} (i : Fin (m + 1))
    (F : (Fin (m + 1) → ℝ) → ℝ) (a b : ℕ) (v : Fin m → ℕ) :
    sampledY R (sliceTest i F) (Fin.cons a (Fin.cons b v)) =
      sampledY R F (i.insertNth a v) * sampledY R F (i.insertNth b v) := by
  let g : ℕ → ℝ := fun n => Real.log (n : ℝ) / Real.log (R : ℝ)
  let u : Fin (m + 2) → ℕ := Fin.cons a (Fin.cons b v)
  have hvec : (fun j => g (u j)) =
      Fin.cons (g a) (Fin.cons (g b) (fun j => g (v j))) := by
    funext j
    dsimp [u]
    refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · refine Fin.cases ?_ (fun t => ?_) j <;> simp
  change F (i.insertNth ((fun j => g (u j)) 0)
      (Fin.tail (Fin.tail (fun j => g (u j))))) *
    F (i.insertNth (Fin.tail (fun j => g (u j)) 0)
      (Fin.tail (Fin.tail (fun j => g (u j))))) =
    F (fun j => g ((i.insertNth a v : Fin (m + 1) → ℕ) j)) *
      F (fun j => g ((i.insertNth b v : Fin (m + 1) → ℕ) j))
  rw [hvec, map_insertNth g i a v, map_insertNth g i b v]
  simp

/-- The two inserted vectors must independently satisfy the actual sieve
support.  Their selected coordinates may share a factor with one another. -/
def sliceCompatible {m : ℕ} (R W : ℕ) (i : Fin (m + 1))
    (z : Fin (m + 2) → ℕ) : Prop :=
  i.insertNth (z 0) (Fin.tail (Fin.tail z)) ∈ validVectors (m + 1) R W ∧
    i.insertNth ((Fin.tail z) 0) (Fin.tail (Fin.tail z)) ∈ validVectors (m + 1) R W

noncomputable instance sliceCompatibleDecidable {m : ℕ} (R W : ℕ) (i : Fin (m + 1))
    (z : Fin (m + 2) → ℕ) : Decidable (sliceCompatible R W i z) := by
  unfold sliceCompatible
  infer_instance

/-- The independent mixed box sum with both true slice support conditions
retained. -/
noncomputable def restrictedSliceBoxSum {m : ℕ} (R W : ℕ) (i : Fin (m + 1))
    (F : (Fin (m + 1) → ℝ) → ℝ) : ℝ :=
  ∑ z ∈ boxTuples (m + 2) R,
    if sliceCompatible R W i z then
      vectorMixedWeight (sliceKind m) W z * sampledY R (sliceTest i F) z else 0

/-- On an actual valid inserted vector, the selected scalar harmonic weight
is the reciprocal totient. -/
theorem harmonicWeight_of_valid_insert {m R W : ℕ} (i : Fin (m + 1))
    (v : Fin m → ℕ) (n : ℕ) (h : i.insertNth n v ∈ validVectors (m + 1) R W) :
    harmonicWeight W n = 1 / (n.totient : ℝ) := by
  have h' := mem_validVectors_iff.mp h
  have hdiv : n ∣ ∏ j, i.insertNth (α := fun _ => ℕ) n v j := by
    rw [Fin.prod_insertNth]
    exact dvd_mul_right n _
  have hsq := Squarefree.squarefree_of_dvd hdiv h'.2.2.1
  have hcop := Nat.Coprime.of_dvd_right hdiv h'.2.2.2
  simp [harmonicWeight, hsq, hcop]

/-- Replacing the selected reciprocal totient by the wheel harmonic weight
is exact on the true slice support. -/
theorem slice_inner_eq_harmonic {m R W : ℕ} (i : Fin (m + 1))
    (F : (Fin (m + 1) → ℝ) → ℝ) (v : Fin m → ℕ) :
    (∑ n ∈ Finset.Icc 1 R, if i.insertNth n v ∈ validVectors (m + 1) R W then
      sampledY R F (i.insertNth n v) / (n.totient : ℝ) else 0) =
    ∑ n ∈ Finset.Icc 1 R, harmonicWeight W n *
      (if i.insertNth n v ∈ validVectors (m + 1) R W then
        sampledY R F (i.insertNth n v) else 0) := by
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hv : i.insertNth n v ∈ validVectors (m + 1) R W
  · simp only [hv, if_true, harmonicWeight_of_valid_insert i v n hv]
    ring
  · simp [hv]

/-- Expanding the square and reindexing gives exactly the restricted
heterogeneous independent box sum. -/
theorem principalPrimeDiagonal_eq_restrictedBox {m R W : ℕ} (i : Fin (m + 1))
    (F : (Fin (m + 1) → ℝ) → ℝ) :
    principalPrimeDiagonal R W (validVectors (m + 1) R W) (sampledY R F) i =
      restrictedSliceBoxSum R W i F := by
  rw [principalPrimeDiagonal_eq_outer _ _ (fun _ h => h) i]
  unfold restrictedSliceBoxSum
  rw [sum_box_two]
  apply Finset.sum_congr rfl
  intro v hv
  rw [slice_inner_eq_harmonic i F v, pow_two, Finset.sum_mul_sum, Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  rw [vectorMixedWeight_cons_cons, sampledY_sliceTest_cons_cons]
  simp only [sliceCompatible, Fin.cons_zero, Fin.tail_cons]
  by_cases h1 : i.insertNth a v ∈ validVectors (m + 1) R W <;>
    by_cases h2 : i.insertNth b v ∈ validVectors (m + 1) R W <;>
    simp [h1, h2] <;> ring

#print axioms sum_box_two
#print axioms sampledY_sliceTest_cons_cons
#print axioms harmonicWeight_of_valid_insert
#print axioms principalPrimeDiagonal_eq_restrictedBox

#print axioms sum_box_succ
#print axioms sliceTestBCF_apply
#print axioms sliceTest_bounds
#print axioms vectorMixedWeight_cons_cons

end Maynard.PrimeSliceBox
