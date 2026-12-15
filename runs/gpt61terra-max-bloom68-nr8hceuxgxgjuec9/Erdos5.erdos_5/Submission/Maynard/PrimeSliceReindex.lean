import Submission.Maynard.PrimeEffectiveWeight

/-!
# Exact reindexing of a prime-coordinate slice

The principal prime diagonal is an outer sum with the effective scalar
weight `g(n) (n / φ(n)^2)^2`.  Its inner slice is exactly a sum over the
selected divisor coordinate.  Both identities are finite and handle a
vanishing `g` factor without division by zero assumptions.
-/

open Finset Classical
open scoped BigOperators

namespace Maynard.PrimeSliceReindex

open Maynard.CoefficientSupport Maynard.IdealDiagonal Maynard.PrimeKernel
open Maynard.PrimeSlice Maynard.PrimeSliceWeightedError Maynard.PrimeSliceDiagonal
open Maynard.PrimeGWeights Maynard.PrimeInnerBounds Maynard.PrimeEffectiveWeight GPY.DivisorHarmonic

/-- Replacing the selected coordinate agrees at every other coordinate. -/
theorem sameOff_update {k : ℕ} (i : Fin k) (u : Fin k → ℕ) (n : ℕ) :
    SameOffCoordinate i u (Function.update u i n) := by
  intro j hji
  simp [hji]

/-- A vector in a coordinate slice is the corresponding update. -/
theorem update_eq_of_sameOff {k : ℕ} (i : Fin k) (u r : Fin k → ℕ)
    (h : SameOffCoordinate i u r) : Function.update u i (r i) = r := by
  funext j
  by_cases hji : j = i
  · subst j
    simp
  · simp [hji, h j hji]

/-- Exact one-variable reindexing of any slice supported on valid vectors. -/
theorem sliceSum_eq_update_sum {k R W : ℕ}
    (Y : Finset (Fin k → ℕ)) (y : (Fin k → ℕ) → ℝ)
    (hY : Y ⊆ validVectors k R W) (i : Fin k) (u : Fin k → ℕ) :
    sliceSum Y y i u =
      ∑ n ∈ Finset.Icc 1 R, if Function.update u i n ∈ Y then
        y (Function.update u i n) / (n.totient : ℝ) else 0 := by
  classical
  unfold sliceSum
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  apply Finset.sum_bij (fun r _ => r i)
  · intro r hr
    have hr' := Finset.mem_filter.mp hr
    have hbox := (Finset.mem_filter.mp (hY hr'.1)).1
    exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mp hbox i, by
      rw [update_eq_of_sameOff i u r hr'.2]; exact hr'.1⟩
  · intro r hr s hs hrs
    have hr' := (Finset.mem_filter.mp hr).2
    have hs' := (Finset.mem_filter.mp hs).2
    calc
      r = Function.update u i (r i) := (update_eq_of_sameOff i u r hr').symm
      _ = Function.update u i (s i) := by rw [hrs]
      _ = s := update_eq_of_sameOff i u s hs'
  · intro n hn
    have hn' := Finset.mem_filter.mp hn
    refine ⟨Function.update u i n, Finset.mem_filter.mpr ⟨hn'.2, sameOff_update i u n⟩, ?_⟩
    simp
  · intro r hr
    have hr' := (Finset.mem_filter.mp hr).2
    rw [update_eq_of_sameOff i u r hr']

/-- Product of wheel-restricted effective scalar weights. -/
noncomputable def vectorEffectiveWeight {k : ℕ} (W : ℕ) (u : Fin k → ℕ) : ℝ :=
  ∏ j : Fin k, effectiveWeight W (u j)

theorem vectorEffectiveWeight_nonneg {k : ℕ} (W : ℕ) (u : Fin k → ℕ) :
    0 ≤ vectorEffectiveWeight W u :=
  Finset.prod_nonneg (fun j hj => effectiveWeight_nonneg W (u j))

/-- On valid support, the effective vector weight is `g(u) B(u)^2`. -/
theorem vectorEffectiveWeight_of_valid {k R W : ℕ} {u : Fin k → ℕ}
    (hu : u ∈ validVectors k R W) :
    vectorEffectiveWeight W u = vectorG u * vectorB u ^ 2 := by
  have hu' := mem_validVectors_iff.mp hu
  unfold vectorEffectiveWeight vectorG vectorB
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  have hdiv : u j ∣ ∏ a, u a := Finset.dvd_prod_of_mem u (Finset.mem_univ j)
  have hs := Squarefree.squarefree_of_dvd hdiv hu'.2.2.1
  have hc := Nat.Coprime.of_dvd_right hdiv hu'.2.2.2
  simp [effectiveWeight, effective, hs, hc]

/-- A principal diagonal summand is exactly an effective weight times the
square of the selected-coordinate slice, including at `g(u)=0`. -/
theorem principal_summand_eq {k R W : ℕ}
    (Y : Finset (Fin k → ℕ)) (y : (Fin k → ℕ) → ℝ)
    (i : Fin k) {u : Fin k → ℕ} (hu : u ∈ validVectors k R W) (hui : u i = 1) :
    (sliceFactor i u * sliceSum Y y i u) ^ 2 / vectorG u =
      vectorEffectiveWeight W u * (sliceSum Y y i u) ^ 2 := by
  rw [sliceFactor_eq_vectorG_mul_vectorB i u hui, vectorEffectiveWeight_of_valid hu]
  by_cases hg : vectorG u = 0
  · simp [hg]
  · field_simp
    <;> ring

/-- Exact effective-weight form of the finite principal diagonal. -/
theorem principalPrimeDiagonal_eq_effective {k R W : ℕ}
    (Y : Finset (Fin k → ℕ)) (y : (Fin k → ℕ) → ℝ) (i : Fin k) :
    principalPrimeDiagonal R W Y y i =
      ∑ u ∈ (validVectors k R W).filter (fun u => u i = 1),
        vectorEffectiveWeight W u * (sliceSum Y y i u) ^ 2 := by
  unfold principalPrimeDiagonal
  apply Finset.sum_congr rfl
  intro u hu
  exact principal_summand_eq Y y i (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hu).2

/-- Inserting one is a coordinatewise divisor of every other insertion. -/
theorem insert_one_vectorDvd {m : ℕ} (i : Fin (m + 1)) (v : Fin m → ℕ) (n : ℕ) :
    VectorDvd (i.insertNth 1 v) (i.insertNth n v) := by
  unfold VectorDvd
  rw [Fin.forall_iff_succAbove i]
  simp

/-- Exact reindexing of the selected outer vector by its remaining
coordinates.  No lower bound on the cutoff is needed. -/
theorem sum_selected_eq_outer_box {m R W : ℕ} (i : Fin (m + 1))
    (f : (Fin (m + 1) → ℕ) → ℝ) :
    (∑ u ∈ (validVectors (m + 1) R W).filter (fun u => u i = 1), f u) =
      ∑ v ∈ boxTuples m R, if i.insertNth 1 v ∈ validVectors (m + 1) R W then
        f (i.insertNth 1 v) else 0 := by
  classical
  rw [← Finset.sum_filter]
  apply Finset.sum_bij' (fun u _ => i.removeNth u) (fun v _ => i.insertNth 1 v)
  case hi =>
    intro u hu
    have hu' := Finset.mem_filter.mp hu
    have hbox := (Finset.mem_filter.mp hu'.1).1
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · apply Fintype.mem_piFinset.mpr
      intro j
      exact Fintype.mem_piFinset.mp hbox (i.succAbove j)
    · have heq := Fin.insertNth_self_removeNth (α := fun _ => ℕ) i u
      rw [hu'.2] at heq
      rw [heq]
      exact hu'.1
  case hj =>
    intro v hv
    have hv' := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨hv'.2, Fin.insertNth_apply_same (α := fun _ => ℕ) i 1 v⟩
  case left_neg =>
    intro u hu
    have hui := (Finset.mem_filter.mp hu).2
    simpa [hui] using Fin.insertNth_self_removeNth i u
  case right_neg =>
    intro v hv
    exact Fin.removeNth_insertNth (α := fun _ => ℕ) i 1 v
  case h =>
    intro u hu
    have hui := (Finset.mem_filter.mp hu).2
    simpa [hui] using (congrArg f (Fin.insertNth_self_removeNth i u)).symm

/-- The selected coordinate contributes the unit effective factor. -/
theorem vectorEffectiveWeight_insert_one {m : ℕ} (W : ℕ) (i : Fin (m + 1))
    (v : Fin m → ℕ) :
    vectorEffectiveWeight W (i.insertNth 1 v) =
      ∏ j : Fin m, effectiveWeight W (v j) := by
  unfold vectorEffectiveWeight
  rw [Fin.prod_univ_succAbove _ i]
  simp [effectiveWeight, effective_one, squarefree_one, Nat.coprime_one_right]

/-- The exact principal diagonal with the selected outer coordinate removed.
The apparent outer-support restriction can be discarded: a nonempty inner
slice always forces the outer vector to be valid. -/
theorem principalPrimeDiagonal_eq_outer {m R W : ℕ}
    (Y : Finset (Fin (m + 1) → ℕ)) (y : (Fin (m + 1) → ℕ) → ℝ)
    (hY : Y ⊆ validVectors (m + 1) R W) (i : Fin (m + 1)) :
    principalPrimeDiagonal R W Y y i =
      ∑ v ∈ boxTuples m R,
        (∏ j : Fin m, effectiveWeight W (v j)) *
          (∑ n ∈ Finset.Icc 1 R, if i.insertNth n v ∈ Y then
            y (i.insertNth n v) / (n.totient : ℝ) else 0) ^ 2 := by
  rw [principalPrimeDiagonal_eq_effective, sum_selected_eq_outer_box]
  apply Finset.sum_congr rfl
  intro v hv
  by_cases hvalid : i.insertNth 1 v ∈ validVectors (m + 1) R W
  · rw [if_pos hvalid, vectorEffectiveWeight_insert_one,
      sliceSum_eq_update_sum Y y hY i (i.insertNth 1 v)]
    simp only [Fin.update_insertNth]
  · rw [if_neg hvalid]
    have hzero : (∑ n ∈ Finset.Icc 1 R, if i.insertNth n v ∈ Y then
        y (i.insertNth n v) / (n.totient : ℝ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      have hnot : i.insertNth n v ∉ Y := fun hnY =>
        hvalid (valid_of_vectorDvd (hY hnY) (insert_one_vectorDvd i v n))
      simp [hnot]
    rw [hzero]
    simp

#print axioms sliceSum_eq_update_sum
#print axioms sum_selected_eq_outer_box
#print axioms principalPrimeDiagonal_eq_outer
#print axioms vectorEffectiveWeight_of_valid
#print axioms principal_summand_eq
#print axioms principalPrimeDiagonal_eq_effective

end Maynard.PrimeSliceReindex
