import Submission.Flag7SubsetAverage

set_option Elab.async false

/-!
# A subset-based target for the seven-point certificate

Induced subgraphs are evaluated only once per subset. The quadratic edge term
is expressed using the three perfect matchings of each four-subset.
-/
namespace FiniteFlagAlgebra.Flag7SubsetTarget

open Finset FiniteFlagAlgebra.Flag7 FiniteFlagAlgebra.Flag7Degree
open FiniteFlagAlgebra.Flag7SubsetAverage
open scoped BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Boolean adjacency as a rational indicator. -/
def adj4 (D : Configuration (Fin 4) Unit) (i j : Fin 4) : ℚ :=
  if D.edge i j then 1 else 0

def pairRaw4 (D : Configuration (Fin 4) Unit) : ℚ := adj4 D 0 1 * adj4 D 2 3

def pairAverage4 (D : Configuration (Fin 4) Unit) : ℚ :=
  (adj4 D 0 1 * adj4 D 2 3 + adj4 D 0 2 * adj4 D 1 3 +
   adj4 D 0 3 * adj4 D 1 2) / 3

/-- On any simple four-position graph, the ordered-pair average consists of
exactly the three perfect matchings. -/
theorem pairSym_eq_average_encoded : ∀ p : Encoded 4 Unit,
    symmetrize pairRaw4 (Encoded.decode p) = pairAverage4 (Encoded.decode p) := by
  decide +kernel

theorem pairSym_eq_average (D : Configuration (Fin 4) Unit) (hs : D.Simple) :
    symmetrize pairRaw4 D = pairAverage4 D := by
  rw [← Encoded.decode_encode D hs]
  exact pairSym_eq_average_encoded _


/-- Lift a permutation of the first `r` positions, fixing the remaining
positions. -/
def liftPrefix {r s : ℕ} (τ : Equiv.Perm (Fin r)) : Equiv.Perm (Fin (r+s)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr τ (Equiv.refl (Fin s))).trans finSumFinEquiv)

@[simp] theorem liftPrefix_initial {r s : ℕ} (τ : Equiv.Perm (Fin r)) (i : Fin r) :
    liftPrefix (s := s) τ (initialPositions (r := r) (s := s) i) =
      initialPositions (r := r) (s := s) (τ i) := by
  change finSumFinEquiv ((Equiv.sumCongr τ (Equiv.refl (Fin s)))
      (finSumFinEquiv.symm (Fin.castAdd s i))) = Fin.castAdd s (τ i)
  simp only [finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl,
    finSumFinEquiv_apply_left]

/-- Symmetrizing a prefix before symmetrizing the whole table does not alter
the average; it is a reindexing of the same permutations. -/
theorem symmetrize_prefix_symmetrize {r s : ℕ}
    (f : Configuration (Fin r) Unit → ℚ) (D : Configuration (Fin (r+s)) Unit) :
    symmetrize (fun H => symmetrize f
      (H.pull (initialPositions (r := r) (s := s)))) D =
    symmetrize (fun H => f (H.pull (initialPositions (r := r) (s := s)))) D := by
  let p := initialPositions (r := r) (s := s)
  have hτ (τ : Equiv.Perm (Fin r)) :
      (∑ σ : Equiv.Perm (Fin (r+s)), f (((D.pull σ).pull p).pull τ)) =
        ∑ σ : Equiv.Perm (Fin (r+s)), f ((D.pull σ).pull p) := by
    calc
      (∑ σ : Equiv.Perm (Fin (r+s)), f (((D.pull σ).pull p).pull τ)) =
          ∑ σ : Equiv.Perm (Fin (r+s)), f ((D.pull (σ * liftPrefix (s := s) τ)).pull p) := by
        apply Finset.sum_congr rfl
        intro σ hσ
        congr 1
        simp only [Configuration.pull_pull]
        congr 1
        funext i
        simp only [Equiv.Perm.mul_apply]
        exact congrArg σ (liftPrefix_initial (s := s) τ i).symm
      _ = ∑ σ : Equiv.Perm (Fin (r+s)), f ((D.pull σ).pull p) :=
        Equiv.sum_comp (Equiv.mulRight (liftPrefix (s := s) τ))
          (fun σ : Equiv.Perm (Fin (r+s)) => f ((D.pull σ).pull p))
  have hcard : (Fintype.card (Equiv.Perm (Fin r)) : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  unfold symmetrize
  change (Fintype.card (Equiv.Perm (Fin (r+s))) : ℚ)⁻¹ *
    (∑ σ : Equiv.Perm (Fin (r+s)), (Fintype.card (Equiv.Perm (Fin r)) : ℚ)⁻¹ *
      ∑ τ : Equiv.Perm (Fin r), f (((D.pull σ).pull p).pull τ)) = _
  congr 1
  calc
    (∑ σ : Equiv.Perm (Fin (r+s)), (Fintype.card (Equiv.Perm (Fin r)) : ℚ)⁻¹ *
      ∑ τ : Equiv.Perm (Fin r), f (((D.pull σ).pull p).pull τ)) =
      (Fintype.card (Equiv.Perm (Fin r)) : ℚ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin (r+s)), ∑ τ : Equiv.Perm (Fin r), f (((D.pull σ).pull p).pull τ) := by
        rw [Finset.mul_sum]
    _ = (Fintype.card (Equiv.Perm (Fin r)) : ℚ)⁻¹ *
        ∑ τ : Equiv.Perm (Fin r), ∑ σ : Equiv.Perm (Fin (r+s)), f (((D.pull σ).pull p).pull τ) := by
        rw [Finset.sum_comm]
    _ = (Fintype.card (Equiv.Perm (Fin r)) : ℚ)⁻¹ *
        ∑ τ : Equiv.Perm (Fin r), ∑ σ : Equiv.Perm (Fin (r+s)), f ((D.pull σ).pull p) := by
        simp_rw [hτ]
    _ = ∑ σ : Equiv.Perm (Fin (r+s)), f ((D.pull σ).pull p) := by
        simp [Finset.sum_const, nsmul_eq_mul, hcard]


/-- Fast four-position part (the isomorphism tests have already been proved
correct on triangle-free graphs). -/
def motif4 (D : Configuration (Fin 4) Unit) : ℚ :=
  (if cycleTest D then 1 else 0) + (1 / 2) * (if matchingTest D then 1 else 0)

/-- Fast six-position part. -/
def motif6 (D : Configuration (Fin 6) Unit) : ℚ :=
  (if dominoTest D then 1 else 0) + (if pendantTest D then 1 else 0) +
    (if cycle5Test D then 1 else 0)

theorem motif4_invariant (D : Configuration (Fin 4) Unit) (τ : Equiv.Perm (Fin 4)) :
    motif4 (D.pull τ) = motif4 D := by
  simp [motif4, cycleTest_pull, matchingTest_pull]

theorem motif6_invariant (D : Configuration (Fin 6) Unit) (τ : Equiv.Perm (Fin 6)) :
    motif6 (D.pull τ) = motif6 D := by
  simp [motif6, dominoTest_pull, pendantTest_pull, cycle5Test_pull]

theorem edgeSym_encoded : ∀ p : Encoded 2 Unit,
    symmetrize (edgeIndicator ℚ) (Encoded.decode p) = edgeIndicator ℚ (Encoded.decode p) := by
  decide +kernel

theorem edgeSym_eq (D : Configuration (Fin 2) Unit) (hs : D.Simple) :
    symmetrize (edgeIndicator ℚ) D = edgeIndicator ℚ D := by
  rw [← Encoded.decode_encode D hs]
  exact edgeSym_encoded _

theorem subsetEval_pairSym (D : Configuration (Fin 7) Unit) (hs : D.Simple)
    (S : Finset (Fin 7)) :
    subsetEval (symmetrize pairRaw4) D S = subsetEval pairAverage4 D S := by
  unfold subsetEval
  split
  · exact pairSym_eq_average _ (hs.pull _)
  · rfl

theorem subsetEval_edgeSym (D : Configuration (Fin 7) Unit) (hs : D.Simple)
    (S : Finset (Fin 7)) :
    subsetEval (symmetrize (edgeIndicator ℚ)) D S = subsetEval (edgeIndicator ℚ) D S := by
  unfold subsetEval
  split
  · exact edgeSym_eq _ (hs.pull _)
  · rfl

theorem symmetrize_add' {I : Type*} [Fintype I] [DecidableEq I]
    (f g : Configuration I Unit → ℚ) (D : Configuration I Unit) :
    symmetrize (fun H => f H + g H) D = symmetrize f D + symmetrize g D := by
  simp [symmetrize, Finset.sum_add_distrib, mul_add]

theorem symmetrize_sub' {I : Type*} [Fintype I] [DecidableEq I]
    (f g : Configuration I Unit → ℚ) (D : Configuration I Unit) :
    symmetrize (fun H => f H - g H) D = symmetrize f D - symmetrize g D := by
  simp [symmetrize, Finset.sum_sub_distrib, mul_sub]

theorem symmetrize_const_mul' {I : Type*} [Fintype I] [DecidableEq I]
    (a : ℚ) (f : Configuration I Unit → ℚ) (D : Configuration I Unit) :
    symmetrize (fun H => a * f H) D = a * symmetrize f D := by
  simp only [symmetrize, ← Finset.mul_sum]
  ring

theorem rawTargetFast_decompose (D : Configuration (Fin 7) Unit) :
    rawTargetFast D =
      motif4 (D.pull (initialPositions (r := 4) (s := 3))) +
      (19 / 80) * motif6 (D.pull (initialPositions (r := 6) (s := 1))) -
      (3 / 2) * pairRaw4 (D.pull (initialPositions (r := 4) (s := 3))) +
      (6 / 25) * edgeIndicator ℚ (D.pull (initialPositions (r := 2) (s := 5))) := by
  rfl


/-- A computationally transparent enumeration of the elements of a subset.
It avoids the opaque well-founded sort used by the generic order embedding. -/
def subsetList (S : Finset (Fin 7)) : List (Fin 7) :=
  (List.finRange 7).filter (fun i => decide (i ∈ S))

theorem sort_eq_subsetList (S : Finset (Fin 7)) :
    S.sort (· ≤ ·) = subsetList S := by
  apply S.sortedLT_sort.eq_of_mem_iff
  · exact ((List.sortedLT_finRange 7).pairwise.filter _).sortedLT
  · intro i
    simp [subsetList]

/-- Transparent nth element; the default is never used in the cardinality-
checked branch. -/
def subsetPosition {r : ℕ} (S : Finset (Fin 7)) (i : Fin r) : Fin 7 :=
  ((subsetList S)[i.val]?).getD 0

theorem subsetPosition_eq (S : Finset (Fin 7)) {r : ℕ} (h : S.card = r) (i : Fin r) :
    subsetPosition S i = S.orderEmbOfFin h i := by
  have hi : i.val < (subsetList S).length := by
    rw [← sort_eq_subsetList, Finset.length_sort, h]
    exact i.isLt
  have hiSort : i.val < (S.sort (· ≤ ·)).length := by
    rw [Finset.length_sort, h]
    exact i.isLt
  have he := congrArg (fun l : List (Fin 7) => l[i.val]?) (sort_eq_subsetList S)
  simp only [List.getElem?_eq_getElem hiSort, List.getElem?_eq_getElem hi,
    Option.some.injEq] at he
  unfold subsetPosition
  rw [List.getElem?_eq_getElem hi, Option.getD_some, Finset.orderEmbOfFin_apply]
  exact he.symm

/-- Transparent subset evaluation (the default branch is only for sets of the
wrong size). -/
def subsetEvalFast {r : ℕ} (f : Configuration (Fin r) Unit → ℚ)
    (D : Configuration (Fin 7) Unit) (S : Finset (Fin 7)) : ℚ :=
  if S.card = r then f (D.pull (subsetPosition S)) else 0

theorem subsetEval_eq_fast {r : ℕ} (f : Configuration (Fin r) Unit → ℚ)
    (D : Configuration (Fin 7) Unit) (S : Finset (Fin 7)) :
    subsetEval f D S = subsetEvalFast f D S := by
  unfold subsetEval subsetEvalFast
  split
  · rename_i h
    congr 2
    funext i
    exact (subsetPosition_eq S h i).symm
  · rfl

/-- Same target as the original symmetrization, using only 35 four-subsets,
7 six-subsets and 21 pairs. -/
def subsetTarget (D : Configuration (Fin 7) Unit) : ℚ :=
  (1 / 35) * (∑ S ∈ subsets 4 3, subsetEvalFast motif4 D S) +
  (19 / 80) * ((1 / 7) * (∑ S ∈ subsets 6 1, subsetEvalFast motif6 D S)) -
  (3 / 2) * ((1 / 35) * (∑ S ∈ subsets 4 3, subsetEvalFast pairAverage4 D S)) +
  (6 / 25) * ((1 / 21) * (∑ S ∈ subsets 2 5, subsetEvalFast (edgeIndicator ℚ) D S))

theorem subset_count4 : (subsets 4 3).card = 35 := by decide +kernel
theorem subset_count6 : (subsets 6 1).card = 7 := by decide +kernel
theorem subset_count2 : (subsets 2 5).card = 21 := by decide +kernel

/-- Exact local coefficient identity, including the ρ² term and all induced
nonedge conditions. -/
theorem target_eq_subsetTarget (D : Configuration (Fin 7) Unit)
    (hs : D.Simple) (ht : D.TriangleFree) : target ℚ D = subsetTarget D := by
  rw [target_eq_fast D hs ht]
  have h4 := symmetrize_subset (r := 4) (s := 3) motif4 motif4_invariant D
  have h6 := symmetrize_subset (r := 6) (s := 1) motif6 motif6_invariant D
  have hp := symmetrize_subset (r := 4) (s := 3) (symmetrize pairRaw4)
    (symmetrize_pull_invariant pairRaw4) D
  have he := symmetrize_subset (r := 2) (s := 5) (symmetrize (edgeIndicator ℚ))
    (symmetrize_pull_invariant (edgeIndicator ℚ)) D
  rw [symmetrize_prefix_symmetrize] at hp he
  simp_rw [subsetEval_pairSym D hs] at hp
  simp_rw [subsetEval_edgeSym D hs] at he
  rw [subset_count4] at h4 hp
  rw [subset_count6] at h6
  rw [subset_count2] at he
  have hdecomp : rawTargetFast = fun D =>
      motif4 (D.pull (initialPositions (r := 4) (s := 3))) +
      (19 / 80) * motif6 (D.pull (initialPositions (r := 6) (s := 1))) -
      (3 / 2) * pairRaw4 (D.pull (initialPositions (r := 4) (s := 3))) +
      (6 / 25) * edgeIndicator ℚ (D.pull (initialPositions (r := 2) (s := 5))) :=
    funext rawTargetFast_decompose
  unfold targetFast
  rw [hdecomp]
  simp_rw [symmetrize_add', symmetrize_sub', symmetrize_const_mul']
  simp_rw [symmetrize_add', symmetrize_const_mul']
  rw [h4, h6, hp, he]
  simp_rw [subsetEval_eq_fast]
  unfold subsetTarget
  norm_num

end FiniteFlagAlgebra.Flag7SubsetTarget
