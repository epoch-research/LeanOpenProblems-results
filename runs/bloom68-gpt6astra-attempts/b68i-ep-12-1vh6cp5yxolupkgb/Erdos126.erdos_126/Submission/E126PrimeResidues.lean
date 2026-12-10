import Submission.E126ResidueRelations

/-! The complete arithmetic `ThresholdData` certificate for a positive natural pair-sum clique.
The equivalence classes deliberately retain one-sided fibers; the subsequent generic
threshold-fiber construction may discard inactive fibers. -/
namespace E126Architecture
open Nat Finset Erdos126Baseline

lemma sum_log_factorization_eq {n : ℕ} {S : Finset ℕ} (hS : n.primeFactors ⊆ S) :
    (∑ p ∈ S, Real.log p * (n.factorization p : ℝ)) = Real.log n := by
  rw [factorization_log]
  symm
  simp_rw [mul_comm (Real.log _)]
  apply Finset.sum_subset hS
  intro p _ hp
  have he : n.factorization p = 0 := Finsupp.notMem_support_iff.mp
    (by simpa only [Nat.support_factorization] using hp)
  simp [he]

lemma sum_log_factorization_le (n : ℕ) (S : Finset ℕ) :
    (∑ p ∈ S, Real.log p * (n.factorization p : ℝ)) ≤ Real.log n := by
  rw [← sum_log_factorization_eq (S := S ∪ n.primeFactors) subset_union_right]
  exact Finset.sum_le_sum_of_subset_of_nonneg subset_union_left
    (fun p _ _ => mul_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg _))

lemma natRatioSum_self {a : ℕ} (ha : 0 < a) : natRatioSum a a = 2 := by
  simp [natRatioSum, Interfaces.ratioSum, ha.ne']

lemma flat_natRatioSum_supported {I : Type*} (a : I → ℕ) (ha : ∀ i, 0 < a i)
    (S : Finset ℕ) (hS : ∀ i j, i ≠ j → (a i+a j).primeFactors ⊆ S) (i j : I) :
    (flat (natRatioSum (a i) (a j))).primeFactors ⊆ S := by
  by_cases hij : i = j
  · subst j
    simp [natRatioSum_self (ha i), flat]
  · exact (Nat.primeFactors_mono
      ((flat_dvd _).trans (natRatioSum_dvd_add (ha i) (ha j)))
      (by have := ha i; omega)).trans (hS i j hij)

lemma primeResidue_common_log_bound {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (H : S → ℕ) :
    (∑ p : S, Real.log (p : ℕ) *
      (commonLevelCount (H p) (primeResidueRel p) a b : ℝ)) ≤ 2 * natPairF a b := by
  have hc : 0 < flat (natRatioSum a b) := flat_pos (natRatioSum_pos ha hb)
  have hd : 0 < flat (natRatioDiff a b) := flat_pos (natRatioDiff_pos ha hb hab)
  have hlog : Real.log (flat (natRatioDiff a b) : ℕ) ≤
      Real.log (flat (natRatioSum a b) : ℕ) :=
    Real.log_le_log (by exact_mod_cast hd) (by exact_mod_cast flat_natRatioDiff_le ha hb)
  have hsum (n : ℕ) :
      (∑ p : S, Real.log (p : ℕ) * (n.factorization p : ℝ)) ≤ Real.log n := by
    rw [← Finset.sum_subtype S (fun _ => Iff.rfl)
      (fun p : ℕ => Real.log p * (n.factorization p : ℝ))]
    exact sum_log_factorization_le n S
  calc
    _ ≤ ∑ p : S, Real.log (p : ℕ) *
        (((flat (natRatioSum a b)).factorization p : ℝ) +
          ((flat (natRatioDiff a b)).factorization p : ℝ)) := by
      apply Finset.sum_le_sum
      intro p _
      apply mul_le_mul_of_nonneg_left _ (Real.log_natCast_nonneg _)
      exact_mod_cast primeResidueRel_common_count_le ha hb hab (hS p p.property)
    _ = (∑ p : S, Real.log (p : ℕ) * ((flat (natRatioSum a b)).factorization p : ℝ)) +
        ∑ p : S, Real.log (p : ℕ) * ((flat (natRatioDiff a b)).factorization p : ℝ) := by
      simp only [mul_add, Finset.sum_add_distrib]
    _ ≤ Real.log (flat (natRatioSum a b) : ℕ) + Real.log (flat (natRatioDiff a b) : ℕ) :=
      add_le_add (hsum _) (hsum _)
    _ ≤ 2 * natPairF a b := by rw [natPairF_eq_log ha hb]; linarith

/-- Uniform finite height: the maximum corrected reduced-sum valuation over all ordered pairs. -/
noncomputable def primeResidueHeight {I : Type*} [Fintype I] (a : I → ℕ) (p : ℕ) : ℕ :=
  (Finset.univ : Finset (I × I)).sup (fun ij => (flat (natRatioSum (a ij.1) (a ij.2))).factorization p)

set_option maxHeartbeats 800000 in
/-- The arithmetic construction of the exact data contract in `E126ThresholdData`. -/
noncomputable def natPrimeThresholdData {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℕ) (ha : ∀ i, 0 < a i) (hinj : Function.Injective a)
    (S : Finset ℕ) (hprime : ∀ p ∈ S, p.Prime)
    (hsupport : ∀ i j, i ≠ j → (a i+a j).primeFactors ⊆ S) :
    ThresholdData (P := S) (fun i j => natPairF (a i) (a j)) where
  height p := primeResidueHeight a p
  rel p h i j := primeResidueRel p h (a i) (a j)
  rel_equiv p h := {
    refl := fun i => (primeResidueRel_equivalence p h).refl (a i)
    symm := fun h => (primeResidueRel_equivalence p _).symm h
    trans := fun h h' => (primeResidueRel_equivalence p _).trans h h' }
  rel_mono p _ _ _ _ hh hr := primeResidueRel_mono p hh hr
  sign p i := primeColor p (a i)
  depth p i j := (flat (natRatioSum (a i) (a j))).factorization p
  depth_le p i j := Finset.le_sup (f := fun ij : I × I =>
    (flat (natRatioSum (a ij.1) (a ij.2))).factorization (p : ℕ)) (Finset.mem_univ (i,j))
  threshold p h i j hh _ := primeResidueRel_threshold (ha i) (ha j) (hprime p p.property) hh
  weight p := Real.log (p : ℕ)
  weight_nonneg p := Real.log_natCast_nonneg _
  pair_log i j := by
    rw [natPairF_eq_log (ha i) (ha j), ← Finset.sum_subtype S (fun _ => Iff.rfl)
      (fun p : ℕ => Real.log p * ((flat (natRatioSum (a i) (a j))).factorization p : ℝ))]
    exact (sum_log_factorization_eq (flat_natRatioSum_supported a ha S hsupport i j)).symm
  common_bound i j hij := primeResidue_common_log_bound (ha i) (ha j)
    (fun he => hij (hinj he)) S hprime (fun p => primeResidueHeight a p)

/-- Every finite injective positive natural pair-sum clique has the required threshold data. -/
theorem nonempty_thresholdData_natPairF {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℕ) (ha : ∀ i, 0 < a i) (hinj : Function.Injective a)
    (S : Finset ℕ) (hprime : ∀ p ∈ S, p.Prime)
    (hsupport : ∀ i j, i ≠ j → (a i+a j).primeFactors ⊆ S) :
    Nonempty (ThresholdData (P := S) (fun i j => natPairF (a i) (a j))) :=
  ⟨natPrimeThresholdData a ha hinj S hprime hsupport⟩

end E126Architecture
