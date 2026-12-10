import FormalConjecturesUtil

/-!
# Bounded-degree divided differences and determinant separators

All divided differences may be taken over an arbitrary coefficient ring; in particular, the
basepoint can lie in a polynomial coefficient algebra or in a local quotient.
-/

namespace Erdos1083.Bezoutian

open MvPolynomial Finset

variable {ι : Type*} [Fintype ι] {L : Type*} [CommRing L]

private lemma mono_diff (y : ι → L) (c : L) (d : ι →₀ ℕ) :
    ∃ h : ι → MvPolynomial ι L,
      (∀ i, (h i).totalDegree ≤ d.sum (fun _ n ↦ n)) ∧
      monomial d c - C ((eval y) (monomial d c)) = ∑ i, h i * (X i - C (y i)) := by
  classical
  rcases subsingleton_or_nontrivial L with hL | hL
  · exact ⟨0, by simp, Subsingleton.elim _ _⟩
  suffices aux : ∀ (s : ι →₀ ℕ) (k : ℕ), s.sum (fun _ n ↦ n) = k →
      ∃ h : ι → MvPolynomial ι L, (∀ i, (h i).totalDegree ≤ k) ∧
        monomial s c - C ((eval y) (monomial s c)) = ∑ i, h i * (X i - C (y i)) by
    exact aux d _ rfl
  intro s k
  induction k generalizing s with
  | zero =>
    intro hs
    have hm : s = 0 := by
      have hm : Finsupp.toMultiset s = 0 := Multiset.card_eq_zero.mp ((Finsupp.card_toMultiset s).trans hs)
      ext j
      simp [← Finsupp.count_toMultiset s j, hm]
    subst s
    exact ⟨0, by simp, by simp [← C_apply]⟩
  | succ k ih =>
    intro hs
    have hne : s ≠ 0 := by rintro rfl; simp at hs
    obtain ⟨j,hj⟩ := Finsupp.ne_iff.mp hne
    have hj' : s j ≠ 0 := by simpa using hj
    let s' := s - Finsupp.single j 1
    have hadd : s' + Finsupp.single j 1 = s := Finsupp.sub_add_single_one_cancel hj'
    have hs' : s'.sum (fun _ n ↦ n) = k := by
      rw [← hadd, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at hs
      simpa using hs
    obtain ⟨h,hdeg,heq⟩ := ih s' hs'
    refine ⟨fun i => h i * X j + if i = j then C ((eval y) (monomial s' c)) else 0, ?_, ?_⟩
    · intro i
      apply (totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact (totalDegree_mul _ _).trans (by simpa [Nat.succ_eq_add_one] using hdeg i)
      · split <;> simp
    · simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq' _ j, if_pos (Finset.mem_univ _), ← hadd, monomial_add_single, pow_one,
        map_mul, eval_X, map_mul]
      have he : (∑ i, h i * X j * (X i - C (y i))) =
          (monomial s' c - C ((eval y) (monomial s' c))) * X j := by
        rw [heq, Finset.sum_mul]; apply Finset.sum_congr rfl; intro i hi; ring
      rw [he]; ring

/-- Write `f(X)-f(y)` in the generators `X i-C(y i)` with linear-in-degree coefficients. -/
lemma exists_dividedDifference (y : ι → L) (f : MvPolynomial ι L) :
    ∃ h : ι → MvPolynomial ι L,
      (∀ i, (h i).totalDegree ≤ f.totalDegree) ∧
      f - C ((eval y) f) = ∑ i, h i * (X i - C (y i)) := by
  classical
  choose H hdeg heq using fun s : ι →₀ ℕ => mono_diff y (coeff s f) s
  refine ⟨fun i => ∑ s ∈ f.support, H s i, ?_, ?_⟩
  · intro i
    exact (totalDegree_finsetSum _ _).trans <| Finset.sup_le fun s hs =>
      (hdeg s i).trans (le_totalDegree hs)
  · calc
      f - C ((eval y) f) = ∑ s ∈ f.support, (monomial s (coeff s f) -
            C ((eval y) (monomial s (coeff s f)))) := by
        rw [Finset.sum_sub_distrib, support_sum_monomial_coeff, ← map_sum, ← map_sum,
          support_sum_monomial_coeff]
      _ = _ := by simp_rw [heq, Finset.sum_mul]; rw [Finset.sum_comm]

/-- An entrywise degree bound gives an additive degree bound for a determinant, even if
some coefficients are nilpotent. -/
lemma totalDegree_det_le [DecidableEq ι] {σ : Type*} (A : Matrix ι ι (MvPolynomial σ L)) (D : ℕ)
    (hA : ∀ i j, (A i j).totalDegree ≤ D) : A.det.totalDegree ≤ Fintype.card ι * D := by
  classical
  rw [Matrix.det_apply]
  apply (totalDegree_finsetSum _ _).trans (Finset.sup_le fun π _ => ?_)
  have hh : (∏ i, A (π i) i).totalDegree ≤ Fintype.card ι * D :=
    (totalDegree_finsetProd _ _).trans <| calc
      _ ≤ ∑ _i : ι, D := Finset.sum_le_sum (fun i _ => hA (π i) i)
      _ = _ := by simp
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simpa [h] using hh

/-- Determinant vanishing off the chosen component, over arbitrary coefficient rings. -/
lemma eval_det_eq_zero [DecidableEq ι] (q y : ι → L) (A : Matrix ι ι (MvPolynomial ι L))
    (h : ∀ i, ∑ j, eval q (A i j) * (q j - y j) = 0)
    (hsep : ∃ j, IsUnit (q j - y j)) : (eval q) A.det = 0 := by
  obtain ⟨j,hj⟩ := hsep
  rw [RingHom.map_det]
  apply Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors
      (v := fun k ↦ q k - y k) _ hj.mem_nonZeroDivisors
  ext i
  exact h i

/-- Applying a scalar linear functional coefficientwise. -/
noncomputable def coeffPost {K : Type*} [Field K] [Algebra K L] {σ : Type*}
    (φ : L →ₗ[K] K) (p : MvPolynomial σ L) : MvPolynomial σ K :=
  ∑ d ∈ p.support, monomial d (φ (p.coeff d))

lemma coeffPost_totalDegree_le {K : Type*} [Field K] [Algebra K L] {σ : Type*}
    (φ : L →ₗ[K] K) (p : MvPolynomial σ L) : (coeffPost φ p).totalDegree ≤ p.totalDegree := by
  apply (totalDegree_finsetSum _ _).trans <| Finset.sup_le fun d hd =>
    (totalDegree_monomial_le _ _).trans (le_totalDegree hd)

lemma eval_coeffPost {K : Type*} [Field K] [Algebra K L] {σ : Type*}
    (q : σ → K) (φ : L →ₗ[K] K) (p : MvPolynomial σ L) :
    eval q (coeffPost φ p) = φ (eval (algebraMap K L ∘ q) p) := by
  classical
  unfold coeffPost
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, eval_monomial]
  apply Finset.sum_congr rfl
  intro d hd
  change φ (coeff d p) * (∏ j ∈ d.support, q j ^ d j) =
      φ ((coeff d p) * (∏ j ∈ d.support, algebraMap K L (q j) ^ d j))
  simp only [← map_pow, ← map_prod]
  rw [mul_comm (coeff d p), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

end Erdos1083.Bezoutian