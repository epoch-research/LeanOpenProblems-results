import FormalConjecturesUtil
import Submission.Cauchy
import Submission.ClusterArithmetic
import Submission.ClusterProducts

/-!
# The power-form prime-depth cluster bound

For an increasing sequence of positive vertices at most `H`, suppose every
vertex has reduced denominator depth at least `e ≥ 1` at a prime `p` relative to
`H`. Set `k = v_p(2H)`. The original (unnormalized) pair sums have valuation
exactly `k`, and the pair differences have valuation at least `k + e`.

Clear the Cauchy matrix using the lcm `L` of the off-diagonal pair sums. The
support hypothesis bounds `L` by `(2H)^|S|`. The integral determinant certificate
then gives `p^(e*r*(r-1)) ∣ Z < L^r`. Comparing `r`-th powers gives the result.
No assumption that `p ∈ S`, or that every member of `S` is prime, is needed.
-/

namespace Erdos126Aux

open scoped BigOperators

/-- The cluster bound for an increasing sequence of neighbors. -/
theorem cluster_power_bound_of_sequence {r H p e : ℕ} {S : Finset ℕ}
    (x : Fin r → ℕ) (hmono : StrictMono x) (hpos : ∀ i, 0 < x i)
    (hmax : ∀ i, x i ≤ H)
    (hsupport : ∀ i j, i ≠ j → (x i + x j).primeFactors ⊆ S)
    (hH : 0 < H) (hp : p.Prime) (he : 1 ≤ e)
    (hdepth : ∀ i, e ≤ (sumDen H (x i)).factorization p) (hr : 2 ≤ r) :
    p ^ (e * (r - 1)) < (2 * H) ^ S.card := by
  classical
  let D := (Finset.univ : Finset (Fin r)).offDiag
  let f : Fin r × Fin r → ℕ := fun ij => x ij.1 + x ij.2
  let L := D.lcm f
  have hf : ∀ ij ∈ D, 0 < f ij := by
    intro ij _
    exact Nat.add_pos_left (hpos ij.1) _
  have hL : 0 < L := Nat.pos_of_ne_zero
    (Finset.lcm_ne_zero_iff.mpr (fun ij hij => (hf ij hij).ne'))
  have hLbound : L ≤ (2 * H) ^ S.card := by
    apply lcm_le_pow_card_of_primeFactors_subset D f S (by omega) hf
    · intro ij _
      dsimp [f]
      have := hmax ij.1
      have := hmax ij.2
      omega
    · intro ij hij
      exact hsupport ij.1 ij.2 (Finset.mem_offDiag.mp hij).2.2
  have hclears : ∀ i j, i ≠ j → x i + x j ∣ L := by
    intro i j hij
    exact Finset.dvd_lcm (s := D) (f := f) (b := (i, j))
      (Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩)
  obtain ⟨Z, hZ, hZlt, hidentity⟩ :=
    exists_nat_cauchy_certificate x hmono hpos hr L hL hclears
  have hpair (i j : Fin r) (hij : i < j) :
      e + (x i + x j).factorization p ≤ (x j - x i).factorization p := by
    rw [cluster_pair_sum_factorization hp hH (hpos i) (hpos j) he
      (hdepth i) (hdepth j)]
    have hd := cluster_pair_diff_dvd hp hH (hpos i) (hpos j) he
      (hdepth i) (hdepth j)
    have hf := (hp.pow_dvd_iff_le_factorization
      (Nat.sub_pos_of_lt (hmono hij)).ne').mp hd
    omega
  have hgap : e * clusterPairCount r + (pairSumProd x).factorization p ≤
      (natPairDiffProd x).factorization p := by
    rw [natPairSumProd_factorization hpos, natPairDiffProd_factorization hmono]
    unfold clusterPairCount
    simp_rw [Finset.mul_sum, mul_one]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j hj
    exact hpair i j (Finset.mem_Ioi.mp hj)
  have hgap2 : e * (r * (r - 1)) + 2 * (pairSumProd x).factorization p ≤
      2 * (natPairDiffProd x).factorization p := by
    calc
      e * (r * (r - 1)) + 2 * (pairSumProd x).factorization p =
          2 * (e * clusterPairCount r + (pairSumProd x).factorization p) := by
        rw [← two_mul_clusterPairCount]
        ring
      _ ≤ _ := Nat.mul_le_mul_left 2 hgap
  have hP0 : pairSumProd x ≠ 0 := (natPairSumProd_pos hpos).ne'
  have hV0 : natPairDiffProd x ≠ 0 := (natPairDiffProd_pos hmono).ne'
  have hfact : Z.factorization p + 2 * (pairSumProd x).factorization p =
      r * L.factorization p + 2 * (natPairDiffProd x).factorization p := by
    have hh := congrArg (fun n : ℕ => n.factorization p) hidentity
    simpa only [Nat.factorization_mul hZ.ne' (pow_ne_zero 2 hP0),
      Nat.factorization_mul (pow_ne_zero r hL.ne') (pow_ne_zero 2 hV0),
      Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] using hh
  have hexp : e * (r * (r - 1)) ≤ Z.factorization p := by omega
  have hdiv : p ^ (e * (r * (r - 1))) ∣ Z :=
    (hp.pow_dvd_iff_le_factorization hZ.ne').mpr hexp
  apply lt_of_pow_lt_pow_left' r
  calc
    (p ^ (e * (r - 1))) ^ r = p ^ (e * (r * (r - 1))) := by
      rw [← pow_mul]
      congr 1
      ring
    _ ≤ Z := Nat.le_of_dvd hZ hdiv
    _ < L ^ r := hZlt
    _ ≤ ((2 * H) ^ S.card) ^ r := Nat.pow_le_pow_left hLbound r

/-- The cluster bound for an arbitrary finite neighbor set contained in `A`.
The set need not be the full depth filter, and `p` need not be a member of `S`. -/
theorem cluster_power_bound_of_subset {A T S : Finset ℕ} {H p e : ℕ}
    (hH : H ∈ A) (hpositive : ∀ a ∈ A, 0 < a) (hmax : ∀ a ∈ A, a ≤ H)
    (hsupport : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a + b).primeFactors ⊆ S)
    (hT : T ⊆ A) (hp : p.Prime) (he : 1 ≤ e)
    (hdepth : ∀ a ∈ T, e ≤ (sumDen H a).factorization p) (hr : 2 ≤ T.card) :
    p ^ (e * (T.card - 1)) < (2 * H) ^ S.card := by
  let x := T.orderEmbOfFin rfl
  have hx : ∀ i, x i ∈ T := T.orderEmbOfFin_mem rfl
  apply cluster_power_bound_of_sequence x x.strictMono
    (fun i => hpositive _ (hT (hx i))) (fun i => hmax _ (hT (hx i)))
    (fun i j hij => hsupport _ (hT (hx i)) _ (hT (hx j)) (x.injective.ne hij))
    (hpositive H hH) hp he (fun i => hdepth _ (hx i)) hr

/-- Power-form cluster bound for the full denominator-depth filter. -/
theorem cluster_power_bound {A S : Finset ℕ} {H p e : ℕ}
    (hH : H ∈ A) (hpositive : ∀ a ∈ A, 0 < a) (hmax : ∀ a ∈ A, a ≤ H)
    (hsupport : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a + b).primeFactors ⊆ S)
    (hp : p.Prime) (he : 1 ≤ e)
    (hr : 2 ≤ (A.filter (fun a => a ≠ H ∧ e ≤ (sumDen H a).factorization p)).card) :
    p ^ (e * ((A.filter (fun a => a ≠ H ∧ e ≤ (sumDen H a).factorization p)).card - 1)) <
      (2 * H) ^ S.card := by
  apply cluster_power_bound_of_subset hH hpositive hmax hsupport
    (Finset.filter_subset _ _) hp he ?_ hr
  intro a ha
  exact (Finset.mem_filter.mp ha).2.2

end Erdos126Aux
