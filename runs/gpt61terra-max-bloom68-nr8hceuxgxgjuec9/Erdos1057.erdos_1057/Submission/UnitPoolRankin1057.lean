import Submission.LambdaFiber1057
import Submission.Audit
import Submission.LambdaAsymptotic1057

/-!
# Finite Rankin bound with the unit predecessor-prime pool

We count squarefree integers whose prime predecessors divide `L` and which are
coprime to `L`.  The corresponding prime pool excludes prime divisors of `L`,
rather than using the larger pool of all admissible predecessor primes.
The estimates are finite and independent of the admitted Spec assertions.
-/

open Nat Real Finset Set
open scoped BigOperators

namespace Erdos1057UnitPoolRankin

/-- Primes with `p - 1 ∣ L` that are units modulo `L`. -/
noncomputable def unitPool (L : ℕ) : Finset ℕ := by
  classical
  exact (Erdos1057LambdaFiber.shiftedPrimePool L).filter (fun p => Nat.Coprime p L)

/-- Squarefree integers up to `X`, coprime to `L`, with each prime predecessor
    dividing `L`. -/
def unitPredecessorFiber (L : ℕ) (X : ℝ) : Set ℕ :=
  {n | Squarefree n ∧ (n : ℝ) ≤ X ∧ Nat.Coprime n L ∧
    ∀ p : ℕ, p.Prime → p ∣ n → p - 1 ∣ L}

theorem mem_unitPool {L p : ℕ} :
    p ∈ unitPool L ↔ p ≤ L + 1 ∧ p.Prime ∧ p - 1 ∣ L ∧ p.Coprime L := by
  classical
  simp [unitPool, Erdos1057LambdaFiber.mem_shiftedPrimePool, and_assoc]

/-- The set being counted is finite, even for a negative cutoff. -/
theorem unitPredecessorFiber_finite (L : ℕ) (X : ℝ) :
    (unitPredecessorFiber L X).Finite := by
  apply (Erdos1057LambdaFiber.predecessorFiber_finite L X).subset
  intro n hn
  exact ⟨hn.1, hn.2.1, hn.2.2.2⟩

/-- Subsets of the unit pool whose prime product is at most the cutoff. -/
noncomputable def boundedUnitPoolSubsets (L : ℕ) (X : ℝ) : Finset (Finset ℕ) := by
  classical
  exact (unitPool L).powerset.filter (fun t => (∏ p ∈ t, (p : ℝ)) ≤ X)

/-- Rankin's inequality for the bounded subsets of the unit pool. -/
theorem boundedUnitPoolSubsets_card_le (L : ℕ) (X s : ℝ) (hX : 0 ≤ X) (hs : 0 ≤ s) :
    ((boundedUnitPoolSubsets L X).card : ℝ) ≤
      X ^ s * ∏ p ∈ unitPool L, (1 + (p : ℝ) ^ (-s)) := by
  classical
  let F := boundedUnitPoolSubsets L X
  have hpoint : ∀ t ∈ F, (1 : ℝ) ≤ X ^ s * ∏ p ∈ t, (p : ℝ) ^ (-s) := by
    intro t ht
    have ht' : t ⊆ unitPool L ∧ (∏ p ∈ t, (p : ℝ)) ≤ X := by
      simpa [F, boundedUnitPoolSubsets] using ht
    have hp : ∀ p ∈ t, 0 < (p : ℝ) := by
      intro p hp
      exact_mod_cast (mem_unitPool.mp (ht'.1 hp)).2.1.pos
    have hprod : 0 < ∏ p ∈ t, (p : ℝ) := Finset.prod_pos hp
    have hpow : (∏ p ∈ t, (p : ℝ)) ^ s ≤ X ^ s :=
      Real.rpow_le_rpow hprod.le ht'.2 hs
    have hdiv : (1 : ℝ) ≤ X ^ s / (∏ p ∈ t, (p : ℝ)) ^ s :=
      (one_le_div (Real.rpow_pos_of_pos hprod s)).mpr hpow
    simpa only [Real.finsetProd_rpow t (fun p ↦ (p : ℝ))
      (fun p hpt ↦ (hp p hpt).le) (-s), Real.rpow_neg hprod.le,
      div_eq_mul_inv] using hdiv
  calc
    ((boundedUnitPoolSubsets L X).card : ℝ) = ∑ t ∈ F, (1 : ℝ) := by simp [F]
    _ ≤ ∑ t ∈ F, X ^ s * ∏ p ∈ t, (p : ℝ) ^ (-s) :=
      Finset.sum_le_sum hpoint
    _ = X ^ s * ∑ t ∈ F, ∏ p ∈ t, (p : ℝ) ^ (-s) := by rw [Finset.mul_sum]
    _ ≤ X ^ s * ∑ t ∈ (unitPool L).powerset,
        ∏ p ∈ t, (p : ℝ) ^ (-s) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hX _)
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.filter_subset _ _
      · intro t ht hnot
        exact Finset.prod_nonneg fun p hp ↦ Real.rpow_nonneg (Nat.cast_nonneg p) _
    _ = X ^ s * ∏ p ∈ unitPool L, (1 + (p : ℝ) ^ (-s)) := by
      rw [Finset.prod_one_add]

/-- Each number in the fiber is the product of a bounded subset of the unit
    pool.  Unique factorization supplies the required covering. -/
theorem unitPredecessorFiber_card_le_prime_product (L : ℕ) (X s : ℝ)
    (hL : 1 ≤ L) (hX : 0 ≤ X) (hs : 0 ≤ s) :
    ((unitPredecessorFiber L X).ncard : ℝ) ≤
      X ^ s * ∏ p ∈ unitPool L, (1 + (p : ℝ) ^ (-s)) := by
  classical
  let F := boundedUnitPoolSubsets L X
  let T : Set ℕ := ((F.image fun t ↦ ∏ p ∈ t, p : Finset ℕ) : Set ℕ)
  have hsub : unitPredecessorFiber L X ⊆ T := by
    intro n hn
    have hsq : Squarefree n := hn.1
    have hp : n.primeFactors ⊆ unitPool L := by
      intro p hp
      obtain ⟨hprime, hdiv, _⟩ := Nat.mem_primeFactors.mp hp
      have hpred : p - 1 ∣ L := hn.2.2.2 p hprime hdiv
      have hpredle : p - 1 ≤ L := Nat.le_of_dvd (by omega) hpred
      have hcoprime : p.Coprime L := hn.2.2.1.coprime_dvd_left hdiv
      exact mem_unitPool.mpr ⟨by omega, hprime, hpred, hcoprime⟩
    have hprod : (∏ p ∈ n.primeFactors, p) = n :=
      Nat.prod_primeFactors_of_squarefree hsq
    have hprodR : (∏ p ∈ n.primeFactors, (p : ℝ)) = (n : ℝ) := by
      rw [← Nat.cast_prod, hprod]
    have hF : n.primeFactors ∈ F := by
      change n.primeFactors ∈ boundedUnitPoolSubsets L X
      simp only [boundedUnitPoolSubsets, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hp, hprodR ▸ hn.2.1⟩
    change n ∈ F.image _
    exact Finset.mem_image.mpr ⟨n.primeFactors, hF, hprod⟩
  have hcard : (unitPredecessorFiber L X).ncard ≤ F.card := by
    calc
      (unitPredecessorFiber L X).ncard ≤ T.ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = (F.image fun t ↦ ∏ p ∈ t, p).card := Set.ncard_coe_finset _
      _ ≤ F.card := Finset.card_image_le
  have hcardR : ((unitPredecessorFiber L X).ncard : ℝ) ≤ (F.card : ℝ) := by
    exact_mod_cast hcard
  exact hcardR.trans (boundedUnitPoolSubsets_card_le L X s hX hs)

/-- Finite Rankin bound with precisely the unit predecessor-prime pool.  The
    boundary values `X = 0` and `s = 0` are included. -/
theorem unitPredecessorFiber_rankin (L : ℕ) (X s : ℝ)
    (hL : 1 ≤ L) (hX : 0 ≤ X) (hs : 0 ≤ s) :
    ((unitPredecessorFiber L X).ncard : ℝ) ≤
      X ^ s * Real.exp (∑ p ∈ unitPool L, (p : ℝ) ^ (-s)) := by
  calc
    _ ≤ X ^ s * ∏ p ∈ unitPool L, (1 + (p : ℝ) ^ (-s)) :=
      unitPredecessorFiber_card_le_prime_product L X s hL hX hs
    _ ≤ X ^ s * Real.exp (∑ p ∈ unitPool L, (p : ℝ) ^ (-s)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hX _)
      exact Real.prod_one_add_le_exp_sum _ (fun p ↦ Real.rpow_nonneg (Nat.cast_nonneg p) _)

/-- Equivalent description by divisibility of the Carmichael exponent. -/
def unitLambdaFiber (L : ℕ) (X : ℝ) : Set ℕ :=
  {n | Squarefree n ∧ (n : ℝ) ≤ X ∧ Nat.Coprime n L ∧
    ArithmeticFunction.carmichael n ∣ L}

theorem unitLambdaFiber_eq_unitPredecessorFiber (L : ℕ) (X : ℝ) :
    unitLambdaFiber L X = unitPredecessorFiber L X := by
  ext n
  constructor
  · intro hn
    exact ⟨hn.1, hn.2.1, hn.2.2.1,
      (Erdos1057LambdaFiber.predecessor_iff_lambda hn.1).mpr hn.2.2.2⟩
  · intro hn
    exact ⟨hn.1, hn.2.1, hn.2.2.1,
      (Erdos1057LambdaFiber.predecessor_iff_lambda hn.1).mp hn.2.2.2⟩

theorem unitLambdaFiber_finite (L : ℕ) (X : ℝ) : (unitLambdaFiber L X).Finite := by
  rw [unitLambdaFiber_eq_unitPredecessorFiber]
  exact unitPredecessorFiber_finite L X

/-- The same unit-pool estimate for the squarefree `λ(n) ∣ L` fiber. -/
theorem unitLambdaFiber_rankin (L : ℕ) (X s : ℝ)
    (hL : 1 ≤ L) (hX : 0 ≤ X) (hs : 0 ≤ s) :
    ((unitLambdaFiber L X).ncard : ℝ) ≤
      X ^ s * Real.exp (∑ p ∈ unitPool L, (p : ℝ) ^ (-s)) := by
  rw [unitLambdaFiber_eq_unitPredecessorFiber]
  exact unitPredecessorFiber_rankin L X s hL hX hs

/-- Actual Carmichael numbers up to `X` with exactly the prescribed `λ` value. -/
def exactCarmichaelFiber (L : ℕ) (X : ℝ) : Set ℕ :=
  {n | IsCarmichael n ∧ (n : ℝ) ≤ X ∧ ArithmeticFunction.carmichael n = L}

/-- Korselt's criterion and `λ(n) ∣ n - 1` put an exact Carmichael fiber in
    the coprime predecessor fiber. -/
theorem exactCarmichaelFiber_subset (L : ℕ) (X : ℝ) :
    exactCarmichaelFiber L X ⊆ unitPredecessorFiber L X := by
  intro n hn
  have hc : IsCarmichael n := hn.1
  have hnlarge : 1 < n := (Erdos1057Audit.carmichael_composite hc).1
  have hsq : Squarefree n := ((Erdos1057Audit.carmichael_iff_korselt n).mp hc).2.2.1
  have hLpred : L ∣ n - 1 := by
    have h := ((Erdos1057Audit.carmichael_iff_lambda n).mp hc).2.2
    rw [hn.2.2] at h
    exact h
  have hnc : n.Coprime L :=
    ((Nat.coprime_self_sub_right (show 1 ≤ n by omega)).mpr
      (Nat.coprime_one_right n)).coprime_dvd_right hLpred
  have hlam : ArithmeticFunction.carmichael n ∣ L := by
    rw [hn.2.2]
  exact ⟨hsq, hn.2.1, hnc,
    (Erdos1057LambdaFiber.predecessor_iff_lambda hsq).mpr hlam⟩

theorem exactCarmichaelFiber_finite (L : ℕ) (X : ℝ) :
    (exactCarmichaelFiber L X).Finite :=
  (unitPredecessorFiber_finite L X).subset (exactCarmichaelFiber_subset L X)

/-- Consequently, the unit-pool bound holds for actual Carmichael numbers with
    exact `λ(n) = L`, not merely for an auxiliary squarefree fiber. -/
theorem exactCarmichaelFiber_rankin (L : ℕ) (X s : ℝ)
    (hL : 1 ≤ L) (hX : 0 ≤ X) (hs : 0 ≤ s) :
    ((exactCarmichaelFiber L X).ncard : ℝ) ≤
      X ^ s * Real.exp (∑ p ∈ unitPool L, (p : ℝ) ^ (-s)) := by
  have hcard : (exactCarmichaelFiber L X).ncard ≤ (unitPredecessorFiber L X).ncard :=
    Set.ncard_le_ncard (exactCarmichaelFiber_subset L X) (unitPredecessorFiber_finite L X)
  have hcardR : ((exactCarmichaelFiber L X).ncard : ℝ) ≤
      ((unitPredecessorFiber L X).ncard : ℝ) := by
    exact_mod_cast hcard
  exact hcardR.trans (unitPredecessorFiber_rankin L X s hL hX hs)

/-- The weighted sum over actual unit primes whose predecessors divide `L`. -/
noncomputable def unitPoolWeight (L : ℕ) (δ : ℝ) : ℝ :=
  ∑ p ∈ unitPool L, (p : ℝ) ^ (-(1 - δ))

/-- A small unit-pool weight yields a fixed power bound for this exact fiber.
The weight hypothesis is not known uniformly for the small positive `δ`
needed to settle the full Carmichael counting conjecture. -/
theorem exactCarmichaelFiber_le_of_weight (L : ℕ) (X δ c : ℝ)
    (hL : 1 ≤ L) (hX : 0 < X) (hδ : δ ≤ 1)
    (hW : unitPoolWeight L δ ≤ c * δ * Real.log X) :
    ((exactCarmichaelFiber L X).ncard : ℝ) ≤ X ^ (1 - (1 - c) * δ) := by
  have hs : 0 ≤ 1 - δ := by linarith
  calc
    ((exactCarmichaelFiber L X).ncard : ℝ) ≤
        X ^ (1 - δ) * Real.exp (unitPoolWeight L δ) := by
      simpa only [unitPoolWeight] using
        exactCarmichaelFiber_rankin L X (1 - δ) hL hX.le hs
    _ ≤ X ^ (1 - δ) * Real.exp (c * δ * Real.log X) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hW) (Real.rpow_nonneg hX.le _)
    _ = X ^ (1 - (1 - c) * δ) := by
      rw [Real.rpow_def_of_pos hX, ← Real.exp_add, Real.rpow_def_of_pos hX]
      congr 1
      ring

/-- Carmichael numbers whose exact exponent is below `Y` and whose unit-pool
weight is below the indicated threshold. -/
def lowLambdaLowWeightSet (X Y δ c : ℝ) : Set ℕ :=
  {n | IsCarmichael n ∧ (n : ℝ) ≤ X ∧
    (ArithmeticFunction.carmichael n : ℝ) ≤ Y ∧
    unitPoolWeight (ArithmeticFunction.carmichael n) δ ≤ c * δ * Real.log X}

/-- Summing the exact-fiber Rankin bound over all low exponent values. -/
theorem lowLambdaLowWeightSet_ncard_le (X Y δ c : ℝ)
    (hX : 0 < X) (hY : 0 ≤ Y) (hδ : δ ≤ 1) :
    ((lowLambdaLowWeightSet X Y δ c).ncard : ℝ) ≤
      Y * X ^ (1 - (1 - c) * δ) := by
  classical
  let I : Finset ℕ := (Finset.Icc 1 ⌊Y⌋₊).filter
    (fun L ↦ unitPoolWeight L δ ≤ c * δ * Real.log X)
  let F : ℕ → Finset ℕ := fun L ↦ (exactCarmichaelFiber_finite L X).toFinset
  let U : Finset ℕ := I.biUnion F
  have hsub : lowLambdaLowWeightSet X Y δ c ⊆ (U : Set ℕ) := by
    intro n hn
    rcases hn with ⟨hc, hnX, hnY, hnW⟩
    have hnlarge : 1 < n := (Erdos1057Audit.carmichael_composite hc).1
    have hdvd : ArithmeticFunction.carmichael n ∣ n - 1 :=
      (Erdos1057Audit.carmichael_iff_lambda n).mp hc |>.2.2
    have hlampos : 0 < ArithmeticFunction.carmichael n :=
      Nat.pos_of_dvd_of_pos hdvd (by omega)
    have hL : ArithmeticFunction.carmichael n ∈ I := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_Icc.mpr ⟨hlampos, Nat.le_floor hnY⟩, hnW⟩
    have hnF : n ∈ F (ArithmeticFunction.carmichael n) := by
      change n ∈ (exactCarmichaelFiber_finite (ArithmeticFunction.carmichael n) X).toFinset
      apply (Set.Finite.mem_toFinset (exactCarmichaelFiber_finite _ X)).mpr
      exact ⟨hc, hnX, rfl⟩
    change n ∈ U
    exact Finset.mem_biUnion.mpr ⟨ArithmeticFunction.carmichael n, hL, hnF⟩
  have hcard : (lowLambdaLowWeightSet X Y δ c).ncard ≤ ∑ L ∈ I, (F L).card := by
    calc
      _ ≤ (U : Set ℕ).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet U)
      _ = U.card := Set.ncard_coe_finset U
      _ ≤ ∑ L ∈ I, (F L).card := Finset.card_biUnion_le
  have hcardR : ((lowLambdaLowWeightSet X Y δ c).ncard : ℝ) ≤
      ∑ L ∈ I, ((F L).card : ℝ) := by
    have h : ((lowLambdaLowWeightSet X Y δ c).ncard : ℝ) ≤
        ((∑ L ∈ I, (F L).card : ℕ) : ℝ) := by exact_mod_cast hcard
    simpa only [Nat.cast_sum] using h
  have hpoint : ∀ L ∈ I, ((F L).card : ℝ) ≤ X ^ (1 - (1 - c) * δ) := by
    intro L hLI
    have hLI' := Finset.mem_filter.mp hLI
    have hLpos : 1 ≤ L := (Finset.mem_Icc.mp hLI'.1).1
    change (((exactCarmichaelFiber_finite L X).toFinset.card : ℕ) : ℝ) ≤ _
    rw [← Set.ncard_eq_toFinset_card (exactCarmichaelFiber L X)
      (exactCarmichaelFiber_finite L X)]
    exact exactCarmichaelFiber_le_of_weight L X δ c hLpos hX hδ hLI'.2
  have hI : (I.card : ℝ) ≤ Y := by
    have hnat : I.card ≤ ⌊Y⌋₊ := by
      have h := Finset.card_le_card (Finset.filter_subset
        (fun L ↦ unitPoolWeight L δ ≤ c * δ * Real.log X) (Finset.Icc 1 ⌊Y⌋₊))
      simpa [I, Nat.card_Icc] using h
    exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le hY)
  calc
    _ ≤ ∑ L ∈ I, ((F L).card : ℝ) := hcardR
    _ ≤ (I.card : ℝ) * X ^ (1 - (1 - c) * δ) := by
      simpa using Finset.sum_le_card_nsmul I
        (fun L ↦ ((F L).card : ℝ)) (X ^ (1 - (1 - c) * δ)) hpoint
    _ ≤ Y * X ^ (1 - (1 - c) * δ) :=
      mul_le_mul_of_nonneg_right hI (Real.rpow_nonneg hX.le _)

/-- Carmichael numbers whose exact unit-pool weight is small. -/
def lowWeightCarmichaelSet (X δ c : ℝ) : Set ℕ :=
  {n | IsCarmichael n ∧ (n : ℝ) ≤ X ∧
    unitPoolWeight (ArithmeticFunction.carmichael n) δ ≤ c * δ * Real.log X}

/-- Combine the low-weight Rankin bound with the independent high-lambda CRT
bound. This is an unconditional estimate for the indicated subclass only. -/
theorem lowWeightCarmichaelSet_ncard_le (X Y δ c : ℝ) (k m : ℕ)
    (hX : 0 < X) (hY : 0 ≤ Y) (hδ : δ ≤ 1)
    (hk : 2 ≤ k) (hm : 0 < m) (hXk : ⌊X⌋₊ ≤ k ^ 3) (hmY : (m : ℝ) ^ 2 ≤ Y) :
    ((lowWeightCarmichaelSet X δ c).ncard : ℝ) ≤
      Y * X ^ (1 - (1 - c) * δ) +
        (2 * (k : ℝ) ^ 2 + X / (m : ℝ) * (1 + Real.log ((k : ℝ) ^ 2))) := by
  classical
  let S : Set ℕ := lowLambdaLowWeightSet X Y δ c
  let H : Set ℕ := Erdos1057LambdaAsymptotic.highLambdaSet X Y
  have hsub : lowWeightCarmichaelSet X δ c ⊆ S ∪ H := by
    intro n hn
    rcases hn with ⟨hc, hnX, hnW⟩
    by_cases hLam : (ArithmeticFunction.carmichael n : ℝ) ≤ Y
    · exact Or.inl ⟨hc, hnX, hLam, hnW⟩
    · exact Or.inr ⟨hc, hnX, (lt_of_not_ge hLam).le⟩
  have hfinite : (S ∪ H).Finite := by
    apply (Finset.finite_toSet (Finset.Icc 0 ⌊X⌋₊)).subset
    intro n hn
    have hnX : (n : ℝ) ≤ X := by
      rcases hn with hs | hh
      · exact hs.2.1
      · exact hh.2.1
    exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨Nat.zero_le n, Nat.le_floor hnX⟩)
  have hcard : (lowWeightCarmichaelSet X δ c).ncard ≤ S.ncard + H.ncard :=
    (Set.ncard_le_ncard hsub hfinite).trans (Set.ncard_union_le S H)
  have hcardR : ((lowWeightCarmichaelSet X δ c).ncard : ℝ) ≤
      (S.ncard : ℝ) + (H.ncard : ℝ) := by exact_mod_cast hcard
  have hlow : (S.ncard : ℝ) ≤ Y * X ^ (1 - (1 - c) * δ) :=
    lowLambdaLowWeightSet_ncard_le X Y δ c hX hY hδ
  have hhigh : (H.ncard : ℝ) ≤
      2 * (k : ℝ) ^ 2 + X / (m : ℝ) * (1 + Real.log ((k : ℝ) ^ 2)) :=
    Erdos1057LambdaAsymptotic.highLambdaSet_ncard_le X Y k m hX.le hk hm hXk hmY
  linarith

#print axioms lowWeightCarmichaelSet_ncard_le
#print axioms lowLambdaLowWeightSet_ncard_le
#print axioms exactCarmichaelFiber_le_of_weight
#print axioms unitLambdaFiber_eq_unitPredecessorFiber
#print axioms unitLambdaFiber_finite
#print axioms unitLambdaFiber_rankin
#print axioms exactCarmichaelFiber_subset
#print axioms exactCarmichaelFiber_finite
#print axioms exactCarmichaelFiber_rankin

#print axioms unitPredecessorFiber_finite
#print axioms boundedUnitPoolSubsets_card_le
#print axioms unitPredecessorFiber_card_le_prime_product
#print axioms unitPredecessorFiber_rankin

end Erdos1057UnitPoolRankin
