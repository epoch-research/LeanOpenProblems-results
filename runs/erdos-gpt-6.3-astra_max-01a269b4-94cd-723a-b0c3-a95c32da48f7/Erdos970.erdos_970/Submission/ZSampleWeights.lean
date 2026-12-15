import Submission.Base
import Submission.ListDef
import Submission.ZSampleLaw

/-!
# Reciprocal weights on the divisors of a sample

For a squarefree `m`, including all its primes incurs a probability factor
`chance T q` per prime. Multiplying by the corresponding `charge T q`
turns that factor into exactly `1/q`. At a fixed sample, the sum of the
charges controls an Euler product, and every prescribed big prime costs
another factor `1/T^10`.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Zip.Sample
open Real Finset

def chance (T : ℝ) (q : ℕ) : ℝ := min 1 (T^10 / (q : ℝ))

def charge (T : ℝ) (q : ℕ) : ℝ := 1 / min (q : ℝ) (T^10)

/-- The untruncated weight for the sample `U`. -/
def chosen (T : ℝ) (U : Finset ℕ) (m : ℕ) : ℝ :=
  if m.primeFactors ⊆ U then ∏ q ∈ m.primeFactors, charge T q else 0

/-- The family indexed by integers, defined independently of the test array.
Set it to zero whenever the Euler product bound is not guaranteed. -/
def weight (T : ℝ) (d : ℕ) : ℕ → ℝ :=
  if (∑ q ∈ d.primeFactors, charge T q) ≤ log T then chosen T d.primeFactors
  else fun _ ↦ 0

variable {T x : ℝ} {S P U : Finset ℕ} {m : ℕ}

lemma chance_bounds (T : ℝ) (q : ℕ) : 0 ≤ chance T q ∧ chance T q ≤ 1 := by
  unfold chance
  exact ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩

private lemma chance_charge (hT : 0 < T) {q : ℕ} (hq : 0 < (q : ℝ)) :
    chance T q * charge T q = 1 / (q : ℝ) := by
  unfold chance charge
  rcases le_total (q : ℝ) (T^10) with h | h
  · rw [min_eq_left ((one_le_div hq).mpr h), min_eq_left h, one_mul]
  · rw [min_eq_right ((div_le_one hq).mpr h), min_eq_right h]
    field_simp

private lemma charge_nonneg (T : ℝ) (q : ℕ) : 0 ≤ charge T q := by
  unfold charge; positivity

private lemma chosen_nonneg (T : ℝ) (U : Finset ℕ) (m : ℕ) : 0 ≤ chosen T U m := by
  unfold chosen
  split
  · exact prod_nonneg fun q _ ↦ charge_nonneg T q
  · exact le_rfl

private lemma chosen_le_one (hT : 1 ≤ T) (U : Finset ℕ) (m : ℕ) : chosen T U m ≤ 1 := by
  unfold chosen
  split
  · refine prod_le_one (fun q _ ↦ charge_nonneg T q) fun q hq ↦ ?_
    exact div_le_self zero_le_one (le_min
      (Nat.one_le_cast.mpr (Nat.prime_of_mem_primeFactors hq).pos) (one_le_pow₀ hT))
  · exact zero_le_one

/-- The exact marginal before imposing a cardinality cutoff. -/
private lemma chosen_mean (hT : 0 < T) (hP : m.primeFactors ⊆ P) (hm : Squarefree m) :
    (∑ U ∈ P.powerset, law P (chance T) U * chosen T U m) = 1 / (m : ℝ) := by
  simp only [chosen, mul_ite, mul_zero, ← sum_filter]
  rw [← sum_mul, law_supersets hP, ← prod_mul_distrib]
  calc
    _ = ∏ q ∈ m.primeFactors, 1 / (q : ℝ) := prod_congr rfl fun q hq ↦
      chance_charge hT (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hq).pos)
    _ = _ := by
      rw [prod_div_distrib, prod_const_one, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hm]

lemma response_mean (hT : 0 < T) (hS : S ⊆ seg x) (hsf : ∀ m ∈ S, Squarefree m)
    (F : ℕ → ℝ) :
    (∑ U ∈ (pr 0 x).powerset, law (pr 0 x) (chance T) U * ∑ m ∈ S, chosen T U m * F m) =
      ∑ m ∈ S, F m / m := by
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun m hm ↦ ?_
  have hP : m.primeFactors ⊆ pr 0 x := by
    intro q hq
    have hp := Nat.prime_of_mem_primeFactors hq
    exact mem_pr.mpr ⟨hp, Nat.cast_pos.mpr hp.pos,
      (Nat.cast_le.mpr (Nat.le_of_mem_primeFactors hq)).trans (mem_seg.mp (hS hm)).2⟩
  rw [← sum_mul, chosen_mean hT hP (hsf m hm), div_mul_eq_mul_div, one_mul]

/-- A crude pointwise upper bound suffices to control the lost tail mass. -/
lemma response_upper {c a : ℕ} (hT : 1 ≤ T) (hS : S ⊆ seg (T^c))
    {F : ℕ → ℝ} (hF : ∀ m ∈ S, |F m| ≤ T^a) (U : Finset ℕ) :
    ∑ m ∈ S, chosen T U m * F m ≤ T^(c+a) := by
  have ht := zero_lt_one.trans_le hT
  have hcard : (S.card : ℝ) ≤ T^c := by
    refine (Nat.cast_le.mpr (card_le_card hS)).trans ?_
    simpa only [seg, Nat.card_Ioc, Nat.sub_zero] using Nat.floor_le (show 0 ≤ T^c by positivity)
  calc
    _ ≤ ∑ _m ∈ S, T^a := by
      refine sum_le_sum fun m hm ↦ ?_
      exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hF m hm))
        (chosen_nonneg T U m)).trans (mul_le_of_le_one_left (by positivity) (chosen_le_one hT U m))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, pow_add]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)

/-- Remove `B` from the prime factors of each contributing `m`. The remaining
sets are all different by squarefreeness, so one Euler product bounds their
whole contribution, without any extra multiplicity. -/
private lemma chosen_sparse (hT : 0 < T) (hsf : ∀ m ∈ S, Squarefree m)
    (hU : (∑ q ∈ U, charge T q) ≤ log T) : Sparse T S (chosen T U) := by
  refine ⟨fun m _ ↦ chosen_nonneg T U m, fun B ↦ ?_⟩
  simp only [chosen, ← sum_filter, filter_filter]
  let A := S.filter fun m ↦ B ⊆ big T m ∧ m.primeFactors ⊆ U
  let rest := fun m : ℕ ↦ m.primeFactors \ B
  have hB {m : ℕ} (hm : m ∈ A) : B ⊆ m.primeFactors :=
    (mem_filter.mp hm).2.1.trans (filter_subset _ _)
  have hinj : Set.InjOn rest ↑A := by
    intro m hm n hn he
    have hmn : m.primeFactors = n.primeFactors := by
      rw [← sdiff_union_of_subset (hB hm), ← sdiff_union_of_subset (hB hn)]
      exact congrArg (· ∪ B) he
    have inv {k : ℕ} (hk : k ∈ A) : (∏ q ∈ k.primeFactors, q) = k :=
      Nat.prod_primeFactors_of_squarefree (hsf k (mem_filter.mp hk).1)
    exact (inv hm).symm.trans ((congrArg (fun D : Finset ℕ ↦ ∏ q ∈ D, q) hmn).trans (inv hn))
  have hsub : A.image rest ⊆ U.powerset := by
    intro D hD
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hD
    exact mem_powerset.mpr (sdiff_subset.trans (mem_filter.mp hm).2.2)
  calc
    _ = ∑ D ∈ A.image rest, (∏ q ∈ D, charge T q) / T^(10 * B.card) := by
      rw [sum_image hinj]
      refine sum_congr rfl fun m hm ↦ ?_
      have hb : B ⊆ big T m := (mem_filter.mp (show m ∈ A from hm)).2.1
      have hprod : (∏ q ∈ B, charge T q) = 1 / T^(10 * B.card) := by
        calc
          _ = ∏ _q ∈ B, 1 / T^10 := prod_congr rfl fun q hq ↦ by
            rw [charge, min_eq_right (mem_filter.mp (hb hq)).2.le]
          _ = _ := by rw [prod_const, div_pow, one_pow, ← pow_mul]
      rw [← prod_sdiff (hB hm), hprod, ← div_eq_mul_one_div]
    _ ≤ ∑ D ∈ U.powerset, (∏ q ∈ D, charge T q) / T^(10 * B.card) := by
      refine sum_le_sum_of_subset_of_nonneg hsub fun D _ _ ↦ ?_
      exact div_nonneg (prod_nonneg fun q _ ↦ charge_nonneg T q) (by positivity)
    _ ≤ _ := by
      rw [← sum_div, ← prod_one_add]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (Real.prod_one_add_le_exp_sum U (charge_nonneg T)).trans
        ((exp_le_exp.mpr hU).trans_eq (exp_log hT))

lemma weight_spec (hT : 0 < T) (hsf : ∀ m ∈ S, Squarefree m) (d : ℕ) :
    Sparse T S (weight T d) ∧ ∀ m ∈ S, weight T d m ≠ 0 → m ∣ d := by
  unfold weight
  split
  · rename_i hd
    refine ⟨chosen_sparse hT hsf hd, fun m hm hne ↦ ?_⟩
    have hsub : m.primeFactors ⊆ d.primeFactors := by
      by_contra h; exact hne (if_neg h)
    rw [← Nat.prod_primeFactors_of_squarefree (hsf m hm)]
    exact (prod_dvd_prod_of_subset _ _ (fun q ↦ q) hsub).trans (Nat.prod_primeFactors_dvd d)
  · refine ⟨⟨fun _ _ ↦ le_rfl, fun B ↦ ?_⟩, fun _ _ h ↦ (h rfl).elim⟩
    rw [sum_const_zero]
    positivity

end E970.Zip.Sample
