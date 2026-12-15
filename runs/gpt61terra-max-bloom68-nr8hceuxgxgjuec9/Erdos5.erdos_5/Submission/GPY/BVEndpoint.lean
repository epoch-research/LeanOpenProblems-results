import Submission.GPY.MaximalError

/-!
# Relating the GPY error to the standard maximal BV discrepancy

Bombieri–Vinogradov is commonly stated for the maximum over `y ≤ T` and
reduced residue classes of the error in the prime-log progression sum up to
`y`.  This file defines that exact finite maximum, proves that a shifted
GPY dyadic discrepancy is a difference of two endpoint discrepancies, and
bounds the GPY maximum by twice the standard endpoint maximum at `T = 3X`.
No Bombieri–Vinogradov estimate is asserted or assumed here.
-/

open Finset
open scoped BigOperators

namespace GPY.BVEndpoint

open GPY.Progressions GPY.MaximalError GPY.DivisorExpansion

/-- Prime-log count in a residue class up to an endpoint. -/
noncomputable def thetaPrefix (y q a : ℕ) : ℝ :=
  ∑ m ∈ Finset.Ioc 0 y, if m % q = a then Detector.theta m else 0

/-- The usual endpoint discrepancy in a reduced class. -/
noncomputable def endpointError (y q a : ℕ) : ℝ :=
  thetaPrefix y q a - (y : ℝ) / (q.totient : ℝ)

/-- Ignore non-reduced residue classes in the maximal discrepancy. -/
noncomputable def reducedEndpointError (y q a : ℕ) : ℝ :=
  if Nat.Coprime a q then |endpointError y q a| else 0

/-- A nonempty set indexing all endpoints and residue classes. -/
def endpointIndices (T q : ℕ) : Finset (ℕ × ℕ) :=
  insert (0, 0) ((Finset.Icc 0 T) ×ˢ Finset.range q)

/-- Standard maximal endpoint discrepancy for `y ≤ T` and reduced `a mod q`. -/
noncomputable def endpointMax (T q : ℕ) : ℝ :=
  (endpointIndices T q).sup' (Finset.insert_nonempty _ _)
    (fun ya => reducedEndpointError ya.1 q ya.2)

theorem endpointMax_nonneg (T q : ℕ) : 0 ≤ endpointMax T q := by
  have hm := Finset.le_sup' (fun ya => reducedEndpointError ya.1 q ya.2)
    (show (0, 0) ∈ endpointIndices T q by simp [endpointIndices])
  have hr : 0 ≤ reducedEndpointError 0 q 0 := by
    unfold reducedEndpointError
    split_ifs <;> positivity
  exact hr.trans hm

/-- Every reduced endpoint discrepancy in the box is bounded by its maximum. -/
theorem endpointError_le_max (T q y a : ℕ) (hy : y ≤ T) (ha : a < q)
    (hc : Nat.Coprime a q) : |endpointError y q a| ≤ endpointMax T q := by
  have hi : (y, a) ∈ endpointIndices T q := by
    apply Finset.mem_insert_of_mem
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hy⟩,
      Finset.mem_range.mpr ha⟩
  have hm := Finset.le_sup' (fun ya => reducedEndpointError ya.1 q ya.2) hi
  change reducedEndpointError y q a ≤ endpointMax T q at hm
  rw [reducedEndpointError, if_pos hc] at hm
  exact hm

/-- The shifted dyadic progression sum is a difference of two ordinary
endpoint sums in the translated residue class. -/
theorem primeProgression_eq_prefix_sub (X q a h : ℕ) (hq : 0 < q) (ha : a < q) :
    primeProgression X q a h =
      thetaPrefix (2 * X + h) q ((a + h) % q) -
        thetaPrefix (X + h) q ((a + h) % q) := by
  classical
  let b := (a + h) % q
  let f : ℕ → ℝ := fun m => if m % q = b then Detector.theta m else 0
  have heq : primeProgression X q a h =
      ∑ n ∈ Finset.Ioc X (2 * X), f (n + h) := by
    unfold primeProgression
    apply Finset.sum_congr rfl
    intro n hn
    have hr : (n + h) % q = b ↔ n % q = a := shifted_residue_iff ha
    dsimp only [f]
    split_ifs <;> simp_all
  have hshift : (∑ n ∈ Finset.Ioc X (2 * X), f (n + h)) =
      ∑ m ∈ Finset.Ioc (X + h) (2 * X + h), f m := by
    rw [← Finset.map_add_right_Ioc, Finset.sum_map]
    rfl
  have hconsec := Finset.sum_Ioc_consecutive f (show 0 ≤ X + h by omega)
    (show X + h ≤ 2 * X + h by omega)
  rw [heq, hshift]
  change (∑ m ∈ Finset.Ioc (X + h) (2 * X + h), f m) =
    (∑ m ∈ Finset.Ioc 0 (2 * X + h), f m) -
      (∑ m ∈ Finset.Ioc 0 (X + h), f m)
  linarith

/-- Exact identity for the discrepancies; the common shift cancels from the
main terms. -/
theorem progressionError_eq_endpoint_sub (X q a h : ℕ) (hq : 0 < q) (ha : a < q) :
    progressionError X q a h =
      endpointError (2 * X + h) q ((a + h) % q) -
        endpointError (X + h) q ((a + h) % q) := by
  rw [progressionError, primeProgression_eq_prefix_sub X q a h hq ha]
  unfold endpointError
  push_cast
  ring

/-- Reducing a coprime integer modulo the modulus preserves coprimality. -/
theorem coprime_mod_of_coprime {q n : ℕ} (hc : Nat.Coprime n q) :
    Nat.Coprime (n % q) q := by
  apply Nat.coprime_iff_gcd_eq_one.mpr
  calc
    Nat.gcd (n % q) q = Nat.gcd q n := (Nat.gcd_rec q n).symm
    _ = 1 := by simpa [Nat.gcd_comm] using hc.gcd_eq_one

/-- Pointwise comparison with the usual maximal endpoint error. -/
theorem progressionError_le_endpointMax (X H q h a : ℕ) (hH : H ≤ X)
    (hq : 0 < q) (hh : h ≤ H) (ha : a < q) (hc : Nat.Coprime (a + h) q) :
    |progressionError X q a h| ≤ 2 * endpointMax (3 * X) q := by
  let b := (a + h) % q
  have hb : b < q := Nat.mod_lt _ hq
  have hbc : Nat.Coprime b q := coprime_mod_of_coprime hc
  have hy1 : 2 * X + h ≤ 3 * X := by omega
  have hy0 : X + h ≤ 3 * X := by omega
  have he1 := endpointError_le_max (3 * X) q (2 * X + h) b hy1 hb hbc
  have he0 := endpointError_le_max (3 * X) q (X + h) b hy0 hb hbc
  rw [progressionError_eq_endpoint_sub X q a h hq ha]
  have habs := abs_sub (endpointError (2 * X + h) q b) (endpointError (X + h) q b)
  dsimp only [b] at he1 he0 habs
  linarith

/-- Uniformity over shifts and classes is already contained in the standard
endpoint maximum. -/
theorem maximalError_le_endpointMax (X H q : ℕ) (hH : H ≤ X) (hq : 0 < q) :
    maximalError X H q ≤ 2 * endpointMax (3 * X) q := by
  unfold maximalError
  apply Finset.sup'_le
  intro ha hmem
  have hbox : ha.1 ≤ H ∧ ha.2 < q := by
    rcases Finset.mem_insert.mp hmem with heq | hprod
    · simp [heq, hq]
    · have hm := Finset.mem_product.mp hprod
      exact ⟨(Finset.mem_Icc.mp hm.1).2, Finset.mem_range.mp hm.2⟩
  unfold reducedError
  split_ifs with hc
  · exact progressionError_le_endpointMax X H q ha.1 ha.2 hH hq hbox.1 hbox.2 hc
  · have hm := endpointMax_nonneg (3 * X) q
    linarith

/-- A standard BV bound on endpoint maxima immediately controls the total
shift-uniform GPY progression error. -/
theorem sum_maximalError_le_endpointMax (X H Q : ℕ) (hH : H ≤ X) :
    (∑ q ∈ Finset.Icc 1 Q, maximalError X H q) ≤
      2 * ∑ q ∈ Finset.Icc 1 Q, endpointMax (3 * X) q := by
  calc
    _ ≤ ∑ q ∈ Finset.Icc 1 Q, 2 * endpointMax (3 * X) q := by
      apply Finset.sum_le_sum
      intro q hq
      exact maximalError_le_endpointMax X H q hH (by have := (Finset.mem_Icc.mp hq).1; omega)
    _ = _ := by rw [Finset.mul_sum]

#print axioms endpointMax_nonneg
#print axioms endpointError_le_max
#print axioms primeProgression_eq_prefix_sub
#print axioms progressionError_eq_endpoint_sub
#print axioms coprime_mod_of_coprime
#print axioms progressionError_le_endpointMax
#print axioms maximalError_le_endpointMax
#print axioms sum_maximalError_le_endpointMax

end GPY.BVEndpoint
