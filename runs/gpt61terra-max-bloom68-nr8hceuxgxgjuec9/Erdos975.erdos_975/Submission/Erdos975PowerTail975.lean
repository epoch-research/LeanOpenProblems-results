import Submission.Erdos975PrimeIntervals975

/-!
# Finite reciprocal tail for large proper powers

The estimate below deliberately includes *all* bases at least two, not just
primes.  For powers `p^k` between `D^2` and `N`, with `k ≥ 2`, it gives the
uniform bound `2 (1 + log N)^2 / D`.  The logarithmic losses are harmless
for the Erdős exceptional set, whose threshold is larger than every fixed
power of `log N`.  Both the cutoff on exponents and the finite sums are
explicit; no convergence or uniqueness of prime factorization is assumed.
-/

open Finset
namespace Erdos975PowerTail975

/-- Pairs of bases and exponents for proper powers between `T` and `N`.
The natural logarithm base 2 is an exact finite exponent cutoff. -/
noncomputable def properPowerPairs (N : ℕ) (T : ℝ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Icc 2 N) ×ˢ (Icc 2 (Nat.log 2 N))).filter
    (fun pk ↦ pk.1 ^ pk.2 ≤ N ∧ T ≤ ((pk.1 ^ pk.2 : ℕ) : ℝ))

/-- The reciprocal mass of all such proper powers, counted by base and
exponent (and hence at least as large as the corresponding prime-power sum). -/
noncomputable def properPowerReciprocal (N : ℕ) (T : ℝ) : ℝ :=
  ∑ pk ∈ properPowerPairs N T, (1 : ℝ) / ((pk.1 ^ pk.2 : ℕ) : ℝ)

/-- Every admissible proper power appears in the finite index set. -/
theorem mem_properPowerPairs (N p k : ℕ) (T : ℝ) (hp : 2 ≤ p) (hk : 2 ≤ k)
    (hqN : p ^ k ≤ N) (hT : T ≤ ((p ^ k : ℕ) : ℝ)) :
    (p, k) ∈ properPowerPairs N T := by
  classical
  have hbase : p ≤ p ^ k := by
    calc
      p = p ^ 1 := by simp
      _ ≤ p ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  have hpN : p ≤ N := hbase.trans hqN
  have htwo : 2 ^ k ≤ N := (Nat.pow_le_pow_left hp k).trans hqN
  have hklog : k ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by omega) htwo
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hp, hpN⟩,
    mem_Icc.mpr ⟨hk, hklog⟩⟩, ⟨hqN, hT⟩⟩

/-- An elementary Rankin-type inequality requiring only squares:
if `D² ≤ p^k` and `p² ≤ p^k`, then `D*p ≤ p^k`. -/
theorem scale_mul_base_le_power (p k : ℕ) (D : ℝ) (hp : 2 ≤ p) (hk : 2 ≤ k)
    (hD : 0 ≤ D) (hlarge : D ^ 2 ≤ ((p ^ k : ℕ) : ℝ)) :
    D * (p : ℝ) ≤ ((p ^ k : ℕ) : ℝ) := by
  have hbase : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk
  have hbaseR : (p : ℝ) ^ 2 ≤ ((p ^ k : ℕ) : ℝ) := by exact_mod_cast hbase
  have hprod : D ^ 2 * (p : ℝ) ^ 2 ≤
      ((p ^ k : ℕ) : ℝ) * ((p ^ k : ℕ) : ℝ) :=
    mul_le_mul hlarge hbaseR (sq_nonneg _) (by positivity)
  have hsq : (D * (p : ℝ)) ^ 2 ≤ ((p ^ k : ℕ) : ℝ) ^ 2 := by
    nlinarith [hprod]
  exact (sq_le_sq₀ (mul_nonneg hD (by positivity)) (by positivity)).mp hsq

/-- The floor logarithm base 2 is bounded by twice the real natural logarithm. -/
theorem binary_log_le_two_log (N : ℕ) (hN : 1 ≤ N) :
    (Nat.log 2 N : ℝ) ≤ 2 * Real.log (N : ℝ) := by
  have hp : (2 : ℕ) ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hpR : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) := by exact_mod_cast hp
  have hlog := Real.log_le_log (show 0 < (2 : ℝ) ^ Nat.log 2 N by positivity) hpR
  rw [Real.log_pow] at hlog
  have htwo : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hcoeff : (0 : ℝ) ≤ Nat.log 2 N := by positivity
  nlinarith [mul_nonneg hcoeff (sub_nonneg.mpr htwo)]

/-- The reciprocal sum over positive integers up to `N` is the harmonic number. -/
theorem reciprocal_sum_eq_harmonic (N : ℕ) :
    (∑ p ∈ Ioc 0 N, (1 : ℝ) / (p : ℝ)) = (harmonic N : ℝ) := by
  rw [harmonic_eq_sum_Icc]
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
  have heq : Ioc 0 N = Icc 1 N := by ext p; simp only [mem_Ioc, mem_Icc]; omega
  rw [heq]

/-- A completely finite tail bound.  The sharp square-root saving in `D`
is accompanied only by the floor binary logarithm and the harmonic number. -/
theorem properPowerReciprocal_le_binaryLog_harmonic
    (N : ℕ) (T D : ℝ) (hD : 0 < D) (hDT : D ^ 2 ≤ T) :
    properPowerReciprocal N T ≤
      ((Nat.log 2 N + 1 : ℕ) : ℝ) * (harmonic N : ℝ) / D := by
  classical
  let K := Nat.log 2 N
  have hsubset : properPowerPairs N T ⊆ (Ioc 0 N) ×ˢ range (K + 1) := by
    intro pk hpk
    have hd := mem_filter.mp hpk
    have hprod := mem_product.mp hd.1
    have hp := mem_Icc.mp hprod.1
    have hk := mem_Icc.mp hprod.2
    exact mem_product.mpr ⟨mem_Ioc.mpr ⟨by omega, hp.2⟩,
      mem_range.mpr (by dsimp [K]; omega)⟩
  have hpoint : ∀ pk ∈ properPowerPairs N T,
      (1 : ℝ) / ((pk.1 ^ pk.2 : ℕ) : ℝ) ≤ 1 / (D * (pk.1 : ℝ)) := by
    intro pk hpk
    have hd := mem_filter.mp hpk
    have hprod := mem_product.mp hd.1
    have hp := (mem_Icc.mp hprod.1).1
    have hk := (mem_Icc.mp hprod.2).1
    have hlarge := hDT.trans hd.2.2
    have hscale := scale_mul_base_le_power pk.1 pk.2 D hp hk hD.le hlarge
    have hpR : (0 : ℝ) < pk.1 := by exact_mod_cast (by omega : 0 < pk.1)
    exact one_div_le_one_div_of_le (mul_pos hD hpR) hscale
  have hbound : properPowerReciprocal N T ≤
      ∑ pk ∈ (Ioc 0 N) ×ˢ range (K + 1), (1 : ℝ) / (D * (pk.1 : ℝ)) := by
    calc
      _ ≤ ∑ pk ∈ properPowerPairs N T, (1 : ℝ) / (D * (pk.1 : ℝ)) :=
        Finset.sum_le_sum hpoint
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsubset (by intro pk _ _; positivity)
  have hsum : (∑ pk ∈ (Ioc 0 N) ×ˢ range (K + 1),
      (1 : ℝ) / (D * (pk.1 : ℝ))) =
      ((K + 1 : ℕ) : ℝ) / D * (harmonic N : ℝ) := by
    rw [Finset.sum_product, ← reciprocal_sum_eq_harmonic, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hsum] at hbound
  simpa only [K] using hbound.trans_eq (by ring)

/-- A convenient explicit corollary: the prime-power reciprocal tail is
`O((1+log N)^2 / D)` whenever the threshold is at least `D²`. -/
theorem properPowerReciprocal_le_log_sq
    (N : ℕ) (T D : ℝ) (hN : 1 ≤ N) (hD : 0 < D) (hDT : D ^ 2 ≤ T) :
    properPowerReciprocal N T ≤ 2 * (1 + Real.log (N : ℝ)) ^ 2 / D := by
  let L : ℝ := 1 + Real.log (N : ℝ)
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hL : 0 ≤ L := by dsimp [L]; linarith
  have hH : (0 : ℝ) ≤ (harmonic N : ℝ) := by
    exact_mod_cast (harmonic_pos (by omega : N ≠ 0)).le
  have hHle : (harmonic N : ℝ) ≤ L := harmonic_le_one_add_log N
  have hK : ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ 2 * L := by
    have h := binary_log_le_two_log N hN
    dsimp [L]
    push_cast
    linarith
  calc
    properPowerReciprocal N T ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ) * (harmonic N : ℝ) / D :=
      properPowerReciprocal_le_binaryLog_harmonic N T D hD hDT
    _ ≤ (2 * L) * L / D := by gcongr
    _ = 2 * L ^ 2 / D := by ring

#print axioms mem_properPowerPairs
#print axioms scale_mul_base_le_power
#print axioms binary_log_le_two_log
#print axioms reciprocal_sum_eq_harmonic
#print axioms properPowerReciprocal_le_binaryLog_harmonic
#print axioms properPowerReciprocal_le_log_sq

end Erdos975PowerTail975
