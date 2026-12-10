import FormalConjecturesUtil
import Submission.R970.Tail3Deps.SieveBT.Applications.PrimeCountingUpperBound

/-!
# A Selberg upper bound on sifted intervals with arbitrary residues

The start of the interval can be chosen by CRT. The same estimate therefore
applies to arbitrary choices of the excluded residues modulo the small primes.
-/

namespace Erdos970.SieveUpper
open Finset
open scoped Nat Nat.Prime ArithmeticFunction.zeta ArithmeticFunction.omega

noncomputable section
attribute [local instance] Classical.propDecidable

private def intervalSieve (a L : ℕ) (z : ℝ) (hz : 1 ≤ z) : JBTBigSieve where
  support := Ico a (a+L)
  prodPrimes := primorial ⌊z⌋₊
  prodPrimes_squarefree := PrimeUpperBound.primorial_squarefree _
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := L
  nu := (ζ : ArithmeticFunction ℝ).pdiv .id
  nu_mult := by arith_mult
  nu_pos_of_prime := fun p hp _ => by simp [hp.ne_zero, hp.pos]
  nu_lt_one_of_prime := fun p hp _ => by
    simpa [hp.ne_zero] using
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt) : (p : ℝ)⁻¹ < 1)
  level := z
  one_le_level := hz

private lemma interval_remainder (a L d : ℕ) (z : ℝ) (hz : 1 ≤ z) (hd : 0 < d) :
    |(intervalSieve a L z hz).rem d| ≤ 1 := by
  have hcard := Nat.Ico_filter_modEq_card a (a+L) hd 0
  simp only [Nat.modEq_zero_iff_dvd, Nat.cast_zero, sub_zero, Nat.cast_add] at hcard
  have hle : (a : ℚ)/d ≤ ((a:ℚ) + L)/d := by gcongr; simp
  rw [max_eq_left (sub_nonneg.mpr (Int.ceil_mono hle))] at hcard
  have hcard' : (({x ∈ Ico a (a+L) | d ∣ x}).card : ℚ) = (⌈((a:ℚ)+L)/d⌉ : ℚ) - ⌈(a:ℚ)/d⌉ := by
    exact_mod_cast hcard
  have herr : |(({x ∈ Ico a (a+L) | d ∣ x}).card : ℚ) - (L:ℚ)/d| ≤ 1 := by
    rw [hcard']
    have h := Int.ceil_lt_add_one (((a:ℚ)+L)/d)
    have h' := Int.le_ceil (((a:ℚ)+L)/d)
    rw [add_div] at h h' ⊢
    exact abs_sub_le_iff.mpr ⟨by linarith [Int.le_ceil ((a:ℚ)/d)], by linarith [Int.ceil_lt_add_one ((a:ℚ)/d)]⟩
  change |(∑ x ∈ Ico a (a+L), if d ∣ x then (1:ℝ) else 0) - _| ≤ 1
  simp only [intervalSieve, ArithmeticFunction.pdiv_apply, ArithmeticFunction.natCoe_apply,
    ArithmeticFunction.zeta_apply_ne hd.ne', Nat.cast_one, ArithmeticFunction.id_apply,
    one_div, Finset.sum_boole, mul_comm (d:ℝ)⁻¹, ← div_eq_mul_inv]
  have hh := Rat.cast_le (K := ℝ) |>.mpr herr
  simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_natCast, Rat.cast_div, Rat.cast_one] using hh

/-- Offsets `< L` surviving one prescribed forbidden residue per prime `p ≤ z`. -/
def sifted (L : ℕ) (z : ℝ) (r : ∀ p : ℕ, ZMod p) : Finset ℕ :=
  (range L).filter fun x : ℕ => ∀ p ∈ (⌊z⌋₊).primesLE, (x : ZMod p) ≠ r p

private theorem exists_anchor (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (r : ∀ p : ℕ, ZMod p) :
    ∃ a : ℕ, ∀ p ∈ P, (a : ZMod p) = -r p := by
  let f (i : ℕ) := (-r i).val
  let a := Nat.chineseRemainderOfFinset f id P (fun p h => (hp p h).ne_zero)
    (fun i hi j hj hij => (Nat.coprime_primes (hp i hi) (hp j hj)).mpr hij)
  refine ⟨a.val, ?_⟩
  intro p h
  have : NeZero p := ⟨(hp p h).ne_zero⟩
  have he := (ZMod.natCast_eq_natCast_iff _ _ p).mpr (a.property p h)
  simpa [f] using he

/-- The explicit Selberg upper sieve, shifted to arbitrary local residue data. -/
theorem sifted_card_le (L : ℕ) (z : ℝ) (hz : 1 < z) (r : ∀ p : ℕ, ZMod p) :
    ((sifted L z r).card : ℝ) ≤ 2*L/Real.log z + z*(1+Real.log z)^3 := by
  classical
  obtain ⟨a,ha⟩ := exists_anchor ((⌊z⌋₊).primesLE) (fun _ h => Nat.prime_of_mem_primesLE h) r
  let S := intervalSieve a L z hz.le
  have hadd : (sifted L z r).card ≤ (S.support.filter fun n : ℕ =>
      ∀ p : ℕ, p.Prime → (p:ℝ) ≤ z → ¬p ∣ n).card := by
    apply card_le_card_of_injOn (a + ·) _ (add_right_injective a).injOn
    intro x hx
    obtain ⟨hxL,hxr⟩ := mem_filter.mp hx
    apply mem_filter.mpr
    constructor
    · exact mem_Ico.mpr ⟨Nat.le_add_right .., Nat.add_lt_add_left (mem_range.mp hxL) _⟩
    · intro p hp hpz hdiv
      have hm : p ∈ (⌊z⌋₊).primesLE := Nat.mem_primesLE.mpr ⟨Nat.le_floor hpz, hp⟩
      have h0 := (ZMod.natCast_eq_zero_iff (a+x) p).mpr hdiv
      rw [Nat.cast_add, ha p hm] at h0
      exact hxr p hm (by linear_combination h0)
  have hs : ((sifted L z r).card : ℝ) ≤ S.siftedSum := by
    rw [PrimeUpperBound.siftedSum_eq S (fun _ _ => rfl) z hz.le rfl]
    exact_mod_cast hadd
  have hB : Real.log z/2 ≤ S.selbergBoundingSum := by
    apply PrimeUpperBound.boundingSum_ge_log S rfl
    intro p hp hpz
    exact (PrimeUpperBound.prime_dvd_primorial_iff _ p hp).mpr (Nat.le_floor hpz)
  have hR := PrimeUpperBound.rem_sum_le_of_const S 1 (fun d hd => interval_remainder a L d z hz.le hd)
  simpa [S, intervalSieve, one_mul] using hs.trans <| S.selberg_bound_simple.trans (add_le_add
    (show S.totalMass / S.selbergBoundingSum ≤ 2*L/Real.log z by
      change (L:ℝ)/S.selbergBoundingSum ≤ _
      rw [show 2*(L:ℝ)/Real.log z = L/(Real.log z/2) by ring]
      exact div_le_div_of_nonneg_left (by positivity) (by linarith [Real.log_pos hz]) hB) hR)
end
end Erdos970.SieveUpper
