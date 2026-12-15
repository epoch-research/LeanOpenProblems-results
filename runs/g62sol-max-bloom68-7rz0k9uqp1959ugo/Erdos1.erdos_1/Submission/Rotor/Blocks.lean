import Submission.Rotor.WordGraph
import Submission.Rotor.Period
import Submission.Rotor.Compression
import Submission.Rotor.Cycle
import Submission.Rotor.Flow

/-!
A compressed block with a prescribed lower bound on the charge change,
and with modulus coprime to any prescribed odd integer.
-/

namespace ErdosRotor

open Heights

/-- The finite-state return modulo `M` and the real averaging estimate can
be imposed at the same time by taking sufficiently many excursions on a
return progression. -/
theorem exists_block (L M : ℕ) (hM : Odd M) :
    ∃ g > L, ∃ B : Block g, Nat.Coprime B.q M := by
  have hMpos : 0 < M := by obtain ⟨m, hm⟩ := hM; omega
  let : NeZero M := ⟨hMpos.ne'⟩
  let u := ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr hM)
  have hu : (u : ZMod M) = 2 := by
    simp [u, ZMod.coe_unitOfCoprime]
  let half : ZMod M := ↑(u⁻¹)
  have hhalf : (2 : ZMod M) * half = 1 := by
    rw [← hu]
    exact u.mul_inv
  let d := orderOf u
  have hd : 0 < d := orderOf_pos u
  let s := d * (L+1)
  have hs : 0 < s := Nat.mul_pos hd (by omega)
  have hsL : L < s := by
    calc
      L < L+1 := Nat.lt_succ_self L
      _ ≤ s := by simpa [s] using Nat.mul_le_mul_right (L+1) (show 1 ≤ d by omega)
  have hupow : u^s = 1 := by
    rw [show s = orderOf u * (L+1) by rfl, pow_mul, pow_orderOf_eq_one, one_pow]
  have hhalf_pow : half^(s+1) = half := by
    have hunit : (u⁻¹)^s = 1 := by rw [inv_pow, hupow, inv_one]
    have hc : half^s = 1 := by
      simpa [half, Units.val_pow_eq_pow_val] using congrArg Units.val hunit
    rw [pow_succ, hc, one_mul]
  obtain ⟨P, hP, hperiod⟩ := rootValue_period half hhalf s hs
  obtain ⟨T, hT⟩ := eventual_rootValue_ge_quarter s hs
  let t := P * T
  have ht : T ≤ t := by
    simpa [t] using Nat.mul_le_mul_right T (show 1 ≤ P by omega)
  have hmodscan : rootValue half s t = half := (hperiod T).trans hhalf_pow
  obtain ⟨G, D, h, hD, hgrade, hbounds, hodd, hcast⟩ := word_graph s t hs
  let k := (word s t).length
  have hk : 2 ≤ k := by
    simp only [k, length_word]
    omega
  let z := G.modulus D
  have hpRat : (D G.root : ℚ) = (2 : ℚ)^k * rootValue (1/2 : ℚ) s t :=
    hcast ℚ (1/2) (by norm_num)
  have hpowPos : 0 < (2 : ℚ)^k := by positivity
  have hlo : (2 : ℤ)^k ≤ 2*z := by
    have hmul := mul_le_mul_of_nonneg_left (rootValue_le_half s t hs) hpowPos.le
    have hrat : 2*(D G.root : ℚ) ≤ (2 : ℚ)^k := by linarith
    have hint : 2*D G.root ≤ (2 : ℤ)^k := by exact_mod_cast hrat
    change (2 : ℤ)^k ≤ 2*((2 : ℤ)^k-D G.root)
    omega
  have hhi : 4*z ≤ 3*(2 : ℤ)^k := by
    have hmul := mul_le_mul_of_nonneg_left (hT t ht) hpowPos.le
    have hrat : (2 : ℚ)^k ≤ 4*(D G.root : ℚ) := by linarith
    have hint : (2 : ℤ)^k ≤ 4*D G.root := by exact_mod_cast hrat
    change 4*((2 : ℤ)^k-D G.root) ≤ 3*(2 : ℤ)^k
    omega
  have h2even : Even (2 : ℤ) := ⟨1, by decide⟩
  have hzodd : Odd z := (h2even.pow_of_ne_zero (by omega : k ≠ 0)).sub_odd hodd
  have hzpos : 0 < z := by
    have : 0 < (2 : ℤ)^k := by positivity
    omega
  have hstrict : (2 : ℤ)^k < 2*z := by
    have hp : (2 : ℤ)^k = 2*(2 : ℤ)^(k-1) := by
      calc
        (2 : ℤ)^k = (2 : ℤ)^((k-1)+1) := by congr 1; omega
        _ = _ := by rw [pow_succ, mul_comm]
    by_contra! hfalse
    have hz_eq : z = (2 : ℤ)^(k-1) := by omega
    have he : Even ((2 : ℤ)^(k-1)) := h2even.pow_of_ne_zero (by omega : k-1 ≠ 0)
    exact (Int.not_odd_iff_even.mpr he) (hz_eq ▸ hzodd)
  let q := z.natAbs
  have hq : (q : ℤ) = z := Int.natAbs_of_nonneg hzpos.le
  have hqpos : 0 < q := by omega
  have hqodd : Odd q := hzodd.natAbs
  have hcompress : 4*q ≤ 3*2^k := by
    have hint : 4*(q : ℤ) ≤ 3*(2 : ℤ)^k := hq.symm ▸ hhi
    exact_mod_cast hint
  have hunit : IsUnit (q : ZMod M) := by
    have hzmod : (z : ZMod M) = (2 : ZMod M)^k * half := by
      have hminus : 1 - half = half := by linear_combination -hhalf
      calc
        (z : ZMod M) = (2 : ZMod M)^k - (D G.root : ZMod M) := by
          simp [z, Graph.modulus, k]
        _ = (2 : ZMod M)^k * (1 - half) := by
          rw [hcast (ZMod M) half hhalf, hmodscan, mul_sub, mul_one]
        _ = _ := by rw [hminus]
    refine ⟨u^k * u⁻¹, ?_⟩
    change ((u^k : (ZMod M)ˣ) : ZMod M) * half = (q : ZMod M)
    rw [Units.val_pow_eq_pow_val, hu, ← hzmod, ← hq]
    simp
  have hcoeff (i : Fin k) : |G.coefficient D i| < (q : ℤ) := by
    have hbound_head (j : Head k) : 0 ≤ headValue ((2 : ℤ)^k) D j ∧
        headValue ((2 : ℤ)^k) D j ≤ (2 : ℤ)^k := by
      cases j with
      | inner j => exact hbounds j
      | win => simp [headValue]
      | lose => simp [headValue]
    have hp := hbound_head (G.edge i true)
    have hm := hbound_head (G.edge i false)
    have he := hD i
    change 2*D i = headValue ((2 : ℤ)^k) D (G.edge i true) +
      headValue ((2 : ℤ)^k) D (G.edge i false) at he
    rw [hq, abs_lt]
    change -z < headValue ((2 : ℤ)^k) D (G.edge i true) - D i ∧
      headValue ((2 : ℤ)^k) D (G.edge i true) - D i < z
    omega
  refine ⟨s+1, by omega, ⟨k, q, G.coefficient D, hqpos, hqodd, hcoeff, hcompress, ?_⟩,
    (ZMod.isUnit_iff_coprime q M).mp hunit⟩
  intro x y hxy
  rw [hq] at hxy ⊢
  exact fiber_of_acyclic_injective G D hD h hgrade (by omega)
    (fun hx hy hm => acyclic_injective G D hD hx hy hm) x y hxy

end ErdosRotor
