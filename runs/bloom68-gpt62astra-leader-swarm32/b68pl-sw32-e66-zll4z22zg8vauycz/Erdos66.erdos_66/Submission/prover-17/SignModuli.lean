import FormalConjecturesUtil

/-! Prescribed signs of quadratic characters on a translated interval. -/

namespace Erdos66Template

open scoped NumberTheorySymbols
open Finset

/-- A square stride divisible by four and by every positive integer up to `k`. -/
def signStride (k : ℕ) : ℕ := 4 * k.factorial ^ 2

/-- Slopes all three mod four, constructed to be pairwise coprime. -/
def signSlope (k i : ℕ) : ℕ := signStride k * (i+1) - 1

private theorem stride_pos (k : ℕ) : 0 < signStride k := by
  unfold signStride
  have := Nat.factorial_pos k
  positivity

private theorem slope_add_one (k i : ℕ) : signSlope k i + 1 = signStride k * (i+1) := by
  have h := stride_pos k
  unfold signSlope
  have : 0 < signStride k * (i+1) := Nat.mul_pos h (by omega)
  omega

private theorem slope_modfour (k i : ℕ) : signSlope k i % 4 = 3 := by
  have h := slope_add_one k i
  unfold signStride at h
  rw [mul_assoc] at h
  omega

private theorem slope_ne_zero (k i : ℕ) : signSlope k i ≠ 0 := by
  have := slope_modfour k i
  omega

private theorem coprime_slope_of_lt {k i j : ℕ} (hij : i<j) (hjk : j<k) :
    (signSlope k i).Coprime (signSlope k j) := by
  apply Nat.coprime_of_dvd
  intro q hq hqi hqj
  have hd : q ∣ signStride k * (j - i) := by
    have hj := slope_add_one k j
    have hi := slope_add_one k i
    have hij' : (j+1)-(i+1) = j-i := by omega
    rw [← hij',Nat.mul_sub, ← hj, ← hi]
    simpa only [Nat.add_sub_add_right] using Nat.dvd_sub hqj hqi
  have ht : q ∣ signStride k := by
    rcases hq.dvd_mul.mp hd with ht | ht
    · exact ht
    · exact (ht.trans (Nat.dvd_factorial (by omega : 0 < j-i) (by omega))).trans
        ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans (dvd_mul_left _ _))
  have hqadd : q ∣ signSlope k i + 1 := by
    rw [slope_add_one]
    exact ht.trans (dvd_mul_right _ _)
  have hqone : q ∣ 1 := by simpa using Nat.dvd_sub hqadd hqi
  exact hq.not_dvd_one hqone

private theorem pair_coprime_slopes (k : ℕ) :
    Set.Pairwise (range k : Set ℕ) (fun i j ↦ (signSlope k i).Coprime (signSlope k j)) := by
  intro i hi j hj hij
  rw [mem_coe, mem_range] at hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact coprime_slope_of_lt h hj
  · exact (coprime_slope_of_lt h hi).symm

/-- A whole reduced residue class realizes any fixed list of Jacobi signs. -/
theorem exists_residue_signed_slopes (k : ℕ) (neg : ℕ → Bool) :
    ∃ q a : ℕ, q ≠ 0 ∧ a.Coprime q ∧
      ∀ p : ℕ, p ≡ a [MOD q] → p % 4 = 1 ∧
        ∀ i < k, jacobiSym (signSlope k i) p = if neg i then (-1:ℤ) else 1 := by
  classical
  let s := signSlope k
  let r (i : ℕ) := if neg i then s i - 1 else 1
  let M := ∏ i ∈ range k, s i
  have hs4 (i : ℕ) : s i % 4 = 3 := slope_modfour _ _
  have hs0 (i : ℕ) : s i ≠ 0 := slope_ne_zero _ _
  have hr (i : ℕ) : (r i).Coprime (s i) := by
    dsimp [r]
    split_ifs
    · rw [Nat.coprime_self_sub_left (by have := hs4 i; omega)]
      simp
    · simp
  let b := Nat.chineseRemainderOfFinset r s (range k) (fun i _ ↦ hs0 i) (pair_coprime_slopes k)
  have hb : (b:ℕ).Coprime M := by
    refine Nat.coprime_prod_right_iff.mpr (fun i hi ↦ ?_)
    rw [Nat.Coprime, (b.property i hi).gcd_eq]
    exact hr i
  have h4 : (4:ℕ).Coprime M := by
    refine Nat.coprime_prod_right_iff.mpr (fun i hi ↦ ?_)
    have hm : s i ≡ 3 [MOD 4] := hs4 i
    exact Nat.Coprime.symm ((hm.gcd_eq.trans (by decide : Nat.gcd 3 4=1)) : (s i).Coprime 4)
  let c := Nat.chineseRemainder h4 1 b
  have hcm : (c:ℕ).Coprime (4*M) := by
    refine Nat.coprime_mul_iff_right.mpr ⟨?_, ?_⟩
    · simpa only [Nat.Coprime, c.property.1.gcd_eq] using (by decide : (1:ℕ).Coprime 4)
    · rw [Nat.Coprime, c.property.2.gcd_eq]; exact hb
  have hM0 : M ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hs0 i)
  refine ⟨4*M, c, mul_ne_zero (by decide) hM0, hcm, ?_⟩
  intro p pc
  have hp4 : p % 4 = 1 :=
    (pc.of_dvd (dvd_mul_right 4 M)).trans c.property.1
  refine ⟨hp4, ?_⟩
  intro i hi
  have his : i ∈ range k := mem_range.mpr hi
  have ps : p ≡ r i [MOD s i] := (((pc.of_dvd (dvd_mul_left M 4)).trans c.property.2).of_dvd
      (Finset.dvd_prod_of_mem s his)).trans (b.property i his)
  have oddi : Odd (s i) := Nat.odd_iff.mpr (by have := hs4 i; omega)
  change jacobiSym (s i) p = _
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' oddi hp4]
  have psj : jacobiSym p (s i) = jacobiSym (r i) (s i) := by
    apply jacobiSym.mod_left'
    exact_mod_cast ps
  rw [psj]
  by_cases hn : neg i
  · simp only [r,hn,if_true]
    calc
      jacobiSym (↑(s i - 1)) (s i) = jacobiSym (-1) (s i) := by
        apply jacobiSym.mod_left'
        rw [Nat.cast_sub (by have := hs4 i; omega : 1 ≤ s i), Nat.cast_one]
        exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (by simp)
      _ = -1 := by
        rw [jacobiSym.at_neg_one oddi, ZMod.χ₄_nat_eq_if_mod_four, hs4]
        norm_num [Nat.odd_iff.mp oddi]
  · simp [r, hn]

/-- For any signs there are arbitrarily large primes on which the fixed progression realizes them. -/
theorem exists_prime_signed_slopes (k bound : ℕ) (neg : ℕ → Bool) :
    ∃ p > bound, p.Prime ∧ p % 4 = 1 ∧
      ∀ i < k, jacobiSym (signSlope k i) p = if neg i then (-1:ℤ) else 1 := by
  obtain ⟨q,a,hq,ha,H⟩ := exists_residue_signed_slopes k neg
  obtain ⟨p,hp,hpr,hpa⟩ := Nat.forall_exists_prime_gt_and_modEq bound hq ha
  exact ⟨p,hp,hpr,H p hpa⟩

/-- Arbitrary quadratic signs on a translate of `[0,k)`, with disjoint negatives.
The prime may be chosen as large as desired. -/
theorem exists_prime_translate_signs (k bound : ℕ) (neg : ℕ → Bool) :
    ∃ p > bound, ∃ hp : p.Prime, p % 4 = 1 ∧
      letI : Fact p.Prime := ⟨hp⟩
      ∃ t : ZMod p,
        (∀ i < k, quadraticChar (ZMod p) (t + i) = if neg i then (-1 : ℤ) else 1) ∧
        (∀ i < k, t + i ≠ 0) ∧
        (∀ i < k, ∀ j < k, t + i + (t+j) ≠ 0) := by
  obtain ⟨p,hp,ppr,hp4,hs⟩ := exists_prime_signed_slopes k
    (max bound (2 * (signStride k * (k + 1)))) neg
  let _ : Fact p.Prime := ⟨ppr⟩
  have hbound := lt_of_le_of_lt (le_max_right _ _) hp
  have hd0 := stride_pos k
  have hdk : signStride k ≤ signStride k * (k+1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hdp : signStride k < p := by omega
  let d := (signStride k : ZMod p)
  have hd : d ≠ 0 := by
    dsimp [d]
    rw [ZMod.natCast_eq_zero_iff]
    exact fun h ↦ hdp.not_ge (Nat.le_of_dvd hd0 h)
  let t : ZMod p := 1 - d⁻¹
  have hsi (i : ℕ) : (signSlope k i : ZMod p) = d * (t+i) := by
    have h : (signSlope k i : ZMod p) + 1 = d * (i+1) := by
      dsimp [d]
      have h := congrArg (fun n : ℕ ↦ (n : ZMod p)) (slope_add_one k i)
      push_cast at h; exact h
    dsimp [t]
    field_simp [hd]; linear_combination h
  have hdchr : quadraticChar (ZMod p) d = 1 := by
    have he : d = (2 * (k.factorial : ZMod p)) ^ 2 := by
      dsimp [d, signStride]; push_cast; ring
    rw [he]; apply quadraticChar_sq_one'
    intro hz
    simp [hz] at he; contradiction
  have hchr (i : ℕ) (hi : i < k) : quadraticChar (ZMod p) (t+i) = (if neg i then (-1:ℤ) else 1) := by
    have hh := hs i hi
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym, Int.cast_natCast, hsi,
      map_mul, hdchr, one_mul] at hh
    exact hh
  have hsz (i : ℕ) (hi : i < k) : signSlope k i ≤ signStride k * (k+1) := by
    have hh := slope_add_one k i
    have := Nat.mul_le_mul_left (signStride k) (show i+1 ≤ k+1 by omega)
    omega
  refine ⟨p, lt_of_le_of_lt (le_max_left _ _) hp, ppr, hp4, t, hchr, ?_, ?_⟩
  · intro i hi hzero
    have hh := hchr i hi
    simp only [hzero, quadraticChar_zero] at hh
    split at hh <;> norm_num at hh
  · intro i hi j hj hzero
    have h : ((signSlope k i + signSlope k j : ℕ) : ZMod p) = 0 := by
      push_cast
      rw [hsi, hsi, ← mul_add, hzero, mul_zero]
    rw [ZMod.natCast_eq_zero_iff] at h
    have hpos := slope_ne_zero k i
    have hu := Nat.le_of_dvd (by omega : 0 < signSlope k i + signSlope k j) h
    have := hsz i hi
    have := hsz j hj
    omega

end Erdos66Template

