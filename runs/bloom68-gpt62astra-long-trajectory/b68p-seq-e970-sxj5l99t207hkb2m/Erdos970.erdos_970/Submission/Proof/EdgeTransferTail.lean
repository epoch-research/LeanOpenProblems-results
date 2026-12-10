import Submission.Proof.BrunBracket

/-! # Completing a sieve of the full prime prefix

On the original shifted interval, a site surviving all primes through `⌊z⌋₊`
either survives the desired prime set `P` or is an actual multiple of some
`p ∈ P` with `z < p`. Counting all multiples in these rows is enough; no
independence of the prime divisibilities is required.
-/

namespace Erdos970.Research.Brun.Edge
open Finset

/-- Completing the full prefix to any set of at most `k` prime labels loses
at most `k * (m/z + 1)` sites, uniformly in the integer shift. The real `z`
is valid in the denominator even though the prefix uses a natural floor. -/
theorem prefix_card_le_full_add_tail {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {k : ℕ} (hPk : P.card ≤ k) {z : ℝ} (hz : 0 < z) (a : ℤ) (m : ℕ) :
    ((liv (Nat.primesLE ⌊z⌋₊) 1 a m).card : ℝ) ≤
      ((liv P 1 a m).card : ℝ) + k * ((m : ℝ) / z + 1) := by
  classical
  let tail := P.filter (fun p => ⌊z⌋₊ < p)
  have hsub : liv (Nat.primesLE ⌊z⌋₊) 1 a m ⊆
      liv P 1 a m ∪ tail.biUnion (fun p => liv ∅ p a m) := by
    intro x hx
    obtain ⟨hxI, h₁, hav⟩ := mem_filter.mp hx
    by_cases h : ∀ p ∈ P, ¬ p ∣ x.natAbs
    · exact mem_union_left _ (mem_filter.mpr ⟨hxI, h₁, h⟩)
    push Not at h
    obtain ⟨p, hp, hd⟩ := h
    have hlarge : ⌊z⌋₊ < p := lt_of_not_ge fun hle =>
      hav p (Nat.mem_primesLE.mpr ⟨hle, hP p hp⟩) hd
    exact mem_union_right _ (mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hp, hlarge⟩,
      mem_filter.mpr ⟨hxI, hd, by simp⟩⟩)
  have hrow (p : ℕ) (hp : p ∈ tail) : ((liv ∅ p a m).card : ℝ) ≤ (m : ℝ) / z + 1 := by
    obtain ⟨hpP, hgt⟩ := mem_filter.mp hp
    have he := approx_empty p (hP p hpP).pos (by simp) a m
    simp only [vol, prod_empty, mul_one, mul_zero, zero_add] at he
    calc
      _ ≤ (m : ℝ) / p + 1 := by linarith only [(abs_le.mp he).2]
      _ ≤ _ := add_le_add_left (div_le_div_of_nonneg_left m.cast_nonneg hz
        (Nat.lt_of_floor_lt hgt).le) 1
  have hcount := (card_le_card hsub).trans ((card_union_le ..).trans
    (Nat.add_le_add_left card_biUnion_le (liv P 1 a m).card))
  have hcast : ((liv (Nat.primesLE ⌊z⌋₊) 1 a m).card : ℝ) ≤
      ((liv P 1 a m).card : ℝ) + ∑ p ∈ tail, ((liv ∅ p a m).card : ℝ) := by
    exact_mod_cast hcount
  apply hcast.trans
  gcongr _ + ?_
  calc
    _ ≤ ∑ _p ∈ tail, ((m : ℝ) / z + 1) := sum_le_sum hrow
    _ = (tail.card : ℝ) * ((m : ℝ) / z + 1) := by simp only [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show tail.card ≤ k from (card_filter_le ..).trans hPk)) (by positivity)

/-- A positive surplus over the tail budget on every shift gives an actual
coprime site for every admissible modulus, not just a sifted prefix site. -/
theorem bound_of_prefix_gt_tail {k m : ℕ} {z : ℝ} (hz : 0 < z)
    (h : ∀ a : ℤ, (k : ℝ) * ((m : ℝ) / z + 1) <
      ((liv (Nat.primesLE ⌊z⌋₊) 1 a m).card : ℝ)) : IntervalBound k m := by
  intro n hn hcard a
  have hc := prefix_card_le_full_add_tail (P := n.primeFactors)
    (fun _ => Nat.prime_of_mem_primeFactors) hcard hz a m
  have hpos : 0 < ((liv n.primeFactors 1 a m).card : ℝ) := by linarith only [hc, h a]
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (liv n.primeFactors 1 a m).card by exact_mod_cast hpos)
  obtain ⟨hxI, -, hav⟩ := mem_filter.mp hx
  obtain ⟨hlo, hhi⟩ := mem_Ico.mp hxI
  have he : (↑((x - a).toNat) : ℤ) = x - a := Int.toNat_of_nonneg (by omega)
  refine ⟨(x - a).toNat, by omega, ?_⟩
  rw [he, add_sub_cancel]
  by_contra hnc
  obtain ⟨p, hp, hd, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  exact hav p (hp.mem_primeFactors hpn hn.ne') hd

end Erdos970.Research.Brun.Edge
