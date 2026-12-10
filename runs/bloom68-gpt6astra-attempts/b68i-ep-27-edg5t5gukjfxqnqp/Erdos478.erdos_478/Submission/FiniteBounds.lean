import Submission.Moments

/-!
# Unconditional finite bounds for the factorial-residue image

For `M p = |{k! % p : 1 ≤ k < p}|`, this standalone helper proves
`p - 1 ≤ (M p)^2` at primes, `M p ≤ p - 1` for every natural number,
and divergence of `M` along the prime filter. It also proves the Wilson
bound `M p ≤ p - 3` when `p ≥ 7` is prime and `p % 4 = 3`.

These are partial results only: no factorial-residue density limit or
settlement of the density problem is asserted. The Wilson argument is
adapted from the independently checked research file `Wilson478Audit.lean`.
-/

set_option autoImplicit false

namespace Factorial478FiniteBounds

open Finset Filter
open scoped Topology

/-- The factorial residues represented by the indices `1, ..., p - 1`. -/
def factorialResidues (p : ℕ) : Finset ℕ :=
  (Ico 1 p).image (fun k => k.factorial % p)

/-- The number of distinct factorial residues on the usual positive-index domain. -/
def M (p : ℕ) : ℕ := (factorialResidues p).card

/-- Two consecutive factorial residues recover their index below a prime:
`n! = n * (n - 1)!`, and the lower factorial is nonzero in `ZMod p`. -/
theorem consecutive_factorial_pair_injOn (p : ℕ) (hp : p.Prime) :
    Set.InjOn (fun n : ℕ => ((n - 1).factorial % p, n.factorial % p))
      (Ico 1 p : Finset ℕ) := by
  let : Fact p.Prime := ⟨hp⟩
  intro n hn m hm hpair
  obtain ⟨hnpos, hnlt⟩ := mem_Ico.mp hn
  obtain ⟨hmpos, hmlt⟩ := mem_Ico.mp hm
  have hlow : ((n - 1).factorial : ZMod p) = ((m - 1).factorial : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff' _ _ p).mpr (congrArg Prod.fst hpair)
  have hupp : (n.factorial : ZMod p) = (m.factorial : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff' _ _ p).mpr (congrArg Prod.snd hpair)
  have hmul : (n : ZMod p) * ((n - 1).factorial : ZMod p) =
      (m : ZMod p) * ((n - 1).factorial : ZMod p) := by
    calc
      _ = (n.factorial : ZMod p) := by
        rw [← Nat.cast_mul, Nat.mul_factorial_pred (by omega : n ≠ 0)]
      _ = (m.factorial : ZMod p) := hupp
      _ = (m : ZMod p) * ((m - 1).factorial : ZMod p) := by
        rw [← Nat.cast_mul, Nat.mul_factorial_pred (by omega : m ≠ 0)]
      _ = _ := by rw [hlow]
  have hnm : (n : ZMod p) = (m : ZMod p) :=
    mul_right_cancel₀
      (Factorial478Moments.factorial_cast_ne_zero p (n - 1) (by omega)) hmul
  have hmod := (ZMod.natCast_eq_natCast_iff' n m p).mp hnm
  simpa only [Nat.mod_eq_of_lt hnlt, Nat.mod_eq_of_lt hmlt] using hmod

/-- The injective consecutive-pair map lands in the square of the factorial
image. At `n = 1`, its first coordinate `0!` is represented by `1!`. -/
theorem sub_one_le_M_sq (p : ℕ) (hp : p.Prime) : p - 1 ≤ M p ^ 2 := by
  have hmap : Set.MapsTo
      (fun n : ℕ => ((n - 1).factorial % p, n.factorial % p))
      (Ico 1 p : Finset ℕ)
      (factorialResidues p ×ˢ factorialResidues p : Finset (ℕ × ℕ)) := by
    intro n hn
    apply mem_product.mpr
    refine ⟨?_, mem_image_of_mem _ hn⟩
    change (n - 1).factorial % p ∈ (Ico 1 p).image (fun k => k.factorial % p)
    rw [← Factorial478Moments.factorial_image_range_eq_Ico p hp.two_le]
    apply mem_image_of_mem
    exact mem_range.mpr (by have := (mem_Ico.mp hn).2; omega)
  have hcard := card_le_card_of_injOn _ hmap (consecutive_factorial_pair_injOn p hp)
  simpa only [Nat.card_Ico, card_product, M, pow_two] using hcard

/-- An image has at most as many elements as its domain; primality is not needed. -/
theorem M_le_sub_one (p : ℕ) : M p ≤ p - 1 := by
  simpa only [M, factorialResidues, Nat.card_Ico] using
    (card_image_le (s := Ico 1 p) (f := fun k => k.factorial % p))

/-- The normalized image size lies in `[0, 1]`, including `p = 0` under
Lean's convention `x / 0 = 0`. -/
theorem density_mem_Icc (p : ℕ) :
    (M p : ℝ) / p ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · by_cases hp : p = 0
    · simp [hp]
    · apply (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp))).mpr
      exact_mod_cast (M_le_sub_one p).trans (Nat.sub_le p 1)

/-- Infinitude of primes makes the prime filter nontrivial. -/
theorem primes_filter_neBot :
    (atTop ⊓ principal {p : ℕ | p.Prime}).NeBot := by
  exact frequently_iff_neBot.mp (frequently_atTop.mpr Nat.exists_infinite_primes)

/-- The image cardinality grows without bound along primes, directly from
`p - 1 ≤ (M p)^2`; no assertion about its normalized limiting density is made. -/
theorem tendsto_M_atTop_primes :
    Tendsto M (atTop ⊓ principal {p : ℕ | p.Prime}) atTop := by
  apply tendsto_atTop.mpr
  intro b
  have hprime : ∀ᶠ p in (atTop ⊓ principal {p : ℕ | p.Prime}), p.Prime :=
    Eventually.filter_mono inf_le_right (by simp)
  have hlarge : ∀ᶠ p in (atTop ⊓ principal {p : ℕ | p.Prime}), b ^ 2 + 1 ≤ p :=
    Eventually.filter_mono inf_le_left (eventually_ge_atTop (b ^ 2 + 1))
  filter_upwards [hprime, hlarge] with p hp hlarge
  have hbound := sub_one_le_M_sq p hp
  have hsquare : b ^ 2 ≤ M p ^ 2 := by omega
  nlinarith

/-- Wilson reflection, including the endpoint `k = 0`. -/
theorem factorial_reflection (p k : ℕ) [Fact p.Prime] (hk : k < p) :
    (k.factorial : ZMod p) * ((p - 1 - k).factorial : ZMod p) =
      (-1) ^ (k + 1) := by
  have hle : k ≤ p - 1 := by omega
  have h := congrArg (fun n : ℕ => (n : ZMod p))
    (Nat.factorial_mul_descFactorial hle)
  simp only [Nat.cast_mul, ZMod.cast_descFactorial (Nat.le_of_lt hk),
    ZMod.wilsons_lemma] at h
  have hs : ((-1 : ZMod p) ^ k) * ((-1 : ZMod p) ^ k) = 1 := by
    rw [← mul_pow]
    simp
  calc
    (k.factorial : ZMod p) * ((p - 1 - k).factorial : ZMod p) =
        ((-1 : ZMod p) ^ k) *
          (((p - 1 - k).factorial : ZMod p) *
            ((-1 : ZMod p) ^ k * (k.factorial : ZMod p))) := by
      calc
        _ = (1 : ZMod p) *
            ((k.factorial : ZMod p) * ((p - 1 - k).factorial : ZMod p)) := by simp
        _ = _ := by
          conv_lhs => rw [← hs]
          ring
    _ = ((-1 : ZMod p) ^ k) * (-1) := by rw [h]
    _ = (-1) ^ (k + 1) := by rw [pow_succ]

/-- For a prime `p ≡ 3 (mod 4)`, the central factorial is `1` or `-1`. -/
theorem middle_factorial_eq_one_or_neg_one (p : ℕ) [Fact p.Prime]
    (hmod : p % 4 = 3) :
    (((p - 1) / 2).factorial : ZMod p) = 1 ∨
      (((p - 1) / 2).factorial : ZMod p) = -1 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hmid : (p - 1) / 2 < p := by omega
  have h := factorial_reflection p ((p - 1) / 2) hmid
  have heq : p - 1 - (p - 1) / 2 = (p - 1) / 2 := by omega
  have heven : Even ((p - 1) / 2 + 1) := by
    exact ⟨p / 4 + 1, by omega⟩
  rw [heq, heven.neg_one_pow] at h
  exact mul_self_eq_one_iff.mp h

/-- The penultimate factorial of an odd prime represents `1`. -/
theorem penultimate_factorial_eq_one (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    ((p - 2).factorial : ZMod p) = 1 := by
  have h := factorial_reflection p 1 (by omega)
  simpa [Nat.sub_sub] using h

/-- Deleting indices `1` and `(p - 1) / 2` loses no factorial residue:
their values are still represented at `p - 2` or `p - 1`. -/
theorem factorial_image_erase_one_middle (p : ℕ) (hprime : p.Prime)
    (hp : 7 ≤ p) (hmod : p % 4 = 3) :
    factorialResidues p =
      (((Ico 1 p).erase 1).erase ((p - 1) / 2)).image
        (fun k => k.factorial % p) := by
  let : Fact p.Prime := ⟨hprime⟩
  let m := (p - 1) / 2
  let f := fun k : ℕ => k.factorial % p
  let t := ((Ico 1 p).erase 1).erase m
  have hm : 1 < m ∧ m < p - 2 := by dsimp [m]; omega
  have h1 : f 1 = f (p - 2) := by
    apply (ZMod.natCast_eq_natCast_iff' _ _ p).mp
    simpa using (penultimate_factorial_eq_one p (by omega)).symm
  have hmval : f m = f (p - 2) ∨ f m = f (p - 1) := by
    rcases middle_factorial_eq_one_or_neg_one p hmod with h | h
    · left
      apply (ZMod.natCast_eq_natCast_iff' _ _ p).mp
      exact h.trans (penultimate_factorial_eq_one p (by omega)).symm
    · right
      apply (ZMod.natCast_eq_natCast_iff' _ _ p).mp
      exact h.trans (ZMod.wilsons_lemma p).symm
  have hlast : p - 1 ∈ t := by
    simp only [t, mem_erase, mem_Ico]
    omega
  have hnext : p - 2 ∈ t := by
    simp only [t, mem_erase, mem_Ico]
    omega
  have hsub : (Ico 1 p).image f ⊆ t.image f := by
    intro a ha
    obtain ⟨k, hk, rfl⟩ := mem_image.mp ha
    by_cases hk1 : k = 1
    · exact mem_image.mpr ⟨p - 2, hnext, by simpa [hk1] using h1.symm⟩
    by_cases hkm : k = m
    · subst k
      rcases hmval with h | h
      · exact mem_image.mpr ⟨p - 2, hnext, h.symm⟩
      · exact mem_image.mpr ⟨p - 1, hlast, h.symm⟩
    · exact mem_image.mpr ⟨k,
        mem_erase.mpr ⟨hkm, mem_erase.mpr ⟨hk1, hk⟩⟩, rfl⟩
  apply Subset.antisymm hsub
  apply image_subset_image
  exact (erase_subset _ _).trans (erase_subset _ _)

/-- The Wilson obstruction saves two positions, giving `M p ≤ p - 3`.
This finite bound is not an asymptotic density determination. -/
theorem M_le_sub_three (p : ℕ) (hprime : p.Prime)
    (hp : 7 ≤ p) (hmod : p % 4 = 3) : M p ≤ p - 3 := by
  have hmem1 : 1 ∈ Ico 1 p := by simp; omega
  have hmemm : (p - 1) / 2 ∈ (Ico 1 p).erase 1 := by
    simp only [mem_erase, mem_Ico]
    omega
  unfold M
  rw [factorial_image_erase_one_middle p hprime hp hmod]
  apply card_image_le.trans
  rw [card_erase_of_mem hmemm, card_erase_of_mem hmem1, Nat.card_Ico]
  omega

end Factorial478FiniteBounds
