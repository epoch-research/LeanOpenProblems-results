import Submission.E773.GuardDivisor10

/-!
# A power bound for representations as a sum of two positive squares

Local adaptation of the shared `SumSquareReps.lean` (f-82). A representation
of `s` gives a first-quadrant Gaussian divisor of `s`. Counting all divisor
classes (not just those of norm `s`) costs at most `τ(s)²`: a rational prime
is a Gaussian prime or a product of two Gaussian primes, with repetition allowed.
-/

namespace Erdos773.LongRows.RepBound

/-- A finite cover of the divisors of `z` modulo Gaussian units. -/
private def DivisorCover (z : GaussianInt) (k : ℕ) : Prop :=
  ∃ T : Finset (Associates GaussianInt), T.card ≤ k ∧
    ∀ d : GaussianInt, d ∣ z → Associates.mk d ∈ T

private lemma cover_mul {x y : GaussianInt} {a b : ℕ}
    (hx : DivisorCover x a) (hy : DivisorCover y b) : DivisorCover (x * y) (a * b) := by
  classical
  obtain ⟨S, hS, hx⟩ := hx
  obtain ⟨T, hT, hy⟩ := hy
  refine ⟨Finset.image₂ (· * ·) S T, (Finset.card_image₂_le ..).trans (Nat.mul_le_mul hS hT), ?_⟩
  intro d hd
  obtain ⟨f, g, hf, hg, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  rw [← Associates.mk_mul_mk]
  exact Finset.mem_image₂_of_mem (hx f hf) (hy g hg)

private lemma cover_prime_pow {z : GaussianInt} (hz : Prime z) (k : ℕ) :
    DivisorCover (z ^ k) (k + 1) := by
  classical
  refine ⟨(Finset.range (k + 1)).image (fun j ↦ Associates.mk (z ^ j)),
    Finset.card_image_le.trans_eq (Finset.card_range _), ?_⟩
  intro d hd
  obtain ⟨i, hi, hassoc⟩ := (dvd_prime_pow hz k).mp hd
  exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi),
    (Associates.mk_eq_mk_iff_associated.mpr hassoc).symm⟩

private lemma gaussian_prime_of_norm_prime {z : GaussianInt} (hz : Prime z.norm) : Prime z := by
  apply irreducible_iff_prime.mp
  refine ⟨fun h ↦ hz.not_isUnit ((Zsqrtd.isUnit_iff_norm_isUnit _).mp h), ?_⟩
  intro a b hab
  have h : z.norm = a.norm * b.norm := by rw [hab, Zsqrtd.norm_mul]
  exact (hz.irreducible.isUnit_or_isUnit h).imp (Zsqrtd.isUnit_iff_norm_isUnit _).mpr
    (Zsqrtd.isUnit_iff_norm_isUnit _).mpr

private lemma cover_nat : ∀ n : ℕ, n ≠ 0 → DivisorCover (n : GaussianInt) (n.divisors.card ^ 2) := by
  apply Nat.recOnPrimeCoprime
  · simp
  · intro p k hp _
    rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range, Nat.cast_pow]
    by_cases hpi : Irreducible (p : GaussianInt)
    · obtain ⟨T, hT, hmem⟩ := cover_prime_pow hpi.prime k
      exact ⟨T, hT.trans (Nat.le_self_pow (by decide) _), hmem⟩
    · let : Fact p.Prime := ⟨hp⟩
      obtain ⟨a, b, hab⟩ := GaussianInt.sq_add_sq_of_nat_prime_of_not_irreducible p hpi
      let z : GaussianInt := ⟨a, b⟩
      have hn : z.norm = p := by
        simpa [z, Zsqrtd.norm, sq] using congrArg (Nat.cast : ℕ → ℤ) hab
      have hz : Prime z.norm := hn ▸ Nat.prime_iff_prime_int.mp hp
      have hpz : (p : GaussianInt) = z * star z := by simpa [hn] using Zsqrtd.norm_eq_mul_conj z
      rw [hpz, mul_pow, sq]
      exact cover_mul (cover_prime_pow (gaussian_prime_of_norm_prime hz) k)
        (cover_prime_pow (gaussian_prime_of_norm_prime (by simpa using hz : Prime (star z).norm)) k)
  · intro a b ha hb hab hA hB _
    rw [Nat.cast_mul, hab.card_divisors_mul, mul_pow]
    exact cover_mul (hA (by omega)) (hB (by omega))

/-- No two distinct Gaussian integers strictly inside the first quadrant are associates. -/
private lemma eq_of_associated_of_pos {x y : GaussianInt}
    (hxr : 0 < x.re) (hxi : 0 < x.im) (hyr : 0 < y.re) (hyi : 0 < y.im)
    (h : Associated x y) : x = y := by
  obtain ⟨u, hu⟩ := h
  let v : GaussianInt := u
  have hn := (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) v).mpr u.isUnit
  have hsq : v.re ^ 2 + v.im ^ 2 = 1 := by simpa [Zsqrtd.norm, sq] using hn
  -- The dot product is positive, so the unit has positive real part and must be one.
  have hdot : x.norm * v.re = x.re * y.re + x.im * y.im := by
    rw [← hu]; simp [Zsqrtd.norm, v]; ring
  have hprod : 0 < x.norm * v.re := hdot ▸ add_pos (mul_pos hxr hyr) (mul_pos hxi hyi)
  have hr : 1 ≤ v.re := Int.add_one_le_of_lt (pos_of_mul_pos_right hprod (GaussianInt.norm_nonneg _))
  have hre : v.re = 1 := by nlinarith only [hr, hsq, sq_nonneg (v.re - 1), sq_nonneg v.im]
  have him : v.im = 0 := by
    rw [hre] at hsq
    have : v.im ^ 2 = 0 := by linarith
    simpa using this
  have hv : v = 1 := Zsqrtd.ext hre him
  simpa [hv] using (show x * v = y from hu)

/-- Counting positive ordered representations in any box by all Gaussian divisor classes. -/
theorem sum_squares_rep_le_divisors_sq (N s : ℕ) (hs : s ≠ 0) :
    ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p : ℕ × ℕ ↦ p.1 ^ 2 + p.2 ^ 2 = s).card ≤
      s.divisors.card ^ 2 := by
  obtain ⟨T, hT, hmem⟩ := cover_nat s hs
  let z (p : ℕ × ℕ) : GaussianInt := ⟨p.1, p.2⟩
  apply le_trans _ hT
  apply Finset.card_le_card_of_injOn (fun p ↦ Associates.mk (z p))
  · intro p hp
    have h := (Finset.mem_filter.mp hp).2
    have hn : (z p).norm = s := by simpa [z, Zsqrtd.norm, sq] using congrArg (Nat.cast : ℕ → ℤ) h
    apply hmem
    exact ⟨star (z p), by simpa [hn] using Zsqrtd.norm_eq_mul_conj (z p)⟩
  · intro p hp q hq hpq
    obtain ⟨hpr, hpi⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    obtain ⟨hqr, hqi⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
    have hpos {a : ℕ} (ha : a ∈ Finset.Icc 1 N) : 0 < (a : ℤ) := by
      exact_mod_cast (Finset.mem_Icc.mp ha).1
    have heq : z p = z q := eq_of_associated_of_pos (hpos hpr) (hpos hpi) (hpos hqr) (hpos hqi)
      (Associates.mk_eq_mk_iff_associated.mp hpq)
    exact Prod.ext (Int.ofNat_inj.mp (congrArg Zsqrtd.re heq))
      (Int.ofNat_inj.mp (congrArg Zsqrtd.im heq))

/-- For each positive exponent the number of ordered representations of `s` as a sum of two
positive squares is `O(s^e)`, uniformly in the upper bound on either coordinate. -/
theorem sum_squares_rep_bound (e : ℝ) (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N s : ℕ), s ≠ 0 →
      (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p : ℕ × ℕ ↦ p.1 ^ 2 + p.2 ^ 2 = s).card : ℝ) ≤
        C * (s : ℝ) ^ e := by
  obtain ⟨C, hC, hD⟩ := divisor_bound (e / 2) (by positivity)
  refine ⟨C ^ 2, sq_pos_of_pos hC, fun N s hs ↦ ?_⟩
  calc
    _ ≤ (s.divisors.card : ℝ) ^ 2 := by exact_mod_cast sum_squares_rep_le_divisors_sq N s hs
    _ ≤ (C * (s : ℝ) ^ (e / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) (hD s) _
    _ = C ^ 2 * (s : ℝ) ^ e := by
      rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg s)]
      congr 2
      push_cast
      ring

end Erdos773.LongRows.RepBound
