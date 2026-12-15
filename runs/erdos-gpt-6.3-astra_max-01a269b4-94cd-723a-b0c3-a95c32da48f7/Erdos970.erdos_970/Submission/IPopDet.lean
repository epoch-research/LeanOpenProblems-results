import Submission.IncDef
import Submission.Col

/-!
# Prime divisors of a triple determinant

A common label `(p,b)` on three points forces the three remainders to lie
on the line `t = a - b*d` modulo `p`. If the determinant is nonzero, its
size severely limits the number of such primes, and each prime has at most
one possible `b`.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Inc.PopAux
open Zip Real Finset

/-- The distinguished residue attached to `d` hits the label `e`. -/
def hit (P : ℝ) (a : ℤ) (d : ℕ) (e : ℕ × ℕ) : Prop :=
  e.1 ∈ block P ∧ shift a d % (e.1 : ℤ) = (e.2 : ℤ)

instance (P : ℝ) (a : ℤ) (d : ℕ) (e : ℕ × ℕ) : Decidable (hit P a d e) := by
  unfold hit; infer_instance

/-- Multiplicity of a triple, counted with labels from the certificate `D`. -/
def common (P : ℝ) (a : ℤ) (D : Finset (ℕ × ℕ)) (i j k : ℕ) : ℝ :=
  ((D.filter fun e ↦ hit P a i e ∧ hit P a j e ∧ hit P a k e).card : ℝ)

variable {P X : ℝ} {a : ℤ} {i j k : ℕ} {e : ℕ × ℕ}

lemma common_le_card (P : ℝ) (a : ℤ) (D : Finset (ℕ × ℕ)) (i j k : ℕ) :
    common P a D i j k ≤ D.card :=
  Nat.cast_le.mpr (card_filter_le _ _)

/-- Both differences of shifts vanish modulo `p`. After expanding the
remainders, the determinant is a combination of just these differences. -/
private lemma dvd_delta (hi : hit P a i e) (hj : hit P a j e) (hk : hit P a k e) :
    (e.1 : ℤ) ∣ delta a i j k := by
  have hki : (e.1 : ℤ) ∣ shift a i - shift a k :=
    Int.modEq_iff_dvd.mp (hk.2.trans hi.2.symm)
  have hkj : (e.1 : ℤ) ∣ shift a j - shift a k :=
    Int.modEq_iff_dvd.mp (hk.2.trans hj.2.symm)
  rw [show delta a i j k =
      (i:ℤ) * (k - (j:ℤ)) * (shift a i - shift a k) +
      (j:ℤ) * (i - (k:ℤ)) * (shift a j - shift a k) by
    unfold delta rem; ring]
  exact dvd_add (dvd_mul_of_dvd_right hki _) (dvd_mul_of_dvd_right hkj _)

private lemma diffs_le (a : ℤ) (hi : i ∈ seg X) (hj : j ∈ seg X) :
    |(rem a i:ℝ) - rem a j| ≤ X ∧ |(i:ℝ) - j| ≤ X := by
  obtain ⟨hi0, hix⟩ := mem_seg.mp hi
  obtain ⟨hj0, hjx⟩ := mem_seg.mp hj
  have hi1 : -(i:ℝ) < rem a i := by exact_mod_cast neg_lt_rem a i hi0
  have hi2 : (rem a i:ℝ) ≤ 0 := by exact_mod_cast rem_le a i hi0
  have hj1 : -(j:ℝ) < rem a j := by exact_mod_cast neg_lt_rem a j hj0
  have hj2 : (rem a j:ℝ) ≤ 0 := by exact_mod_cast rem_le a j hj0
  rw [abs_le, abs_le]
  exact ⟨⟨by linarith, by linarith⟩,
    ⟨by linarith [Nat.cast_nonneg (α := ℝ) i], by linarith [Nat.cast_nonneg (α := ℝ) j]⟩⟩

/-- The points live in a box of side `X`, independently of `a`. -/
private lemma delta_bound (a : ℤ) (hi : i ∈ seg X) (hj : j ∈ seg X) (hk : k ∈ seg X) :
    ((delta a i j k).natAbs:ℝ) ≤ 2*X^2 := by
  obtain ⟨hij, hij'⟩ := diffs_le a hi hj
  obtain ⟨hik, hik'⟩ := diffs_le a hi hk
  have hX := (abs_nonneg _).trans hij
  rw [Nat.cast_natAbs, Int.cast_abs, delta]
  push_cast
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, show 2*X^2 = X*X + X*X by ring]
  exact add_le_add (mul_le_mul hij hik' (abs_nonneg _) hX)
    (mul_le_mul hik hij' (abs_nonneg _) hX)

private lemma factors_bound (hX : 2 ≤ X) {n : ℕ} (hn : n ≠ 0) (hnX : (n:ℝ) ≤ 2*X^2) :
    (n.primeFactors.card:ℝ) ≤ 10 * log X := by
  -- The product of the distinct prime divisors divides n and each is ≥ 2.
  have hp : 2 ^ n.primeFactors.card ≤ n := by
    refine (pow_card_le_prod n.primeFactors id 2 ?_).trans
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n))
    exact fun _ h ↦ (Nat.prime_of_mem_primeFactors h).two_le
  have hp' : (2:ℝ) ^ n.primeFactors.card ≤ n := by exact_mod_cast hp
  have h := log_le_log (by positivity) (hp'.trans hnX)
  rw [log_pow, log_mul (by norm_num) (by positivity), log_pow] at h
  norm_num at h
  have h2 : (1:ℝ)/2 ≤ log 2 := by linarith [log_two_gt_d9]
  linarith only [h, h2, log_le_log (by norm_num) hX,
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) n.primeFactors.card)]

/-- On a noncollinear triple, projecting its common labels to the first
coordinate injects into the prime factors of the determinant. -/
lemma noncollinear (P : ℝ) (D : Finset (ℕ × ℕ)) (hX : 2 ≤ X)
    (hi : i ∈ seg X) (hj : j ∈ seg X) (hk : k ∈ seg X) (hne : delta a i j k ≠ 0) :
    common P a D i j k ≤ 10 * log X := by
  have hn := Int.natAbs_ne_zero.mpr hne
  refine le_trans ?_ (factors_bound hX hn (delta_bound a hi hj hk))
  refine Nat.cast_le.mpr (card_le_card_of_injOn Prod.fst ?_ ?_)
  · intro e he
    obtain ⟨_, hi', hj', hk'⟩ := mem_filter.mp he
    exact Nat.mem_primeFactors.mpr ⟨(mem_pr.mp hi'.1).1,
      Int.natCast_dvd.mp (dvd_delta hi' hj' hk'), hn⟩
  · intro e he f hf h
    have he' := (mem_filter.mp he).2.1
    have hf' := (mem_filter.mp hf).2.1
    refine Prod.ext h (Int.ofNat_inj.mp ?_)
    rw [← he'.2, ← hf'.2, h]

end E970.Inc.PopAux
