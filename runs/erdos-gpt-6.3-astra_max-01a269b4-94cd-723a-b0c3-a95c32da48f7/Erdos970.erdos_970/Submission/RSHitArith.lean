import Submission.Base
import Submission.RSmallDef

/-!
# Arithmetic of simultaneous hits

For a squarefree test `d`, either a prime of `d` dividing one of `m, η`
makes all hits impossible, or both are units modulo `V*d`. In the latter
case we also compute the reciprocal totient, allowing primes of `d` in `V`.
-/

set_option autoImplicit false
noncomputable section
namespace E970.RatCol.Hit
open Finset

/-- Solve the congruence in `ZMod` so the signs of `m` and `η` are retained. -/
private lemma reduced_residue {Q : ℕ} {η m : ℤ} (hQ : 0 < Q)
    (hη : Q.Coprime η.natAbs) (hm : Q.Coprime m.natAbs) :
    ∃ a : ℕ, Q.Coprime a ∧ ∀ r : ℕ, (Q:ℤ) ∣ m*r - η ↔ r ≡ a [MOD Q] := by
  let : NeZero Q := ⟨hQ.ne'⟩
  have um : IsUnit (m : ZMod Q) := by
    rwa [ZMod.coe_int_isUnit_iff_isCoprime, Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
  have uη : IsUnit (η : ZMod Q) := by
    rwa [ZMod.coe_int_isUnit_iff_isCoprime, Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
  obtain ⟨a, ha⟩ := ZMod.natCast_zmod_surjective ((m : ZMod Q)⁻¹ * (η : ZMod Q))
  refine ⟨a, Nat.Coprime.symm ?_, fun r ↦ ?_⟩
  · rw [← ZMod.isUnit_iff_coprime, ha]
    exact (ZMod.isUnit_inv um).mul uη
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
        sub_eq_zero, ← ZMod.natCast_eq_natCast_iff, ha]
    constructor
    · intro h
      rw [← h, ← mul_assoc, ZMod.inv_mul_of_unit _ um, one_mul]
    · intro h
      rw [h, ← mul_assoc, ZMod.mul_inv_of_unit _ um, one_mul]

/-- At each new prime `p` the totient gains a factor `p` if `p ∣ V`,
and a factor `p-1` otherwise. Squarefreeness allows one step per prime. -/
private lemma density {V d : ℕ} {η m : ℤ} (hd : Squarefree d)
    (h : ∀ p ∈ d.primeFactors, ¬ ((p:ℤ) ∣ η ∨ (p:ℤ) ∣ m)) :
    1 / (V.totient:ℝ) * (∏ p ∈ d.primeFactors, dens V η m p) =
      1 / ((V*d).totient:ℝ) := by
  have aux : ∀ s : Finset ℕ, s ⊆ d.primeFactors →
      1 / (V.totient:ℝ) * (∏ p ∈ s, dens V η m p) =
        1 / ((V * ∏ p ∈ s, p).totient:ℝ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih =>
      intro hs
      obtain ⟨hpd, hsd⟩ := insert_subset_iff.mp hs
      have pp := Nat.prime_of_mem_primeFactors hpd
      have ps : ∀ q ∈ s, Nat.Prime q := fun q hq ↦ Nat.prime_of_mem_primeFactors (hsd hq)
      have hps : ¬p ∣ ∏ q ∈ s, q := by
        intro hdiv
        have hpos : 0 < ∏ q ∈ s, q := prod_pos fun q hq ↦ (ps q hq).pos
        apply hp
        rw [← Nat.primeFactors_prod ps]
        exact Nat.mem_primeFactors.mpr ⟨pp, hdiv, hpos.ne'⟩
      rw [prod_insert hp, prod_insert hp, mul_left_comm (1 / (V.totient:ℝ)), ih hsd,
          mul_left_comm V, dens, if_neg (h p hpd)]
      by_cases hpV : p ∣ V
      · rw [if_pos hpV, one_div_mul_one_div,
            Nat.totient_mul_of_prime_of_dvd pp (dvd_mul_of_dvd_left hpV _), Nat.cast_mul]
      · have hn : ¬p ∣ V * ∏ q ∈ s, q := mt pp.dvd_mul.mp (not_or.mpr ⟨hpV, hps⟩)
        rw [if_neg hpV, one_div_mul_one_div, Nat.totient_mul_of_prime_of_not_dvd pp hn,
            Nat.cast_mul, Nat.cast_sub pp.one_lt.le, Nat.cast_one]
  simpa only [Nat.prod_primeFactors_of_squarefree hd] using aux d.primeFactors (by rfl)

/-- Dichotomy between a zero local factor and one reduced progression. -/
lemma classify {R : ℝ} {z V d K : ℕ} {η m : ℤ} (hzR : (z:ℝ) ≤ R) (hV : 0 < V)
    (hu : Usable V z η m) (hd : d ∈ monoSet z K) :
    ((∏ q ∈ d.primeFactors, dens V η m q) = 0 ∧
      ∀ r ∈ block R, ¬ (V:ℤ)*d ∣ m*r - η) ∨
    (1 / (V.totient:ℝ) * (∏ q ∈ d.primeFactors, dens V η m q) =
      1 / ((V*d).totient:ℝ) ∧ ∃ a : ℕ, (V*d).Coprime a ∧
        ∀ r : ℕ, (V:ℤ)*d ∣ m*r - η ↔ r ≡ a [MOD V*d]) := by
  obtain ⟨hsf, hsmall⟩ := (mem_filter.mp hd).2
  by_cases hh : ∀ q ∈ d.primeFactors, ¬ ((q:ℤ) ∣ η ∨ (q:ℤ) ∣ m)
  · right
    refine ⟨density hsf hh, ?_⟩
    have hη : d.Coprime η.natAbs := Nat.coprime_of_dvd fun q pq hqd hq ↦
      hh q (Nat.mem_primeFactors.mpr ⟨pq, hqd, hsf.ne_zero⟩) (Or.inl (Int.natCast_dvd.mpr hq))
    have hm : d.Coprime m.natAbs := Nat.coprime_of_dvd fun q pq hqd hq ↦
      hh q (Nat.mem_primeFactors.mpr ⟨pq, hqd, hsf.ne_zero⟩) (Or.inr (Int.natCast_dvd.mpr hq))
    simpa only [Nat.cast_mul] using reduced_residue (Nat.mul_pos hV (Nat.pos_of_ne_zero hsf.ne_zero))
      (hu.1.mul_left hη) (hu.2.1.mul_left hm)
  · left
    push Not at hh
    obtain ⟨q, hq, hbad⟩ := hh
    refine ⟨prod_eq_zero hq (by rw [dens, if_pos hbad]), ?_⟩
    intro r hr hit
    have pq := Nat.prime_of_mem_primeFactors hq
    have hqz := hsmall q hq
    -- `q` is strictly below the block, so it cannot divide the prime `r`.
    have hqr : q < r := by
      have h : (q:ℝ) < z := by exact_mod_cast hqz
      exact_mod_cast (h.trans_le hzR).trans (mem_pr.mp hr).2.1
    have hnr : ¬(q:ℤ) ∣ (r:ℤ) := by
      rw [Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq pq (mem_pr.mp hr).1]
      exact hqr.ne
    have he : (q:ℤ) ∣ m*r - η :=
      (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hq)) _).trans hit
    apply hu.2.2 q (Nat.mem_primesBelow.mpr ⟨hqz, pq⟩)
    rcases hbad with hη | hm
    · exact ⟨hη, ((Nat.prime_iff_prime_int.mp pq).dvd_or_dvd
        ((dvd_sub_left hη).mp he)).resolve_right hnr⟩
    · exact ⟨(dvd_sub_right (dvd_mul_of_dvd_left hm _)).mp he, hm⟩

end E970.RatCol.Hit
