import FormalConjecturesUtil
/-! # Finite residue evaluations for multiquadratic digit hashes

Modulo an odd auxiliary prime ℓ, all scalar radicands split in the *same* finite
field of cardinality ℓ².  Sign choices of the square roots separate the coordinates
of each nonzero reduced multiquadratic digit, by Walsh orthogonality. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos66Hash
open Finset
open scoped BigOperators
noncomputable section
variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

def sgn (b : Bool) : K := if b then -1 else 1

def walsh (s : Finset ι) (b : ι → Bool) : K := ∏ i ∈ s, sgn (b i)

lemma walsh_as_prod (s : Finset ι) (b : ι → Bool) :
    walsh (K := K) s b = ∏ i, (if i ∈ s then sgn (b i) else 1) := by
  simp [walsh, Finset.prod_ite_mem]

lemma walsh_orthogonal (s t : Finset ι) :
    ∑ b : ι → Bool, walsh (K := K) s b * walsh t b =
      if s = t then 2 ^ Fintype.card ι else 0 := by
  let f : ι → Bool → K := fun i b =>
    (if i ∈ s then sgn b else 1)*(if i ∈ t then sgn b else 1)
  have h : (∑ b : ι → Bool, walsh (K := K) s b * walsh t b) = ∏ i, ∑ b, f i b := by
    rw [Fintype.prod_sum]
    apply sum_congr rfl; intro b _
    rw [walsh_as_prod,walsh_as_prod,←prod_mul_distrib]
  rw [h]; split_ifs with hs
  · subst t
    trans ∏ _i : ι, (2 : K)
    · apply prod_congr rfl; intro i _
      by_cases h : i ∈ s <;> simp [Fintype.sum_bool, f, h, sgn] <;> ring
    · simp
  · have hne : ∃ i, ¬ (i ∈ s ↔ i ∈ t) := by
      by_contra! he
      exact hs (ext he)
    obtain ⟨i,hi⟩ := hne
    apply prod_eq_zero (mem_univ i)
    by_cases hs' : i ∈ s <;> by_cases ht' : i ∈ t <;>
      simp_all [f, Fintype.sum_bool, sgn]

/-- Reduce multiquadratic basis coefficients and evaluate at a choice of signs of the roots. -/
def evalSigned (α : ι → K) (b : ι → Bool) (v : Finset ι → K) : K :=
  ∑ s, (v s * (∏ i ∈ s, α i)) * walsh s b

theorem walsh_inversion (α : ι → K) (v : Finset ι → K) (t : Finset ι) :
    ∑ b, evalSigned α b v * walsh t b =
      v t * (∏ i ∈ t, α i) * 2 ^ Fintype.card ι := by
  simp only [evalSigned, sum_mul]
  rw [sum_comm]
  simp_rw [mul_assoc, ←mul_sum, walsh_orthogonal]
  simp

theorem exists_eval_ne_zero [NeZero (2:K)] {α : ι → K} (hα : ∀ i, α i ≠ 0)
    {v : Finset ι → K} (hv : v ≠ 0) : ∃ b, evalSigned α b v ≠ 0 := by
  by_contra! hb
  apply hv; ext t
  have h := walsh_inversion α v t
  simpa [hb, NeZero.ne (2 : K), Finset.prod_ne_zero_iff.mpr fun i _ => hα i] using h.symm

/-- Every scalar residue has a square root in the common quadratic finite extension. -/
theorem isSquare_scalar_quadratic (ℓ : ℕ) [Fact ℓ.Prime] (hodd : ℓ ≠ 2) (c : ZMod ℓ) :
    IsSquare (algebraMap (ZMod ℓ) (GaloisField ℓ 2) c) := by
  classical
  let F := GaloisField ℓ 2
  letI : Fintype F := Fintype.ofFinite F
  let r := algebraMap (ZMod ℓ) F
  change IsSquare (r c)
  by_cases hc : c = 0
  · simp [hc, r]
  have hr : ringChar F = ℓ := ringChar.eq F ℓ
  apply (FiniteField.isSquare_iff (by rw [hr]; exact hodd) (by simpa only [map_zero] using r.injective.ne hc)).mpr
  have hcF : Fintype.card F = ℓ ^ 2 := by rw [←Nat.card_eq_fintype_card]; exact GaloisField.card ℓ 2 (by decide)
  have h := (Fact.out : ℓ.Prime).odd_of_ne_two hodd
  rcases h with ⟨m,hm⟩
  have he : ℓ ^ 2 / 2 = (ℓ - 1) * (m+1) := by
    rw [hm, show (2*m+1)^2 = (2*m*(m+1))*2+1 by ring]; simp; omega
  rw [hcF,he, pow_mul, ←map_pow, ZMod.pow_card_sub_one_eq_one hc, map_one, one_pow]

end
end Erdos66Hash
