import Mathlib

/-! Finite mask, budget and two-source implications used in the f167 audit.
No distribution statement about an adversarial subset of primes enters these lemmas. -/
namespace Erdos970.TransferAudit14
open Finset
open scoped BigOperators
noncomputable section

/-- A signed raw sieve test on the *same* set of columns; the loss is the raw
coefficient-weighted sum of the individual incidence errors. -/
theorem raw_error {T : Type*} (D : Finset T) (c n mu eps : T → ℝ)
    (he : ∀ h ∈ D, |n h - mu h| ≤ eps h) :
    |(∑ h ∈ D, c h * n h) - ∑ h ∈ D, c h * mu h| ≤ ∑ h ∈ D, |c h| * eps h := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro h hh
  simpa only [abs_mul] using mul_le_mul_of_nonneg_left (he h hh) (abs_nonneg (c h))

/-- A fitted mask can be filled out on each individual true nonterminal `g`
using nonnegative artificial scores; we apply the terminal cap only on `I`. -/
theorem fit_cap {P G : Type*} (I mask : Finset P) (T : Finset G) (hm : mask ⊆ I)
    (S A W : P → G → ℝ) (err : G → ℝ) (C : ℝ)
    (heq : ∀ p ∈ mask, ∀ g ∈ T, S p g = A p g)
    (hpos : ∀ g ∈ T, ∀ p ∈ I, p ∉ mask → 0 ≤ A p g)
    (hart : ∀ g ∈ T, ∑ p ∈ I, A p g ≤ C * (∑ p ∈ I, W p g) + err g) :
    ∑ p ∈ mask, ∑ g ∈ T, S p g ≤ C * (∑ p ∈ I, ∑ g ∈ T, W p g) + ∑ g ∈ T, err g := by
  calc
    _ = ∑ g ∈ T, ∑ p ∈ mask, S p g := Finset.sum_comm
    _ ≤ ∑ g ∈ T, (C * (∑ p ∈ I, W p g) + err g) := by
      refine Finset.sum_le_sum fun g hg => ?_
      rw [Finset.sum_congr rfl fun p hp => heq p hp g hg]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hm (hpos g hg)).trans (hart g hg)
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm (s := T) (t := I)]

/-- Sharp two-branch inequality without probabilities, case splits or division.
`F` is a common lower bound on the independent cap coefficients, `a` the off cap,
`b` the artificial FULL-interval cap. `doff` and `dfit` are deficits already
compared to the *actual* independent caps (which can vary from row to row). -/
theorem gap_mul {F a b Wo Wf doff dfit eo ef : ℝ} (ha : 0 ≤ a) (hFa : a ≤ F)
    (ho : (F - a) * Wo ≤ doff + eo)
    (hf : F * Wf - b * (Wo + Wf) ≤ dfit + ef) (hf' : 0 ≤ dfit + ef) :
    (F - a) * (F - b) * (Wo + Wf) ≤ F * (doff + dfit + eo + ef) := by
  nlinarith only [mul_le_mul_of_nonneg_left ho (ha.trans hFa),
    mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr hFa), mul_nonneg ha hf']

/-- Rough prime divisors of a nonzero determinant. -/
def detPrimes (N w : ℕ) := N.primeFactors.filter fun p => w < p

/-- Direct elementary replacement for any asymptotic uniform divisor bound. -/
theorem rough_power_le (N w : ℕ) (hN : N ≠ 0) : (w + 1) ^ (detPrimes N w).card ≤ N := by
  let s := detPrimes N w
  have hprod : ∏ p ∈ s, p ∣ N :=
    (Finset.prod_dvd_prod_of_subset s N.primeFactors id (Finset.filter_subset ..)).trans
      (Nat.prod_primeFactors_dvd N)
  calc
    _ = ∏ _p ∈ s, (w + 1) := by simp [s]
    _ ≤ ∏ p ∈ s, p := Finset.prod_le_prod' (fun p hp => (Finset.mem_filter.mp hp).2)
    _ ≤ _ := Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hprod

/-- Part of the squarefree prefix not absorbed by a given determinant. -/
def outside (m N : ℕ) : ℕ := ∏ p ∈ m.primeFactors with ¬ p ∣ N, p

/-- Direct encoding by `(subset of rough determinant primes, small residual)`;
there is no number of boxes, divisor-function estimate or log-list exponent
on the right. -/
theorem card_dirty (M : Finset ℕ) {N w B : ℕ} (hN : N ≠ 0)
    (hsq : ∀ m ∈ M, Squarefree m) (hw : ∀ m ∈ M, ∀ p ∈ m.primeFactors, w < p)
    (hout : ∀ m ∈ M, outside m N ≤ B) :
    M.card ≤ 2 ^ (detPrimes N w).card * (B + 1) := by
  let U := (detPrimes N w).powerset ×ˢ Finset.range (B+1)
  let f (e : Finset ℕ × ℕ) : ℕ := (∏ p ∈ e.1, p) * e.2
  have henc : M ⊆ U.image f := by
    intro m hm
    let s := m.primeFactors.filter fun p => p ∣ N
    have hsub : s ⊆ detPrimes N w := by
      intro p hp
      obtain ⟨hp1,hp2⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hp1, hp2, hN⟩, hw _ hm _ hp1⟩
    apply Finset.mem_image.mpr
    refine ⟨(s, outside m N), Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hsub,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hout m hm))⟩, ?_⟩
    change (∏ p ∈ s, p) * outside m N = m
    exact (Finset.prod_filter_mul_prod_filter_not m.primeFactors (fun p => p ∣ N) id).trans
      (Nat.prod_primeFactors_of_squarefree (hsq m hm))
  calc
    _ ≤ (U.image f).card := Finset.card_le_card henc
    _ ≤ U.card := Finset.card_image_le
    _ = _ := by simp [U]

/-- The physical miss product. Denominator primes need no special convention
since the divisibility predicate also covers them. -/
def misses (m : ℕ) (a : ℕ → ℤ) (u q : ℤ) : Finset ℕ :=
  m.primeFactors.filter fun p => ¬(p : ℤ) ∣ q * a p - u

def defect (m : ℕ) (a : ℕ → ℤ) (u q : ℤ) : ℕ := ∏ p ∈ misses m a u q, p

/-- The union-of-defects estimate for two reduced physical sources (even the
reducedness is not needed for the determinant implication itself). -/
theorem outside_dvd_defects (m : ℕ) (a : ℕ → ℤ) (u q u' q' : ℤ) :
    outside m (u*q' - u'*q).natAbs ∣ defect m a u q * defect m a u' q' := by
  classical
  let A := misses m a u q
  let B := misses m a u' q'
  let S := m.primeFactors.filter fun p => ¬p ∣ (u*q'-u'*q).natAbs
  have hs : S ⊆ A ∪ B := by
    intro p hp
    obtain ⟨hpm,hpn⟩ := Finset.mem_filter.mp hp
    by_cases hx : (p : ℤ) ∣ q * a p - u
    · apply Finset.mem_union_right
      apply Finset.mem_filter.mpr; refine ⟨hpm, fun hx' => hpn ?_⟩
      have hc : (p : ℤ) ∣ (q' * a p - u')*q - (q * a p - u)*q' :=
        dvd_sub (dvd_mul_of_dvd_left hx' q) (dvd_mul_of_dvd_left hx q')
      have hdet : (p : ℤ) ∣ u*q' - u'*q := by convert hc using 1; ring
      simpa using (Int.natAbs_dvd_natAbs.mpr hdet)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpm,hx⟩)
  have hu : (∏ p ∈ A ∪ B, p) ∣ (∏ p ∈ A, p) * ∏ p ∈ B, p :=
    ⟨_, (Finset.prod_union_inter (s₁:=A) (s₂:=B) (f:=id)).symm⟩
  exact (Finset.prod_dvd_prod_of_subset S (A ∪ B) id hs).trans hu

end
end Erdos970.TransferAudit14
