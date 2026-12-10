import Submission.Proof.CriticalTransfer
import Submission.Proof.PackEquiv
import Submission.Proof.PrivateIndices27

/-!
# Completing a covered square through its side

At side `x = A * k`, the critical cover uses at most `k` primes. For fixed
`A ≥ 2 * D`, the entire prime prefix through `x` eventually costs at most
another `k`. Multiplication by `primorial x` installs it without moving the
interval. We retain the original witness: privacy after this operation can
only occur at a prime that already covered the very same site.
-/

namespace Erdos970.Research.FullPrefix27

open Brun Finset Filter

theorem primeFactors_mul_primorial {m : ℕ} (hm : 0 < m) (x : ℕ) :
    (m * primorial x).primeFactors = m.primeFactors ∪ Nat.primesLE x := by
  rw [Nat.primeFactors_mul hm.ne' (primorial_ne_zero x), primeFactors_primorial]

/-- The original modulus covers the square *before* completion. Its budget has
room for every prime through the side, even counting overlaps twice. -/
theorem exists_cover_with_prefix_room (hneg : ¬ (Erdos970.Research.QuadraticBound))
    (D : ℕ) (hD : 0 < D) (B : ℕ) :
    ∃ x ≥ B, ∃ m : ℕ, 0 < m ∧ D * (m.primeFactors.card + (Nat.primesLE x).card) ≤ x ∧
      ∃ a : ℤ, Sharp.Covered m a (x ^ 2) := by
  obtain ⟨A₀, -, hcover⟩ := Sharp.not_quadratic_iff_critical_crops.mp hneg 0
  let A := max A₀ (2 * D)
  have h₂D : 2 * D ≤ A := le_max_right ..
  have hA : 0 < A := (Nat.mul_pos (by decide : 0 < 2) hD).trans_le h₂D
  obtain ⟨K, hπ⟩ := eventually_atTop.mp (Pack.eventually_prime_count_mul_le A hA)
  obtain ⟨k, hk, -, m, hm, hcard, a, hcov, -⟩ := hcover A (le_max_left ..) (max K B)
  have hK : K ≤ k := (le_max_left ..).trans hk.le
  have hB : B ≤ A * k := ((le_max_right ..).trans hk.le).trans (Nat.le_mul_of_pos_left k hA)
  refine ⟨A * k, hB, m, hm, ?_, a, hcov⟩
  calc
    D * (m.primeFactors.card + (Nat.primesLE (A * k)).card) ≤ D * (k + k) :=
      Nat.mul_le_mul_left D (Nat.add_le_add hcard (hπ k hK))
    _ = (2 * D) * k := by ring
    _ ≤ A * k := Nat.mul_le_mul_right k h₂D

/-- A counterexample to the quadratic bound gives arbitrarily large covered
squares with the full prefix installed and the requested side-to-cost ratio. -/
theorem exists_full_prefix_cover (hneg : ¬ (Erdos970.Research.QuadraticBound))
    (D : ℕ) (hD : 0 < D) (B : ℕ) :
    ∃ x ≥ B, ∃ n : ℕ, 0 < n ∧ Nat.primesLE x ⊆ n.primeFactors ∧
      D * n.primeFactors.card ≤ x ∧ ∃ a : ℤ, Sharp.Covered n a (x ^ 2) := by
  obtain ⟨x, hx, m, hm, hroom, a, hcov⟩ := exists_cover_with_prefix_room hneg D hD B
  refine ⟨x, hx, m * primorial x, Nat.mul_pos hm (primorial_pos x), ?_, ?_, a, ?_⟩
  · rw [primeFactors_mul_primorial hm]; exact subset_union_right
  · rw [primeFactors_mul_primorial hm]
    exact (Nat.mul_le_mul_left D (card_union_le ..)).trans hroom
  · intro i hi hcop
    exact hcov i hi (Nat.Coprime.of_dvd_right (dvd_mul_right m (primorial x)) hcop)

/-- If the enlarged modulus has at most the owner `p` at a site, the original
owners there are exactly `{p}`. Nonemptiness uses coverage by `m`, not `n`. -/
theorem original_owners_of_private {m n l p : ℕ} {a j : ℤ} (hm : 0 < m)
    (hc : Sharp.Covered m a l) (hsub : m.primeFactors ⊆ n.primeFactors)
    (hj : j ∈ Ico a (a + l)) (hprivate : ∀ q ∈ n.primeFactors, q ∣ j.natAbs → q = p) :
    m.primeFactors.filter (· ∣ j.natAbs) = {p} := by
  apply eq_singleton_iff_nonempty_unique_mem.mpr
  constructor
  · obtain ⟨hlo, hhi⟩ := mem_Ico.mp hj
    have hcast : ((j - a).toNat : ℤ) = j - a := Int.toNat_of_nonneg (by omega)
    have hh := hc (j - a).toNat (by omega)
    rw [hcast, add_sub_cancel] at hh
    obtain ⟨q, hq, hqj, hqm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
    exact ⟨q, mem_filter.mpr ⟨hq.mem_primeFactors hqm hm.ne', hqj⟩⟩
  · intro q hq
    obtain ⟨hqm, hqj⟩ := mem_filter.mp hq
    exact hprivate q (hsub hqm) hqj

open Brun.Edge.Buffer.Joint Brun.Edge.Buffer.Joint.PrivateIndices27

/-- In particular every completed private seed site has its displayed owner
in the original word, and no other original prime divides it. -/
theorem original_owners_of_mem_sites {x m n p : ℕ} {a j : ℤ} (hm : 0 < m)
    (hc : Sharp.Covered m a (x ^ 2)) (hsub : m.primeFactors ⊆ n.primeFactors)
    (hj : j ∈ sites x n a p) : m.primeFactors.filter (· ∣ j.natAbs) = {p} := by
  apply original_owners_of_private hm hc hsub (mem_filter.mp (mem_sites.mp hj).2.1).1
  intro q hq hd
  by_contra hne
  exact site_not_dvd hj hq hne (Int.natCast_dvd.mpr hd)

/-- Installing the full prefix cannot give a newly bought prime a positive
private count on the original covered interval. -/
theorem mem_original_of_oneRow_pos {x m p : ℕ} {a : ℤ} (hm : 0 < m)
    (hc : Sharp.Covered m a (x ^ 2)) (hrow : 0 < oneRow x (m * primorial x) a p) :
    p ∈ m.primeFactors := by
  rw [← card_sites] at hrow
  obtain ⟨j, hj⟩ := card_pos.mp (Nat.cast_pos.mp hrow)
  have hsub : m.primeFactors ⊆ (m * primorial x).primeFactors := by
    rw [primeFactors_mul_primorial hm]; exact subset_union_left
  have he := original_owners_of_mem_sites hm hc hsub hj
  exact (mem_filter.mp (eq_singleton_iff_unique_mem.mp he).1).1


end Erdos970.Research.FullPrefix27
