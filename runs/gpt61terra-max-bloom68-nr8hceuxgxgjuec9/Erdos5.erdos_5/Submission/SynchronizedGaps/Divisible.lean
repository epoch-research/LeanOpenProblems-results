import Submission.SynchronizedGaps.Syndetic

/-!
# Divisibility-constrained synchronized recurrence

For any fixed positive `q`, synchronized raw gaps divisible by `q` have
bounded holes.  The bound can depend on the scale functions and on `q`.
-/

open Finset Filter Set
open scoped Topology
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

namespace SynchronizedGaps

open GPY.SelbergBridge

/-- The synchronizing finite-difference construction with any additional
fixed divisibility factor. -/
theorem sync_scaled_global_mul {r : ℕ} (f : Fin r → ℕ → ℕ)
    (hf : ∀ s, Tendsto (f s) atTop atTop) (q : ℕ) (hq : 0 < q) :
    ∀ T : Finset ℕ, T.card = tupleSize r →
      ∃ x ∈ T, ∃ y ∈ T, x < y ∧
        SyncGap f (((tupleSize r).factorial * q) * (y - x)) := by
  classical
  intro T hT
  let k := tupleSize r
  let e : Fin k ↪o ℕ := T.orderEmbOfFin hT
  let Q := k.factorial * q
  let a : Fin k → ℕ := fun i => Q * e i
  have hQ : 0 < Q := Nat.mul_pos (Nat.factorial_pos k) hq
  have ha : StrictMono a := by
    intro i j hij
    exact Nat.mul_lt_mul_of_pos_left (e.strictMono hij) hQ
  have hcard : (Finset.univ.image a).card = k := by
    rw [Finset.card_image_of_injective _ ha.injective]
    simp
  have hadm : Admissible (Finset.univ.image a) := by
    apply Maynard.Admissible.factorial_multiples_admissible k _ hcard
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    dsimp [a, Q]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hm : budget 395 r ≤ k := budget_le_tupleSize r
  obtain ⟨i, j, hij, hocc⟩ := exists_fixed_pair_simultaneous a ha hadm hm f hf
  have hg := pair_to_sync_gap a ha f hf i j hij hocc
  have hdiff : a j - a i = Q * (e j - e i) := by
    dsimp [a]
    rw [Nat.mul_sub_left_distrib]
  rw [hdiff] at hg
  exact ⟨e i, Finset.orderEmbOfFin_mem T hT i,
    e j, Finset.orderEmbOfFin_mem T hT j, e.strictMono hij, hg⟩

/-- For every fixed positive `q`, synchronized gaps divisible by `q` have
bounded holes in the raw gap values. -/
theorem synchronized_divisible_raw_gaps_syndetic {r : ℕ}
    (f : Fin r → ℕ → ℕ) (hf : ∀ s, Tendsto (f s) atTop atTop)
    (q : ℕ) (hq : 0 < q) :
    ∃ B : ℕ, 0 < B ∧ ∀ R : ℕ, ∃ d : ℕ,
      R ≤ d ∧ d ≤ R + B ∧ q ∣ d ∧ SyncGap f d := by
  classical
  let k := tupleSize r
  let Q := k.factorial * q
  have hQ : 0 < Q := Nat.mul_pos (Nat.factorial_pos k) hq
  let S : Set ℕ := {v | SyncGap f (Q * v)}
  have hglobal : ∀ T : Finset ℕ, T.card = k →
      ∃ x ∈ T, ∃ y ∈ T, x < y ∧ y - x ∈ S := by
    intro T hT
    simpa only [S, Set.mem_ofPred_eq, Q, k] using sync_scaled_global_mul f hf q hq T hT
  obtain ⟨B₀, hB₀, hs⟩ := Maynard.DifferenceSyndetic.nat_syndetic_of_finite_pair_property
    (S := S) (k := k) (tupleSize_ge_two r) hglobal
  let B := Q * (B₀ + 1)
  refine ⟨B, Nat.mul_pos hQ (by omega), ?_⟩
  intro R
  let R₀ := R / Q + 1
  obtain ⟨v, hvlo, hvhi, hv⟩ := hs R₀
  have hmod : R % Q < Q := Nat.mod_lt R hQ
  have hdiv : R % Q + Q * (R / Q) = R := Nat.mod_add_div R Q
  have hlo : R ≤ Q * R₀ := by dsimp [R₀]; rw [Nat.mul_add, Nat.mul_one]; omega
  have hhi : Q * R₀ ≤ R + Q := by dsimp [R₀]; rw [Nat.mul_add, Nat.mul_one]; omega
  have hqlo : Q * R₀ ≤ Q * v := Nat.mul_le_mul_left Q hvlo
  have hqhi : Q * v ≤ Q * (R₀ + B₀) := Nat.mul_le_mul_left Q hvhi
  have hqhi' : Q * v ≤ R + B := by
    dsimp [B]
    rw [Nat.mul_add, Nat.mul_one]
    rw [Nat.mul_add] at hqhi
    omega
  have hdivq : q ∣ Q * v := by
    dsimp [Q]
    exact dvd_mul_of_dvd_left (dvd_mul_left q k.factorial) v
  exact ⟨Q * v, hlo.trans hqlo, hqhi', hdivq, hv⟩

#print axioms sync_scaled_global_mul
#print axioms synchronized_divisible_raw_gaps_syndetic

end SynchronizedGaps
