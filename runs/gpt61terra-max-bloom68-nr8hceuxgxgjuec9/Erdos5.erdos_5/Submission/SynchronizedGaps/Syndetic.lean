import Submission.SynchronizedGaps.FixedScales
import Submission.Maynard.DifferenceSyndetic
import Submission.Maynard.Admissible

/-!
# Syndetic raw gaps with simultaneous occurrences at arbitrary scales

For a fixed finite family of functions tending to infinity, a syndetic set
of positive raw gap values occurs at every scale in the family along a
common unbounded parameter sequence.  The width and gap values depend on
the family.  This does not locate an occurrence at `log p ~ d/C` when
`d` varies; it does not prove the normalized-gap conjecture.
-/

open Finset Filter Set
open scoped Topology

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

namespace SynchronizedGaps

open GPY.SelbergBridge

/-- A genuine consecutive-prime occurrence of raw gap `d` with its first
prime in `(X,3X]`. -/
def GapAt (X d : ℕ) : Prop :=
  ∃ p : ℕ, X < p ∧ p ≤ 3 * X ∧ p.Prime ∧ (p + d).Prime ∧
    ∀ q : ℕ, p < q → q < p + d → ¬ q.Prime

/-- The same positive raw gap is realized at all scales on a cofinal set of
common parameter values. -/
def SyncGap {r : ℕ} (f : Fin r → ℕ → ℕ) (d : ℕ) : Prop :=
  0 < d ∧ ∃ᶠ t : ℕ in atTop, ∀ s : Fin r, GapAt (f s t) d

/-- Turning synchronized fixed-tuple endpoints into actual gap values. -/
theorem pair_to_sync_gap {m r : ℕ} (a : Fin m → ℕ)
    (ha : StrictMono a) (f : Fin r → ℕ → ℕ)
    (hf : ∀ s, Tendsto (f s) atTop atTop) (i j : Fin m) (hij : i < j)
    (hocc : ∃ᶠ t : ℕ in atTop, ∀ s : Fin r, PairAt a (f s t) i j) :
    SyncGap f (a j - a i) := by
  have haij : a i < a j := ha hij
  have hdiff : 0 < a j - a i := Nat.sub_pos_of_lt haij
  have hlarge : ∀ᶠ t : ℕ in atTop, ∀ s : Fin r, a i ≤ f s t := by
    apply Filter.eventually_all.mpr
    intro s
    exact (hf s).eventually_ge_atTop (a i)
  refine ⟨hdiff, ?_⟩
  apply (hocc.and_eventually hlarge).mono
  intro t ht s
  obtain ⟨n, hn, hpi, hpj, hvoid⟩ := ht.1 s
  have hn' := Finset.mem_Ioc.mp hn
  have hbound := ht.2 s
  have hend : n + a i + (a j - a i) = n + a j := by omega
  refine ⟨n + a i, by omega, by omega, hpi, ?_, ?_⟩
  · simpa only [hend] using hpj
  · intro q hq1 hq2
    apply hvoid q hq1
    simpa only [hend] using hq2

/-- The tuple size used below is at least two and bounds the iterated Ramsey
number. -/
def tupleSize (r : ℕ) : ℕ := max 395 (budget 395 r)

theorem tupleSize_ge_two (r : ℕ) : 2 ≤ tupleSize r := by
  dsimp [tupleSize]
  omega

theorem budget_le_tupleSize (r : ℕ) : budget 395 r ≤ tupleSize r :=
  le_max_right _ _

/-- Use factorial scaling on a finite set of `tupleSize r` integer positions.
The tuple theorem and Ramsey give a synchronized gap among their differences. -/
theorem sync_scaled_global {r : ℕ} (f : Fin r → ℕ → ℕ)
    (hf : ∀ s, Tendsto (f s) atTop atTop) :
    ∀ T : Finset ℕ, T.card = tupleSize r →
      ∃ x ∈ T, ∃ y ∈ T, x < y ∧ SyncGap f ((tupleSize r).factorial * (y - x)) := by
  classical
  intro T hT
  let k := tupleSize r
  let e : Fin k ↪o ℕ := T.orderEmbOfFin hT
  let a : Fin k → ℕ := fun i => k.factorial * e i
  have hkpos : 0 < k.factorial := Nat.factorial_pos k
  have ha : StrictMono a := by
    intro i j hij
    exact Nat.mul_lt_mul_of_pos_left (e.strictMono hij) hkpos
  have hcard : (Finset.univ.image a).card = k := by
    rw [Finset.card_image_of_injective _ ha.injective]
    simp
  have hadm : Admissible (Finset.univ.image a) := by
    apply Maynard.Admissible.factorial_multiples_admissible k _ hcard
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact dvd_mul_right _ _
  have hm : budget 395 r ≤ k := budget_le_tupleSize r
  obtain ⟨i, j, hij, hocc⟩ := exists_fixed_pair_simultaneous a ha hadm hm f hf
  have hg := pair_to_sync_gap a ha f hf i j hij hocc
  have hdiff : a j - a i = k.factorial * (e j - e i) := by
    dsimp [a]
    rw [Nat.mul_sub_left_distrib]
  rw [hdiff] at hg
  exact ⟨e i, Finset.orderEmbOfFin_mem T hT i,
    e j, Finset.orderEmbOfFin_mem T hT j, e.strictMono hij, hg⟩

/-- **Unconditional syndetic simultaneous raw gaps.** The scale functions,
and therefore their recurrence thresholds and the hole bound, may depend on
`f`. No lower density of parameters is asserted. -/
theorem synchronized_raw_gaps_syndetic {r : ℕ} (f : Fin r → ℕ → ℕ)
    (hf : ∀ s, Tendsto (f s) atTop atTop) :
    ∃ B : ℕ, 0 < B ∧ ∀ R : ℕ, ∃ d : ℕ,
      R ≤ d ∧ d ≤ R + B ∧ SyncGap f d := by
  classical
  let k := tupleSize r
  let Q := k.factorial
  have hQ : 0 < Q := Nat.factorial_pos k
  let S : Set ℕ := {v | SyncGap f (Q * v)}
  have hglobal : ∀ T : Finset ℕ, T.card = k →
      ∃ x ∈ T, ∃ y ∈ T, x < y ∧ y - x ∈ S := by
    intro T hT
    simpa only [S, Set.mem_ofPred_eq, Q, k] using sync_scaled_global f hf T hT
  obtain ⟨B₀, hB₀, hs⟩ := Maynard.DifferenceSyndetic.nat_syndetic_of_finite_pair_property
    (S := S) (k := k) (tupleSize_ge_two r) hglobal
  let B := Q * (B₀ + 1)
  have hB : 0 < B := Nat.mul_pos hQ (by omega)
  refine ⟨B, hB, ?_⟩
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
  exact ⟨Q * v, hlo.trans hqlo, hqhi', hv⟩

#print axioms pair_to_sync_gap
#print axioms sync_scaled_global
#print axioms synchronized_raw_gaps_syndetic

end SynchronizedGaps
