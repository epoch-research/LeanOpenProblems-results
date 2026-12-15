import Submission.CRTBoxes322
import Submission.SeedPrimes322

/-!
# Multi-prime congruence boxes

Combining `t` valuation layers independently at `s` distinct suitable primes
produces `t^s * (∏ p)^((k*t-1)*(k-1))` distinct roots in a single residue box.
-/

open Finset
open scoped BigOperators
open Unbounded322 (Parameters)

namespace Polylog322

/-- Independent layer parameters at a finite list of primes. -/
abbrev MultiParameters {s : ℕ} (p : Fin s → ℕ) (r t : ℕ) : Type :=
  (i : Fin s) → Parameters (p i) r t

/-- Exact number of combined layer parameters. -/
theorem multi_parameters_card {s : ℕ} (p : Fin s → ℕ) (r t : ℕ) :
    Fintype.card (MultiParameters p r t) =
      t ^ s * (∏ i, p i) ^ (((r + 2) * t - 1) * (r + 1)) := by
  classical
  unfold MultiParameters
  rw [Fintype.card_pi]
  simp only [Unbounded322.parameters_card, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow]

/-- Coordinatewise CRT yields the advertised number of distinct roots, as an
injective finite parametrization. The modulus is `(∏ p_i)^(k*t)`. -/
theorem multiprime_solution_box {s : ℕ} (p : Fin s → ℕ) (r t : ℕ)
    (σ : ∀ i, Seed (p i) r) (hp : Function.Injective p) :
    ∃ raw : MultiParameters p r t → Fin (r + 2) → ℕ,
      Function.Injective raw ∧
      (∀ a j, raw a j < (∏ i, p i) ^ ((r + 2) * t)) ∧
      (∀ a, (∏ i, p i) ^ ((r + 2) * t) ∣ ∑ j, (raw a j) ^ (r + 2)) := by
  classical
  let d : Fin s → ℕ := fun i ↦ p i ^ ((r + 2) * t)
  have hdpos (i : Fin s) : 0 < d i := pow_pos (σ i).prime.pos _
  have hdcop : Pairwise (Function.onFun Nat.Coprime d) := by
    intro i j hij
    have hne : p i ≠ p j := fun h ↦ hij (hp h)
    have hc : (p i).Coprime (p j) := (Nat.coprime_primes (σ i).prime (σ j).prime).mpr hne
    exact hc.pow _ _
  let localBox : ∀ i, Parameters (p i) r t → Fin (r + 2) → ℕ :=
    fun i ↦ allTuples (σ i)
  have hboxinj (i : Fin s) : Function.Injective (localBox i) := allTuples_injective (σ i)
  have hboxbound (i : Fin s) (a : Parameters (p i) r t) (j : Fin (r + 2)) :
      localBox i a j < d i := by
    rcases a with ⟨l, u⟩
    exact layerTuple_lt (σ i) l u j
  have hboxmod (i : Fin s) (a : Parameters (p i) r t) :
      d i ∣ ∑ j, (localBox i a j) ^ (r + 2) := by
    rcases a with ⟨l, u⟩
    exact layerTuple_sum_dvd (σ i) l u
  obtain ⟨raw, hinj, hbound, _, hmod⟩ :=
    combine_finite_boxes (r + 2) d hdpos hdcop localBox hboxinj hboxbound hboxmod
  refine ⟨raw, hinj, ?_, ?_⟩
  · simpa only [d, Finset.prod_pow] using hbound
  · simpa only [d, Finset.prod_pow] using hmod

/-- Number of solutions modulo `q`, represented in the box `[0,q)^k`. -/
def congruenceRootCount (k q : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin k → Fin q)).filter
    (fun a ↦ q ∣ ∑ j, (a j : ℕ) ^ k)).card

/-- The actual number of roots is at least the number of CRT parameters. -/
theorem multiprime_root_count {s : ℕ} (p : Fin s → ℕ) (r t : ℕ)
    (σ : ∀ i, Seed (p i) r) (hp : Function.Injective p) :
    t ^ s * (∏ i, p i) ^ (((r + 2) * t - 1) * (r + 1)) ≤
      congruenceRootCount (r + 2) ((∏ i, p i) ^ ((r + 2) * t)) := by
  classical
  let q := (∏ i, p i) ^ ((r + 2) * t)
  obtain ⟨raw, hinj, hbound, hmod⟩ := multiprime_solution_box p r t σ hp
  let g : MultiParameters p r t → Fin (r + 2) → Fin q := fun a j ↦
    ⟨raw a j, hbound a j⟩
  have hg : Function.Injective g := by
    intro a b h
    apply hinj
    funext j
    exact congrArg (fun v : Fin (r + 2) → Fin q ↦ (v j : ℕ)) h
  have hcard : Fintype.card (MultiParameters p r t) ≤ congruenceRootCount (r + 2) q := by
    change (Finset.univ : Finset (MultiParameters p r t)).card ≤ _
    unfold congruenceRootCount
    apply Finset.card_le_card_of_injOn g
    · intro a ha
      change g a ∈ (Finset.univ.filter (fun v : Fin (r + 2) → Fin q ↦
        q ∣ ∑ j, (v j : ℕ) ^ (r + 2)))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hmod a
    · exact hg.injOn
  simpa only [multi_parameters_card, q] using hcard

/-- Fraction-free form of the root-count bound:
`#roots ≥ t^s q^(k-1) / (∏p_i)^(k-1)` (for `t>0`). -/
theorem multiprime_root_count_scaled {s : ℕ} (p : Fin s → ℕ) (r t : ℕ)
    (σ : ∀ i, Seed (p i) r) (hp : Function.Injective p) (ht : 0 < t) :
    t ^ s * ((∏ i, p i) ^ ((r + 2) * t)) ^ (r + 1) ≤
      (∏ i, p i) ^ (r + 1) *
        congruenceRootCount (r + 2) ((∏ i, p i) ^ ((r + 2) * t)) := by
  let P := ∏ i, p i
  let E := ((r + 2) * t - 1) * (r + 1)
  have hkt : 0 < (r + 2) * t := Nat.mul_pos (by omega) ht
  have hpow : (P ^ ((r + 2) * t)) ^ (r + 1) = P ^ (r + 1) * P ^ E := by
    dsimp [E]
    rw [← pow_mul, ← pow_add]
    congr 1
    calc
      (r + 2) * t * (r + 1) = (((r + 2) * t - 1) + 1) * (r + 1) := by
        rw [Nat.sub_add_cancel hkt]
      _ = (r + 1) + ((r + 2) * t - 1) * (r + 1) := by ring
  have hcount : t ^ s * P ^ E ≤
      congruenceRootCount (r + 2) (P ^ ((r + 2) * t)) :=
    multiprime_root_count p r t σ hp
  change t ^ s * (P ^ ((r + 2) * t)) ^ (r + 1) ≤
    P ^ (r + 1) * congruenceRootCount (r + 2) (P ^ ((r + 2) * t))
  rw [hpow]
  calc
    t ^ s * (P ^ (r + 1) * P ^ E) = P ^ (r + 1) * (t ^ s * P ^ E) := by ring
    _ ≤ P ^ (r + 1) * congruenceRootCount (r + 2) (P ^ ((r + 2) * t)) :=
      Nat.mul_le_mul_left _ hcount

/-- A quantitative multi-prime pigeonhole bound. With `P = ∏ p_i` and
`q = P^(k*t)`, if `t^s` is at least `(k*2^k*P^(k-1)+1)*(B+1)`, then
some `n` in `[q, k*(2*q)^k]` has more than `B` positive representations. -/
theorem multiprime_pigeonhole_bound {s : ℕ} (p : Fin s → ℕ) (r t B : ℕ)
    (σ : ∀ i, Seed (p i) r) (hp : Function.Injective p) (htpos : 0 < t)
    (ht : ((r + 2) * 2 ^ (r + 2) * (∏ i, p i) ^ (r + 1) + 1) * (B + 1) ≤ t ^ s) :
    ∃ n, (∏ i, p i) ^ ((r + 2) * t) ≤ n ∧
      n ≤ (r + 2) * (2 * (∏ i, p i) ^ ((r + 2) * t)) ^ (r + 2) ∧
      B < Erdos322.representationCount (r + 2) n := by
  classical
  let D := ∏ i, p i
  let q := D ^ ((r + 2) * t)
  let P := D ^ (((r + 2) * t - 1) * (r + 1))
  let C := (r + 2) * 2 ^ (r + 2) * D ^ (r + 1)
  have hDpos : 0 < D := by
    dsimp [D]
    exact Finset.prod_pos (fun i _ ↦ (σ i).prime.pos)
  have hkt : 0 < (r + 2) * t := Nat.mul_pos (by omega) htpos
  have hqpow : q ^ (r + 1) = D ^ (r + 1) * P := by
    dsimp [q, P]
    rw [← pow_mul, ← pow_add]
    congr 1
    calc
      (r + 2) * t * (r + 1) = (((r + 2) * t - 1) + 1) * (r + 1) := by
        rw [Nat.sub_add_cancel hkt]
      _ = (r + 1) + ((r + 2) * t - 1) * (r + 1) := by ring
  have hD : (r + 2) * 2 ^ (r + 2) * q ^ (r + 1) = C * P := by
    rw [hqpow]
    dsimp [C]
    ring
  have hPpos : 0 < P := by dsimp [P]; exact pow_pos hDpos _
  have hbins : (r + 2) * 2 ^ (r + 2) * q ^ (r + 1) + 1 ≤ (C + 1) * P := by
    rw [hD]
    nlinarith
  have hlarge : ((r + 2) * 2 ^ (r + 2) * q ^ ((r + 2) - 1) + 1) * (B + 1) ≤
      Fintype.card (MultiParameters p r t) := by
    simp only [show r + 2 - 1 = r + 1 by omega]
    calc
      ((r + 2) * 2 ^ (r + 2) * q ^ (r + 1) + 1) * (B + 1) ≤
          ((C + 1) * P) * (B + 1) := Nat.mul_le_mul_right _ hbins
      _ = ((C + 1) * (B + 1)) * P := by ring
      _ ≤ t ^ s * P := Nat.mul_le_mul_right P ht
      _ = Fintype.card (MultiParameters p r t) := by rw [multi_parameters_card]
  have hqpos : 0 < q := by dsimp [q]; exact pow_pos hDpos _
  obtain ⟨raw, hinj, hbound, hmod⟩ := multiprime_solution_box p r t σ hp
  exact Unbounded322.box_pigeonhole (r + 2) q B (by omega) hqpos raw hinj hbound hmod hlarge


/-- Unconditional CRT root-count result: for every `k≥2` and every number
`s` of primes, one can choose distinct primes `p_i ∤ k` once and for all so
that the `t^s` root-count bound holds simultaneously for every `t>0`. -/
theorem exists_prime_root_family (k s : ℕ) (hk : 2 ≤ k) :
    ∃ p : Fin s → ℕ, Function.Injective p ∧
      (∀ i, (p i).Prime ∧ ¬ p i ∣ k) ∧
      ∀ t : ℕ, 0 < t →
        t ^ s * ((∏ i, p i) ^ (k * t)) ^ (k - 1) ≤
          (∏ i, p i) ^ (k - 1) *
            congruenceRootCount k ((∏ i, p i) ^ (k * t)) := by
  let r := k - 2
  have hkr : k = r + 2 := by dsimp [r]; omega
  obtain ⟨p, σ, hp⟩ := exists_seed_family r s
  refine ⟨p, hp, ?_, ?_⟩
  · intro i
    exact ⟨(σ i).prime, by simpa only [hkr] using (σ i).notdvd⟩
  · intro t ht
    simpa only [hkr, show r + 2 - 1 = r + 1 by omega] using
      multiprime_root_count_scaled p r t σ hp ht

end Polylog322
