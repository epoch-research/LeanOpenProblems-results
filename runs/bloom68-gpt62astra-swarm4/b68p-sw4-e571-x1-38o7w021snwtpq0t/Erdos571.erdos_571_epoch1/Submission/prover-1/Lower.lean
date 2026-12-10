import Submission.PowerEdges
import Submission.JetMany
import Submission.JetMoment
import Submission.FieldGrowth

/-!
# The lower bound for the extremal number of a power of a balanced pattern

A bad polynomial sample admits an exceptional configuration of tangent directions. The number
of these configurations is bounded by multivariate Hermite interpolation; a bad sample admits
many of them by a divided-difference bound for regular points. We choose a sample good for all
root values, edge colors and endpoint orderings simultaneously.
-/

open MvPolynomial Filter Asymptotics SimpleGraph

namespace Erdos571.Pattern

private theorem exists_good_of_count {X I : Type*} [Finite X] [Nonempty X] [Fintype I]
    (W : I → X → Type*) [∀ i x, Finite (W i x)] (B : I → X → Prop) {A M : ℕ}
    (hW : ∀ i, Nat.card (Σ x, W i x) ≤ Nat.card X * M)
    (hB : ∀ i x, B i x → A ≤ Nat.card (W i x)) (hm : Fintype.card I * M < A) :
    ∃ x, ∀ i, ¬ B i x := by
  classical
  let := Fintype.ofFinite X
  by_contra! he
  suffices Nat.card X * A ≤ Nat.card X * (Fintype.card I * M) by
    exact hm.not_ge (Nat.le_of_mul_le_mul_left this Nat.card_pos)
  calc
    _ = ∑ _x : X, A := by simp [Nat.card_eq_fintype_card]
    _ ≤ ∑ x : X, ∑ i : I, Nat.card (W i x) := Finset.sum_le_sum fun x _ => by
      obtain ⟨i, hi⟩ := he x
      exact (hB i x hi).trans (Finset.single_le_sum (f := fun i => Nat.card (W i x))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    _ = ∑ i : I, Nat.card (Σ x, W i x) := by simp_rw [Nat.card_sigma]; rw [Finset.sum_comm]
    _ ≤ ∑ _i : I, Nat.card X * M := Finset.sum_le_sum fun i _ => hW i
    _ = _ := by simp; ac_rfl

variable {R U E : Type*} [Fintype R] [Fintype U] [Nonempty U] [Fintype E]

private theorem counting_gap {q A C l : ℕ} (hq : 2 ≤ q)
    (hC : 2^(l+1) * A * C < q) :
    A * q^l * C < (q-1)^(l+1) := by
  apply Nat.lt_of_mul_lt_mul_left (a := 2^(l+1))
  calc
    2 ^ (l+1) * (A * q^l * C) = (2^(l+1) * A * C) * q^l := by ac_rfl
    _ < q * q^l := Nat.mul_lt_mul_of_pos_right hC (pow_pos (by omega) _)
    _ = q^(l+1) := by rw [pow_succ, mul_comm]
    _ ≤ (2 * (q-1))^(l+1) := Nat.pow_le_pow_left (by omega) _
    _ = _ := mul_pow ..

/-- We may choose one family of polynomials avoiding all bad root configurations and
all levels, simultaneously for finitely many balanced oriented patterns. -/
theorem exists_good_polys_family {I K : Type*} [Fintype I] [Field K] [Fintype K]
    (Ts : I → Pattern R U E) (hb : ∀ i, (Ts i).Balanced)
    (hd : ∀ i, (Ts i).Distinct) (hf : ∀ i, (Ts i).HasInternalEnd) :
    let a := Fintype.card U
    let b := Fintype.card E
    let l := b * Fintype.card R + a
    let k := l + 1
    let D := 2 * k * b + 1
    let B := (1 + a * b * D) ^ (a * b)
    2 ^ k * Fintype.card I * 2 ^ (k*a) < Fintype.card K →
    ∃ P : U → restrictTotalDegree (Bool × E) K D,
      ∀ (i : I) (r : R → E → K) (v : U → K), ¬ (Ts i).Bad (B+k) D r P v := by
  classical
  dsimp only
  let a := Fintype.card U
  let b := Fintype.card E
  let l := b * Fintype.card R + a
  let k := l + 1
  let D := 2 * k * b + 1
  let B := (1 + a * b * D) ^ (a * b)
  let C := 2 ^ (k*a)
  let q := Fintype.card K
  change 2 ^ k * Fintype.card I * C < q → ∃ P, ∀ i r v, ¬ (Ts i).Bad (B+k) D r P v
  intro hq
  let J := I × (R → E → K) × (U → K)
  let X := U → restrictTotalDegree (Bool × E) K D
  let W (j : J) (P : X) := (Ts j.1).JetWitness k D j.2.1 P j.2.2
  let bad (j : J) (P : X) := (Ts j.1).Bad (B+k) D j.2.1 P j.2.2
  have hw (j:J) : Nat.card (Σ P : X, W j P) ≤ Nat.card X * C :=
    (Ts j.1).card_sigma_jetWitness_le (hb _) (hd _) (hf _) k D le_rfl _ _
  have hm (j:J) (P:X) (h:bad j P) : (q-1)^k ≤ Nat.card (W j P) :=
    (Ts j.1).pow_le_card_jetWitness_of_bad k D _ _ _ h
  have hcard : Fintype.card J = Fintype.card I * q ^ l := by
    simp only [J, Fintype.card_prod, Fintype.card_fun, ← pow_mul, ← pow_add, l, q, b, a]
  obtain ⟨P, hP⟩ := exists_good_of_count W bad hw hm (by
    rw [hcard]
    exact counting_gap (Fintype.one_lt_card : 2 ≤ Fintype.card K) hq)
  exact ⟨P, fun i r v => hP (i,r,v)⟩

omit [Fintype R] [Fintype U] [Nonempty U] [Fintype E] in
private theorem flip_incident (T : Pattern R U E) (o S e) :
    (T.flip o).Incident S e ↔ T.Incident S e := by
  classical
  cases he : o e <;> simp [Incident, flip, he, Bool.exists_bool, or_comm]

omit [Fintype R] [Nonempty U] in
private theorem flip_balanced (T : Pattern R U E) (h : T.Balanced) (o) :
    (T.flip o).Balanced := by
  intro S
  simpa only [flip_incident] using h S

omit [Fintype R] [Fintype U] [Nonempty U] [Fintype E] in
private theorem flip_hasInternalEnd (T : Pattern R U E) (h : T.HasInternalEnd) (o) :
    (T.flip o).HasInternalEnd := by
  intro e
  cases he : o e <;> simpa [flip, he, Bool.exists_bool, or_comm] using h e

/-- A blow-up of any balanced rooted pattern has at least the predicted extremal exponent
for all sufficiently large primes, with a single forbidden graph independent of the prime. -/
theorem exists_prime_lower_power (T : Pattern R U E) (hbal : T.Balanced)
    (hse : T.SimpleEdges) (hfree : T.HasInternalEnd) (hl : T.NoLoops) :
    ∃ t > 0, ∃ Q : ℕ, ∀ q ≥ Q, q.Prime → (q ^ Fintype.card E).choose 2 ≤
      q ^ Fintype.card U * extremalNumber (q ^ Fintype.card E) (T.power t) := by
  classical
  let a := Fintype.card U
  let b := Fintype.card E
  let k := b * Fintype.card R + a + 1
  let D := 2*k*b + 1
  let B := (1 + a*b*D) ^ (a*b)
  let Tn := 2 ^ b * (B+k)
  refine ⟨Tn, by dsimp [Tn,B]; positivity, 2^k * Fintype.card (E→Bool) * 2^(k*a)+1, ?_⟩
  intro q hq hp
  let : Fact q.Prime := ⟨hp⟩
  have hK : 2^k * Fintype.card (E→Bool) * 2^(k*a) < Fintype.card (ZMod q) := by
    rw [ZMod.card]; omega
  obtain ⟨P,hP⟩ := exists_good_polys_family (K := ZMod q) (T.flip ·) (flip_balanced T hbal)
    hse (flip_hasInternalEnd T hfree) hK
  simpa only [ZMod.card] using T.choose_two_le_mul_extremalNumber_power (B+k) D P hl hP

/-- The lower half of the rational exponent estimate for powers of balanced rooted graphs. -/
theorem exists_power_bigO_lower (T : Pattern R U E) (hbal : T.Balanced)
    (hse : T.SimpleEdges) (hfree : T.HasInternalEnd) (hl : T.NoLoops)
    (hno : ∀ t > 0, ∀ v, ¬ (T.power t).IsIsolated v) (hab : Fintype.card U ≤ Fintype.card E) :
    ∃ t > 0, (fun n : ℕ => (n : ℝ) ^ (2 - (Fintype.card U : ℝ) / (Fintype.card E : ℝ)))
      =O[atTop] (fun n : ℕ => (extremalNumber n (T.power t) : ℝ)) := by
  obtain ⟨t,ht,hp⟩ := T.exists_prime_lower_power hbal hse hfree hl
  refine ⟨t, ht, isBigO_extremalNumber_of_prime_powers ?_ Fintype.card_pos hab hp⟩
  intro v
  by_contra! hall
  exact hno t ht v hall

end Erdos571.Pattern
