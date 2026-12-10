import Submission.Submodular
import Submission.Progression
import Submission.Counting
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# A finite large-Carmichael-function tail bound

The proof separates numbers with a prime divisor larger than `P`, then applies
submodular divisor selection to the remainder. The prime contribution telescopes
to `X / P`. The general divisor progression contributes one endpoint for each
possible divisor; this is the `B` term and is not discarded.

All counting predicates are the existing `IsCarmichael` predicate. No counting
asymptotic or assertion about the remaining small-lambda class is made here.
-/

namespace CarmichaelLambdaTail

open CarmichaelProgression
open scoped BigOperators

/-- The finite large-lambda tail at an inclusive natural cutoff. -/
noncomputable def tail (X : ℕ) (Y : ℝ) : Finset ℕ := by
  classical
  exact (counted X).filter (fun n => Y < (ArithmeticFunction.carmichael n : ℝ))

@[simp] theorem mem_tail {n X : ℕ} {Y : ℝ} :
    n ∈ tail X Y ↔ n ≤ X ∧ IsCarmichael n ∧
      Y < (ArithmeticFunction.carmichael n : ℝ) := by
  classical
  simp [tail, and_assoc]

theorem tail_subset_counted (X : ℕ) (Y : ℝ) : tail X Y ⊆ counted X := by
  classical
  exact Finset.filter_subset _ _

/-- The integer reciprocal tail telescopes, including when its upper endpoint
is below the lower endpoint. The predecessor in the denominator is natural. -/
theorem sum_reciprocal_mul_pred_le (X : ℕ) {P : ℕ} (hP : 1 ≤ P) :
    (∑ p ∈ Finset.Ioc P X, (1 : ℝ) / (p * (p - 1) : ℕ)) ≤ 1 / (P : ℝ) := by
  have hexact : ∀ X : ℕ, P ≤ X →
      (∑ p ∈ Finset.Ioc P X, (1 : ℝ) / (p * (p - 1) : ℕ)) =
        1 / (P : ℝ) - 1 / (X : ℝ) := by
    intro X hPX
    induction X, hPX using Nat.le_induction with
    | base => simp
    | succ X hPX ih =>
      rw [Finset.sum_Ioc_succ_top hPX, ih]
      have hX : (X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hXs : (X : ℝ) + 1 ≠ 0 := by positivity
      simp only [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp
      ring
  by_cases hPX : P ≤ X
  · rw [hexact X hPX]
    exact sub_le_self _ (by positivity)
  · have he : Finset.Ioc P X = ∅ := Finset.Ioc_eq_empty_of_le (by omega)
    simp only [he, Finset.sum_empty]
    positivity

/-- A finite family covered by prime divisors larger than `P` contributes at
most `X/P`. The union bound is over primes at most `X`, then enlarged to integers. -/
theorem card_le_div_of_large_prime_cover {X P : ℕ} {S : Finset ℕ}
    (hS : S ⊆ counted X) (hP : 1 ≤ P)
    (hcover : ∀ n ∈ S, ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ P < p) :
    (S.card : ℝ) ≤ (X : ℝ) / P := by
  classical
  let Q := (Finset.Ioc P X).filter Nat.Prime
  have hQ : Q ⊆ Finset.Ioc P X := Finset.filter_subset _ _
  have hcover' : ∀ n ∈ S, ∃ p ∈ Q, p ∣ n := by
    intro n hn
    obtain ⟨p, hp, hpn, hPp⟩ := hcover n hn
    have hn' := mem_counted.mp (hS hn)
    have hpos : 0 < n := lt_trans Nat.zero_lt_one (CarmichaelCertificates.gt_one hn'.2)
    exact ⟨p, Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨hPp, (Nat.le_of_dvd hpos hpn).trans hn'.1⟩, hp⟩, hpn⟩
  calc
    (S.card : ℝ) ≤ ∑ p ∈ Q, ((multiples X p).card : ℝ) := by
      exact_mod_cast card_le_sum_multiples_of_cover hS hcover'
    _ ≤ ∑ p ∈ Q, (X : ℝ) / (p * (p - 1) : ℕ) :=
      Finset.sum_le_sum (fun p hp =>
        card_multiples_prime_le_real X (Finset.mem_filter.mp hp).2)
    _ = (X : ℝ) * ∑ p ∈ Q, (1 : ℝ) / (p * (p - 1) : ℕ) := by
      rw [Finset.mul_sum]
      simp only [mul_one_div]
    _ ≤ (X : ℝ) * ∑ p ∈ Finset.Ioc P X, (1 : ℝ) / (p * (p - 1) : ℕ) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hQ (fun _ _ _ => by positivity))
        (Nat.cast_nonneg X)
    _ ≤ (X : ℝ) * (1 / (P : ℝ)) :=
      mul_le_mul_of_nonneg_left (sum_reciprocal_mul_pred_le X hP) (Nat.cast_nonneg X)
    _ = (X : ℝ) / P := by rw [mul_one_div]

/-- A cover by positive divisors at most `B`, each with lambda at least `Y`,
has at most `B` progression endpoints and the displayed harmonic contribution. -/
theorem card_le_of_bounded_divisor_cover {X B : ℕ} {S : Finset ℕ} {Y : ℝ}
    (hS : S ⊆ counted X) (hY : 0 < Y)
    (hcover : ∀ n ∈ S, ∃ d : ℕ, 1 ≤ d ∧ d ≤ B ∧ d ∣ n ∧
      Y ≤ (ArithmeticFunction.carmichael d : ℝ)) :
    (S.card : ℝ) ≤ (B : ℝ) + (X : ℝ) / Y *
      ∑ d ∈ Finset.Icc 1 B, (1 : ℝ) / d := by
  classical
  let D := (Finset.Icc 1 B).filter (fun d => Y ≤ (ArithmeticFunction.carmichael d : ℝ))
  have hsub : D ⊆ Finset.Icc 1 B := Finset.filter_subset _ _
  have hD : ∀ d ∈ D, 0 < d := fun d hd => (Finset.mem_Icc.mp (hsub hd)).1
  have hLambda : ∀ d ∈ D, Y ≤ (ArithmeticFunction.carmichael d : ℝ) :=
    fun d hd => (Finset.mem_filter.mp hd).2
  have hcover' : ∀ n ∈ S, ∃ d ∈ D, d ∣ n := by
    intro n hn
    obtain ⟨d, hd1, hdB, hdn, hdY⟩ := hcover n hn
    exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hdB⟩, hdY⟩, hdn⟩
  have hcard : D.card ≤ B := by
    simpa only [Nat.card_Icc, Nat.add_sub_cancel_right] using Finset.card_le_card hsub
  have hsum : (∑ d ∈ D, (1 : ℝ) / d) ≤ ∑ d ∈ Finset.Icc 1 B, (1 : ℝ) / d :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  exact (card_le_weighted_sum_of_cover hS hcover' hD hY hLambda).trans
    (add_le_add (Nat.cast_le.mpr hcard)
      (mul_le_mul_of_nonneg_left hsum (div_nonneg (Nat.cast_nonneg X) hY.le)))

/-- The finite tail bound with an arbitrary integer divisor cutoff `B` at least
`floor(X^t P)`. No positivity assumption on `X` is necessary. -/
theorem card_tail_le_of_floor_le {X P B : ℕ} {t Y : ℝ}
    (hP : 1 ≤ P) (ht : 0 < t) (ht1 : t ≤ 1) (hY : 0 < Y)
    (hB : ⌊(X : ℝ) ^ t * P⌋₊ ≤ B) :
    ((tail X Y).card : ℝ) ≤ (X : ℝ) / P + B + (X : ℝ) / Y ^ t *
      ∑ d ∈ Finset.Icc 1 B, (1 : ℝ) / d := by
  classical
  let large : ℕ → Prop := fun n => ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ P < p
  let R := (tail X Y).filter large
  let S := (tail X Y).filter (fun n => ¬ large n)
  have hRsub : R ⊆ counted X := (Finset.filter_subset _ _).trans (tail_subset_counted X Y)
  have hSsub : S ⊆ counted X := (Finset.filter_subset _ _).trans (tail_subset_counted X Y)
  have hR : (R.card : ℝ) ≤ (X : ℝ) / P :=
    card_le_div_of_large_prime_cover hRsub hP (fun _ hn => (Finset.mem_filter.mp hn).2)
  have hS : (S.card : ℝ) ≤ (B : ℝ) + (X : ℝ) / Y ^ t *
      ∑ d ∈ Finset.Icc 1 B, (1 : ℝ) / d := by
    apply card_le_of_bounded_divisor_cover hSsub (Real.rpow_pos_of_pos hY t)
    intro n hn
    obtain ⟨hnT, hnsmall⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnX, hnC, hnY⟩ := mem_tail.mp hnT
    have hn1 := CarmichaelCertificates.gt_one hnC
    have hprime : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ P := by
      intro p hp hpn
      by_contra h
      exact hnsmall ⟨p, hp, hpn, lt_of_not_ge h⟩
    obtain ⟨d, hdn, _, hdhi, hdLambda⟩ :=
      SubmodularSelection.exists_divisor_carmichael_ge_rpow_of_prime_bound
        ((CarmichaelCertificates.iff_korselt n).mp hnC).2.2.1 hn1 hprime ht ht1
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
    have hdB : d ≤ B := by
      apply (Nat.le_floor ?_).trans hB
      exact hdhi.le.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (Nat.cast_nonneg n) (Nat.cast_le.mpr hnX) ht.le)
        (Nat.cast_nonneg P))
    exact ⟨d, hdpos, hdB, hdn,
      (Real.rpow_le_rpow hY.le hnY.le ht.le).trans hdLambda⟩
  have hsplit : R.card + S.card = (tail X Y).card :=
    Finset.card_filter_add_card_filter_not large
  calc
    ((tail X Y).card : ℝ) = (R.card : ℝ) + (S.card : ℝ) := by exact_mod_cast hsplit.symm
    _ ≤ (X : ℝ) / P + ((B : ℝ) + (X : ℝ) / Y ^ t *
        ∑ d ∈ Finset.Icc 1 B, (1 : ℝ) / d) := add_le_add hR hS
    _ = _ := by ring

/-- The requested exact floor-cutoff inequality, including the progression
endpoint term. The exponent endpoint `t = 1` is allowed. -/
theorem card_tail_le {X P : ℕ} {t Y : ℝ}
    (hP : 1 ≤ P) (ht : 0 < t) (ht1 : t ≤ 1) (hY : 0 < Y) :
    ((tail X Y).card : ℝ) ≤ (X : ℝ) / P + ⌊(X : ℝ) ^ t * P⌋₊ +
      (X : ℝ) / Y ^ t *
        ∑ d ∈ Finset.Icc 1 ⌊(X : ℝ) ^ t * P⌋₊, (1 : ℝ) / d :=
  card_tail_le_of_floor_le hP ht ht1 hY le_rfl

/-- A convenient cutoff variant that only asks for the real inequality
`X^t P ≤ B`. -/
theorem card_tail_le_of_le {X P B : ℕ} {t Y : ℝ}
    (hP : 1 ≤ P) (ht : 0 < t) (ht1 : t ≤ 1) (hY : 0 < Y)
    (hB : (X : ℝ) ^ t * P ≤ B) :
    ((tail X Y).card : ℝ) ≤ (X : ℝ) / P + B + (X : ℝ) / Y ^ t *
      ∑ d ∈ Finset.Icc 1 B, (1 : ℝ) / d := by
  apply card_tail_le_of_floor_le hP ht ht1 hY
  exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ (X : ℝ) ^ t * P)).trans hB

/-- The large-lambda subset of the existing real-cutoff counting set. -/
def realTail (x Y : ℝ) : Set ℕ :=
  {n ∈ CarmichaelCounting.counted x | Y < (ArithmeticFunction.carmichael n : ℝ)}

@[simp] theorem mem_realTail {n : ℕ} {x Y : ℝ} :
    n ∈ realTail x Y ↔ IsCarmichael n ∧ (n : ℝ) ≤ x ∧
      Y < (ArithmeticFunction.carmichael n : ℝ) := by
  simp only [realTail, CarmichaelCounting.counted, Set.mem_ofPred_eq, and_assoc]

theorem finite_realTail (x Y : ℝ) : (realTail x Y).Finite :=
  (CarmichaelCounting.finite_counted x).subset (fun _ hn => hn.1)

/-- Exact set-level connection with the original counting predicate, not just
an upper bound. -/
theorem tail_floor_coe {x : ℝ} (hx : 0 ≤ x) (Y : ℝ) :
    (tail ⌊x⌋₊ Y : Set ℕ) = realTail x Y := by
  ext n
  simp only [Finset.mem_coe, mem_tail, mem_realTail, Nat.le_floor_iff hx]
  tauto

/-- Exact cardinality connection for every nonnegative real cutoff. -/
theorem card_tail_floor_eq_ncard {x : ℝ} (hx : 0 ≤ x) (Y : ℝ) :
    (tail ⌊x⌋₊ Y).card = (realTail x Y).ncard := by
  rw [← tail_floor_coe hx Y, Set.ncard_coe_finset]

/-- Natural cutoffs are a special case of the same real-cutoff count. -/
theorem card_tail_eq_ncard (X : ℕ) (Y : ℝ) :
    (tail X Y).card = (realTail (X : ℝ) Y).ncard := by
  simpa only [Nat.floor_natCast] using card_tail_floor_eq_ncard (Nat.cast_nonneg X) Y

/-- The tail cardinality is bounded by the existing Carmichael counting function. -/
theorem ncard_realTail_le_count (x Y : ℝ) :
    ((realTail x Y).ncard : ℝ) ≤ CarmichaelCounting.count x := by
  apply Nat.cast_le.mpr
  exact Set.ncard_le_ncard (fun _ hn => hn.1) (CarmichaelCounting.finite_counted x)

/-- Real-cutoff finite inequality, with any integer cutoff at least `floor(x^t P)`.
Passing from `floor x` to `x` loses no endpoint in the counted set. -/
theorem ncard_realTail_le_of_floor_le {x t Y : ℝ} {P B : ℕ}
    (hx : 0 ≤ x) (hP : 1 ≤ P) (ht : 0 < t) (ht1 : t ≤ 1) (hY : 0 < Y)
    (hB : ⌊x ^ t * P⌋₊ ≤ B) :
    ((realTail x Y).ncard : ℝ) ≤ x / P + B + x / Y ^ t *
      ∑ d ∈ Finset.Icc 1 B, (1 : ℝ) / d := by
  have hfloor : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  have hB' : ⌊(⌊x⌋₊ : ℝ) ^ t * P⌋₊ ≤ B :=
    (Nat.floor_mono (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hfloor ht.le) (Nat.cast_nonneg P))).trans hB
  have h := card_tail_le_of_floor_le hP ht ht1 hY hB'
  rw [card_tail_floor_eq_ncard hx Y] at h
  exact h.trans (add_le_add
    (add_le_add (div_le_div_of_nonneg_right hfloor (Nat.cast_nonneg P)) le_rfl)
    (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hfloor (Real.rpow_nonneg hY.le t))
      (Finset.sum_nonneg (fun _ _ => by positivity))))

/-- The exact floor-cutoff finite tail inequality for a nonnegative real `x`. -/
theorem ncard_realTail_le {x t Y : ℝ} {P : ℕ}
    (hx : 0 ≤ x) (hP : 1 ≤ P) (ht : 0 < t) (ht1 : t ≤ 1) (hY : 0 < Y) :
    ((realTail x Y).ncard : ℝ) ≤ x / P + ⌊x ^ t * P⌋₊ + x / Y ^ t *
      ∑ d ∈ Finset.Icc 1 ⌊x ^ t * P⌋₊, (1 : ℝ) / d :=
  ncard_realTail_le_of_floor_le hx hP ht ht1 hY le_rfl

/-- Mathlib's harmonic-number bound, in the finite sum notation used above.
It is also valid at `B = 0`, where the sum is empty and `log 0 = 0`. -/
theorem sum_one_div_le_one_add_log (B : ℕ) :
    (∑ d ∈ Finset.Icc 1 B, (1 : ℝ) / d) ≤ 1 + Real.log B := by
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
    using harmonic_le_one_add_log B

/-- Logarithmic form of the finite bound, still retaining the endpoint `B`. -/
theorem ncard_realTail_le_log {x t Y : ℝ} {P B : ℕ}
    (hx : 0 ≤ x) (hP : 1 ≤ P) (ht : 0 < t) (ht1 : t ≤ 1) (hY : 0 < Y)
    (hB : ⌊x ^ t * P⌋₊ ≤ B) :
    ((realTail x Y).ncard : ℝ) ≤ x / P + B + x / Y ^ t * (1 + Real.log B) :=
  (ncard_realTail_le_of_floor_le hx hP ht ht1 hY hB).trans
    (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (sum_one_div_le_one_add_log B)
        (div_nonneg hx (Real.rpow_nonneg hY.le t))))

/-- The optimized large-lambda tail estimate. It is uniform in `b > 0`,
subject only to the displayed lower bound on `x^(b/(1+2b))`. The choices in the
proof are `t = 1/(1+2b)`, `P = floor(x^(b/(1+2b)))`, and
`B = floor(x^((1+b)/(1+2b)))`. -/
theorem ncard_realTail_le_optimized {x b : ℝ} (hx : 1 ≤ x) (hb : 0 < b)
    (hpower : 2 ≤ x ^ (b / (1 + 2 * b))) :
    ((realTail x (x ^ b)).ncard : ℝ) ≤
      (4 + Real.log x) * x ^ ((1 + b) / (1 + 2 * b)) := by
  let t : ℝ := 1 / (1 + 2 * b)
  let a : ℝ := b / (1 + 2 * b)
  let q : ℝ := (1 + b) / (1 + 2 * b)
  let P : ℕ := ⌊x ^ a⌋₊
  let B : ℕ := ⌊x ^ q⌋₊
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hx0 : 0 ≤ x := hxpos.le
  have hden : 0 < 1 + 2 * b := by linarith
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := by
    dsimp [t]
    apply (div_le_iff₀ hden).2
    linarith
  have hq : 0 < q := by dsimp [q]; positivity
  have hq1 : q ≤ 1 := by
    dsimp [q]
    apply (div_le_iff₀ hden).2
    linarith
  have htaq : t + a = q := by dsimp [t, a, q]; ring
  have h1a : 1 - a = q := by
    dsimp [a, q]
    field_simp
    ring
  have h1bt : 1 - b * t = q := by
    dsimp [t, q]
    field_simp
    ring
  have hxa : 0 < x ^ a := Real.rpow_pos_of_pos hxpos a
  have hP : 1 ≤ P := (Nat.one_le_floor_iff _).2 (by dsimp [a]; linarith)
  have hPval : (P : ℝ) ≤ x ^ a := Nat.floor_le hxa.le
  have hB : ⌊x ^ t * P⌋₊ ≤ B := by
    apply Nat.floor_mono
    calc
      x ^ t * (P : ℝ) ≤ x ^ t * x ^ a :=
        mul_le_mul_of_nonneg_left hPval (Real.rpow_nonneg hx0 t)
      _ = x ^ q := by rw [← Real.rpow_add hxpos, htaq]
  have hB1 : 1 ≤ B := (Nat.one_le_floor_iff _).2 (Real.one_le_rpow hx hq.le)
  have hBval : (B : ℝ) ≤ x ^ q := Nat.floor_le (Real.rpow_nonneg hx0 q)
  have hqx : x ^ q ≤ x := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx hq1
  have hlog : 1 + Real.log (B : ℝ) ≤ 1 + Real.log x := by
    apply add_le_add le_rfl
    exact Real.log_le_log (Nat.cast_pos.mpr (by omega)) (hBval.trans hqx)
  have hPlower : x ^ a / 2 ≤ (P : ℝ) := by
    have hh : x ^ a < (P : ℝ) + 1 := Nat.lt_floor_add_one (x ^ a)
    change 2 ≤ x ^ a at hpower
    linarith
  have hpowdiv : x / x ^ a = x ^ q := by
    rw [← h1a, Real.rpow_sub hxpos, Real.rpow_one]
  have hprime : x / (P : ℝ) ≤ 2 * x ^ q := by
    calc
      x / (P : ℝ) ≤ x / (x ^ a / 2) :=
        div_le_div_of_nonneg_left hx0 (half_pos hxa) hPlower
      _ = 2 * (x / x ^ a) := by ring
      _ = 2 * x ^ q := by rw [hpowdiv]
  have hcoef : x / (x ^ b) ^ t = x ^ q := by
    calc
      x / (x ^ b) ^ t = x ^ (1 - b * t) := by
        rw [Real.rpow_sub hxpos, Real.rpow_one, Real.rpow_mul hx0]
      _ = x ^ q := by rw [h1bt]
  change ((realTail x (x ^ b)).ncard : ℝ) ≤ (4 + Real.log x) * x ^ q
  calc
    ((realTail x (x ^ b)).ncard : ℝ) ≤
        x / P + B + x / (x ^ b) ^ t * (1 + Real.log B) :=
      ncard_realTail_le_log hx0 hP ht ht1 (Real.rpow_pos_of_pos hxpos b) hB
    _ ≤ 2 * x ^ q + x ^ q + x ^ q * (1 + Real.log x) := by
      apply add_le_add (add_le_add hprime hBval)
      rw [hcoef]
      exact mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hx0 q)
    _ = (4 + Real.log x) * x ^ q := by ring

/-- Natural-cutoff specialization of the optimized real-cutoff theorem. -/
theorem card_tail_le_optimized {X : ℕ} {b : ℝ} (hX : 1 ≤ X) (hb : 0 < b)
    (hpower : 2 ≤ (X : ℝ) ^ (b / (1 + 2 * b))) :
    ((tail X ((X : ℝ) ^ b)).card : ℝ) ≤
      (4 + Real.log X) * (X : ℝ) ^ ((1 + b) / (1 + 2 * b)) := by
  rw [card_tail_eq_ncard]
  exact ncard_realTail_le_optimized (Nat.one_le_cast.mpr hX) hb hpower

end CarmichaelLambdaTail
