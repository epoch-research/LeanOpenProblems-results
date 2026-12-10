import Submission.QuarticUnbounded
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.NumberTheory.Divisors

/-!
# Primitive positive quartic representations

The common gcd partitions the ordered positive representations of `n`. Dividing
all four coordinates by their gcd gives a primitive representation of `n / d^4`;
multiplication by `d` is the inverse. This proves an exact finite counting
identity and its divisor-sum upper bound. These are counting reductions only.
-/

namespace Erdos322

private def quarticGcdTuples (n d : ℕ) : Finset (Fin 4 → Fin (n + 1)) :=
  Finset.univ.filter fun a =>
    (∀ i, 0 < (a i : ℕ)) ∧ (∑ i, (a i : ℕ) ^ 4 = n) ∧
      Finset.univ.gcd (fun i => (a i : ℕ)) = d

private theorem mem_quarticGcdTuples {n d : ℕ} {a : Fin 4 → Fin (n + 1)} :
    a ∈ quarticGcdTuples n d ↔
      (∀ i, 0 < (a i : ℕ)) ∧ (∑ i, (a i : ℕ) ^ 4 = n) ∧
        Finset.univ.gcd (fun i => (a i : ℕ)) = d := by
  simp [quarticGcdTuples]

/-- The raw ordered positive quartic count with common gcd exactly `d`. -/
def quarticGcdCount (n d : ℕ) : ℕ :=
  (quarticGcdTuples n d).card

/-- The raw ordered positive quartic count with the additional condition that
`Finset.univ.gcd` of the four coordinates is `1`. -/
def primitiveCount (n : ℕ) : ℕ :=
  quarticGcdCount n 1

/-- Primitive representations are a subset of all positive representations. -/
theorem primitiveCount_le_quarticRepresentationCount (n : ℕ) :
    primitiveCount n ≤ quarticRepresentationCount n := by
  apply Finset.card_le_card
  intro a ha
  have ha' := mem_quarticGcdTuples.mp ha
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'.1, ha'.2.1⟩

private theorem quartic_coordinate_le {n : ℕ} (a : Fin 4 → ℕ)
    (hsum : ∑ i, (a i) ^ 4 = n) (i : Fin 4) : a i ≤ n := by
  calc
    a i ≤ (a i) ^ 4 := Nat.le_self_pow (by decide) _
    _ ≤ ∑ j, (a j) ^ 4 :=
      Finset.single_le_sum (f := fun j : Fin 4 => (a j) ^ 4)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    _ = n := hsum

/-- Put a natural-number tuple in the exact finite box of its quartic sum. -/
private def quarticBoundedTuple {n : ℕ} (a : Fin 4 → ℕ)
    (hsum : ∑ i, (a i) ^ 4 = n) : Fin 4 → Fin (n + 1) :=
  fun i => ⟨a i, Nat.lt_succ_of_le (quartic_coordinate_le a hsum i)⟩

private theorem quartic_sum_scale (d : ℕ) (a : Fin 4 → ℕ) :
    ∑ i, (d * a i) ^ 4 = d ^ 4 * ∑ i, (a i) ^ 4 := by
  simp only [mul_pow, Finset.mul_sum]

private theorem quartic_sum_div {n d : ℕ} (hd : 0 < d) (a : Fin 4 → ℕ)
    (hsum : ∑ i, (a i) ^ 4 = n) (hdiv : ∀ i, d ∣ a i) :
    ∑ i, (a i / d) ^ 4 = n / d ^ 4 := by
  apply Nat.eq_div_of_mul_eq_right (pow_pos hd 4).ne'
  rw [← quartic_sum_scale]
  simpa only [Nat.mul_div_cancel' (hdiv _)] using hsum

/-- Division by `d` bijects the representations of `n` with common gcd `d`
and the primitive representations of `n / d^4`. -/
theorem quarticGcdCount_eq_primitiveCount {n d : ℕ} (hd : 0 < d)
    (hdiv : d ^ 4 ∣ n) :
    quarticGcdCount n d = primitiveCount (n / d ^ 4) := by
  have hdvd (a : Fin 4 → Fin (n + 1)) (ha : a ∈ quarticGcdTuples n d)
      (i : Fin 4) : d ∣ (a i : ℕ) := by
    rw [← (mem_quarticGcdTuples.mp ha).2.2]
    exact Finset.gcd_dvd (Finset.mem_univ i)
  have hnorm (a : Fin 4 → Fin (n + 1)) (ha : a ∈ quarticGcdTuples n d) :
      (∀ i, 0 < (a i : ℕ) / d) ∧
        (∑ i, ((a i : ℕ) / d) ^ 4 = n / d ^ 4) ∧
          Finset.univ.gcd (fun i => (a i : ℕ) / d) = 1 := by
    have ha' := mem_quarticGcdTuples.mp ha
    refine ⟨fun i => Nat.div_pos (Nat.le_of_dvd (ha'.1 i) (hdvd a ha i)) hd,
      quartic_sum_div hd _ ha'.2.1 (hdvd a ha), ?_⟩
    simpa only [ha'.2.2] using
      (Finset.gcd_div_eq_one (f := fun i => (a i : ℕ))
        (Finset.mem_univ (0 : Fin 4)) (ha'.1 0).ne')
  let f (a : Fin 4 → Fin (n + 1)) (ha : a ∈ quarticGcdTuples n d) :
      Fin 4 → Fin (n / d ^ 4 + 1) :=
    quarticBoundedTuple (fun i => (a i : ℕ) / d) (hnorm a ha).2.1
  change (quarticGcdTuples n d).card = (quarticGcdTuples (n / d ^ 4) 1).card
  refine Finset.card_bij f ?_ ?_ ?_
  · intro a ha
    exact mem_quarticGcdTuples.mpr (hnorm a ha)
  · intro a ha b hb hab
    funext i
    apply Fin.ext
    have hi := congrArg (fun c : Fin 4 → Fin (n / d ^ 4 + 1) => (c i : ℕ)) hab
    change (a i : ℕ) / d = (b i : ℕ) / d at hi
    calc
      (a i : ℕ) = d * ((a i : ℕ) / d) := (Nat.mul_div_cancel' (hdvd a ha i)).symm
      _ = d * ((b i : ℕ) / d) := congrArg (d * ·) hi
      _ = (b i : ℕ) := Nat.mul_div_cancel' (hdvd b hb i)
  · intro b hb
    have hb' := mem_quarticGcdTuples.mp hb
    have hsum : ∑ i, (d * (b i : ℕ)) ^ 4 = n := by
      rw [quartic_sum_scale, hb'.2.1, Nat.mul_div_cancel' hdiv]
    let a := quarticBoundedTuple (fun i => d * (b i : ℕ)) hsum
    have ha : a ∈ quarticGcdTuples n d := by
      apply mem_quarticGcdTuples.mpr
      refine ⟨fun i => mul_pos hd (hb'.1 i), hsum, ?_⟩
      change Finset.univ.gcd (fun i => d * (b i : ℕ)) = d
      rw [Finset.gcd_mul_left, normalize_eq, hb'.2.2, mul_one]
    refine ⟨a, ha, ?_⟩
    funext i
    apply Fin.ext
    change d * (b i : ℕ) / d = (b i : ℕ)
    exact Nat.mul_div_cancel_left _ hd

/-- Exact homogeneity for the copies of primitive tuples obtained by scaling
all coordinates by the same positive integer. -/
theorem quarticGcdCount_scale (n d : ℕ) (hd : 0 < d) :
    quarticGcdCount (d ^ 4 * n) d = primitiveCount n := by
  rw [quarticGcdCount_eq_primitiveCount hd (dvd_mul_right _ _),
    Nat.mul_div_cancel_left _ (pow_pos hd 4)]

/-- Exact decomposition of the raw count by the common gcd. Only divisors
whose fourth powers divide the target can occur. -/
theorem quarticRepresentationCount_eq_sum_primitiveCount {n : ℕ} (hn : 0 < n) :
    quarticRepresentationCount n =
      ∑ d ∈ n.divisors.filter (fun d => d ^ 4 ∣ n), primitiveCount (n / d ^ 4) := by
  let s := (Finset.univ : Finset (Fin 4 → Fin (n + 1))).filter
    (fun a => (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n)
  have hmap : (s : Set (Fin 4 → Fin (n + 1))).MapsTo
      (fun a => Finset.univ.gcd (fun i => (a i : ℕ)))
      (n.divisors.filter (fun d => d ^ 4 ∣ n)) := by
    intro a ha
    have ha' := (Finset.mem_filter.mp ha).2
    have hdiv : (Finset.univ.gcd (fun i => (a i : ℕ))) ^ 4 ∣ n := by
      calc
        _ ∣ ∑ i, (a i : ℕ) ^ 4 := Finset.dvd_sum fun i _ =>
          pow_dvd_pow_of_dvd (Finset.gcd_dvd (Finset.mem_univ i)) 4
        _ = n := ha'.2
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨(dvd_pow_self _ (by decide : 4 ≠ 0)).trans hdiv, hn.ne'⟩,
        hdiv⟩
  calc
    quarticRepresentationCount n =
        ∑ d ∈ n.divisors.filter (fun d => d ^ 4 ∣ n), quarticGcdCount n d := by
      simpa only [quarticRepresentationCount, s, quarticGcdCount, quarticGcdTuples,
        Finset.filter_filter, and_assoc] using Finset.card_eq_sum_card_fiberwise hmap
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      have hd' := Finset.mem_filter.mp hd
      exact quarticGcdCount_eq_primitiveCount (Nat.pos_of_mem_divisors hd'.1) hd'.2

/-- Dropping the fourth-power-divisibility restriction gives a convenient
upper bound involving all positive divisors. -/
theorem quarticRepresentationCount_le_sum_primitiveCount {n : ℕ} (hn : 0 < n) :
    quarticRepresentationCount n ≤ ∑ d ∈ n.divisors, primitiveCount (n / d ^ 4) := by
  rw [quarticRepresentationCount_eq_sum_primitiveCount hn]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

end Erdos322
