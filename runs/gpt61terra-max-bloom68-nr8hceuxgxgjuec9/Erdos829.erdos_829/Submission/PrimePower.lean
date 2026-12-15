import Submission.PartialDivisor
import Mathlib.Order.Antichain

/-!
# Sums of two cubes on prime powers

The sum of the two cube roots of a representation of `n` is a divisor in
`n ≤ s^3 ≤ 4*n`. This interval is a divisibility antichain. Each root-sum
fiber contains at most two ordered representations, and the divisors of a
prime power form a chain. The proof also handles exponent zero.
-/

open AdditiveCombinatorics Finset

namespace Erdos829

/-- The sum of two nonnegative cubes confines their root sum to a short interval. -/
theorem cube_sum_interval (a b : ℕ) :
    a ^ 3 + b ^ 3 ≤ (a + b) ^ 3 ∧ (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
  constructor
  · have h : (a + b) ^ 3 = a ^ 3 + b ^ 3 + 3 * a * b * (a + b) := by ring
    omega
  · rcases le_total a b with hab | hba
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      have h : (a + (a + d)) ^ 3 + 3 * (a + (a + d)) * d ^ 2 =
          4 * (a ^ 3 + (a + d) ^ 3) := by ring
      omega
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba
      have h : ((b + d) + b) ^ 3 + 3 * ((b + d) + b) * d ^ 2 =
          4 * ((b + d) ^ 3 + b ^ 3) := by ring
      omega

/-- Two positive integers in the short cubic interval are comparable under
 divisibility only when they are equal. -/
theorem cube_interval_dvd_eq {n s t : ℕ} (hn : 0 < n)
    (hs : n ≤ s ^ 3) (ht : n ≤ t ^ 3) (ht' : t ^ 3 ≤ 4 * n)
    (hst : s ∣ t) : s = t := by
  have hspos : 0 < s := by
    by_contra h
    have : s = 0 := by omega
    simp_all
  have htpos : 0 < t := by
    by_contra h
    have : t = 0 := by omega
    simp_all
  obtain ⟨k, hk⟩ := hst
  by_contra hne
  have hkpos : 0 < k := by
    by_contra h
    have : k = 0 := by omega
    subst k
    simp at hk
    omega
  have hk2 : 2 ≤ k := by
    by_contra h
    have : k = 1 := by omega
    subst k
    simp at hk
    omega
  have hst2 : 2 * s ≤ t := by
    rw [hk]
    have hm := Nat.mul_le_mul_left s hk2
    simpa [Nat.mul_comm] using hm
  have hpow : (2 * s) ^ 3 ≤ t ^ 3 := Nat.pow_le_pow_left hst2 3
  have hcube : 0 < s ^ 3 := pow_pos hspos 3
  have hr : (2 * s) ^ 3 = 8 * s ^ 3 := by ring
  omega

/-- The whole short cubic interval is a divisibility antichain, including when
 `n = 0`. -/
theorem cube_interval_antichain (n : ℕ) :
    IsAntichain (· ∣ ·) {s : ℕ | n ≤ s ^ 3 ∧ s ^ 3 ≤ 4 * n} := by
  by_cases hn : 0 < n
  · intro s hs t ht hne hst
    exact hne (cube_interval_dvd_eq hn hs.1 ht.1 ht.2 hst)
  · have hn0 : n = 0 := by omega
    subst n
    intro s hs t ht hne _
    have hs3 : s ^ 3 = 0 := by have := hs.2; omega
    have ht3 : t ^ 3 = 0 := by have := ht.2; omega
    have hs0 : s = 0 := by
      by_contra h
      exact (pow_ne_zero 3 h) hs3
    have ht0 : t = 0 := by
      by_contra h
      exact (pow_ne_zero 3 h) ht3
    exact hne (hs0.trans ht0.symm)

/-- Ordered pairs of cube summands whose sum is `n`. -/
noncomputable def cubeRepresentations (n : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (antidiagonal n).filter (fun q => q.1 ∈ cubes ∧ q.2 ∈ cubes)

@[simp] theorem mem_cubeRepresentations {n : ℕ} {q : ℕ × ℕ} :
    q ∈ cubeRepresentations n ↔ q.1 + q.2 = n ∧ q.1 ∈ cubes ∧ q.2 ∈ cubes := by
  classical
  simp only [cubeRepresentations, Finset.mem_filter,
    Finset.HasAntidiagonal.mem_antidiagonal]

/-- The sum of the nonnegative cube roots of the two summands. -/
def cubeRootSum (q : ℕ × ℕ) : ℕ := Nat.nthRoot 3 q.1 + Nat.nthRoot 3 q.2

/-- The finite set of root sums actually occurring among the representations of `n`. -/
noncomputable def cubeRootSums (n : ℕ) : Finset ℕ :=
  (cubeRepresentations n).image cubeRootSum

private theorem cubeRoot_spec {x : ℕ} (hx : x ∈ cubes) : Nat.nthRoot 3 x ^ 3 = x :=
  (Nat.exists_pow_eq_iff' (by decide)).mp hx

/-- The finite set of root sums has exactly the expected members, including at `n = 0`. -/
theorem mem_cubeRootSums_iff {n s : ℕ} :
    s ∈ cubeRootSums n ↔ ∃ a b : ℕ, a ^ 3 + b ^ 3 = n ∧ a + b = s := by
  classical
  change s ∈ (cubeRepresentations n).image cubeRootSum ↔ _
  constructor
  · intro hs
    obtain ⟨q, hq, hqs⟩ := Finset.mem_image.mp hs
    have hq' := mem_cubeRepresentations.mp hq
    refine ⟨Nat.nthRoot 3 q.1, Nat.nthRoot 3 q.2, ?_, ?_⟩
    · rw [cubeRoot_spec hq'.2.1, cubeRoot_spec hq'.2.2]
      exact hq'.1
    · exact hqs
  · rintro ⟨a, b, hab, hs⟩
    apply Finset.mem_image.mpr
    refine ⟨(a ^ 3, b ^ 3), ?_, ?_⟩
    · apply mem_cubeRepresentations.mpr
      exact ⟨hab, ⟨a, rfl⟩, ⟨b, rfl⟩⟩
    · simpa only [cubeRootSum, Prod.fst, Prod.snd,
        Nat.nthRoot_pow (n := 3) (by decide)] using hs

/-- Every actual root sum divides the represented number. -/
theorem cubeRootSums_dvd {n s : ℕ} (hs : s ∈ cubeRootSums n) : s ∣ n := by
  obtain ⟨a, b, hab, hs⟩ := mem_cubeRootSums_iff.mp hs
  rw [← hs, ← hab]
  exact (show Odd 3 by decide).nat_add_dvd_pow_add_pow a b

/-- Every actual root sum belongs to the short cubic interval. -/
theorem cubeRootSums_subset_cube_interval (n : ℕ) :
    (cubeRootSums n : Set ℕ) ⊆ {s : ℕ | n ≤ s ^ 3 ∧ s ^ 3 ≤ 4 * n} := by
  intro s hs
  obtain ⟨a, b, hab, rfl⟩ := mem_cubeRootSums_iff.mp hs
  change n ≤ (a + b) ^ 3 ∧ (a + b) ^ 3 ≤ 4 * n
  simpa only [hab] using cube_sum_interval a b

/-- The actual root sums form a divisibility antichain for every `n`. -/
theorem cubeRootSums_antichain (n : ℕ) :
    IsAntichain (· ∣ ·) (cubeRootSums n : Set ℕ) :=
  (cube_interval_antichain n).subset (cubeRootSums_subset_cube_interval n)

/-- Equal root sums and equal cube sums determine the roots up to swapping,
 including the zero sum. -/
theorem equal_pair_of_sum_cube_sum_all {a b c d : ℕ}
    (hs : a + b = c + d) (hc : a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  by_cases hn : a ^ 3 + b ^ 3 = 0
  · have ha0 : a = 0 := by
      by_contra ha
      exact (pow_ne_zero 3 ha) (Nat.add_eq_zero_iff.mp hn).1
    have hb0 : b = 0 := by
      by_contra hb
      exact (pow_ne_zero 3 hb) (Nat.add_eq_zero_iff.mp hn).2
    have hcd0 : c + d = 0 := by simpa [ha0, hb0] using hs.symm
    have hc0 : c = 0 := (Nat.add_eq_zero_iff.mp hcd0).1
    have hd0 : d = 0 := (Nat.add_eq_zero_iff.mp hcd0).2
    exact Or.inl ⟨ha0.trans hc0.symm, hb0.trans hd0.symm⟩
  · exact equal_pair_of_sum_cube_sum hn hs hc

/-- A root sum determines a representation up to transposing the summands. -/
theorem cubeRepresentations_eq_or_swap {n : ℕ} {q r : ℕ × ℕ}
    (hq : q ∈ cubeRepresentations n) (hr : r ∈ cubeRepresentations n)
    (hs : cubeRootSum q = cubeRootSum r) : q = r ∨ q = r.swap := by
  have hq' := mem_cubeRepresentations.mp hq
  have hr' := mem_cubeRepresentations.mp hr
  have hq1 := cubeRoot_spec hq'.2.1
  have hq2 := cubeRoot_spec hq'.2.2
  have hr1 := cubeRoot_spec hr'.2.1
  have hr2 := cubeRoot_spec hr'.2.2
  have hroots : Nat.nthRoot 3 q.1 + Nat.nthRoot 3 q.2 =
      Nat.nthRoot 3 r.1 + Nat.nthRoot 3 r.2 := hs
  have hcubes : (Nat.nthRoot 3 q.1) ^ 3 + (Nat.nthRoot 3 q.2) ^ 3 =
      (Nat.nthRoot 3 r.1) ^ 3 + (Nat.nthRoot 3 r.2) ^ 3 := by
    rw [hq1, hq2, hr1, hr2]
    exact hq'.1.trans hr'.1.symm
  rcases equal_pair_of_sum_cube_sum_all hroots hcubes with h | h
  · have h1 : q.1 = r.1 := by
      have h' := congrArg (fun x : ℕ => x ^ 3) h.1
      simpa only [hq1, hr1] using h'
    have h2 : q.2 = r.2 := by
      have h' := congrArg (fun x : ℕ => x ^ 3) h.2
      simpa only [hq2, hr2] using h'
    exact Or.inl (Prod.ext h1 h2)
  · have h1 : q.1 = r.2 := by
      have h' := congrArg (fun x : ℕ => x ^ 3) h.1
      simpa only [hq1, hr2] using h'
    have h2 : q.2 = r.1 := by
      have h' := congrArg (fun x : ℕ => x ^ 3) h.2
      simpa only [hq2, hr1] using h'
    exact Or.inr (Prod.ext h1 h2)

/-- Each finite fiber of the root-sum map has at most two ordered representations. -/
theorem cubeRootSum_fiber_card_le_two (n s : ℕ) :
    ((cubeRepresentations n).filter (fun q => cubeRootSum q = s)).card ≤ 2 := by
  classical
  let F := (cubeRepresentations n).filter (fun q => cubeRootSum q = s)
  change F.card ≤ 2
  by_cases hF : F.Nonempty
  · obtain ⟨q, hq⟩ := hF
    have hq' := Finset.mem_filter.mp hq
    have hsub : F ⊆ {q, q.swap} := by
      intro r hr
      have hr' := Finset.mem_filter.mp hr
      have heq := cubeRepresentations_eq_or_swap hr'.1 hq'.1 (hr'.2.trans hq'.2.symm)
      simpa only [Finset.mem_insert, Finset.mem_singleton] using heq
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · have hF' : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF
    simp [hF']

/-- The representation function counts the finite set of ordered cube summands. -/
theorem sumRep_eq_card_cubeRepresentations (n : ℕ) :
    sumRep cubes n = (cubeRepresentations n).card := by
  classical
  rw [sumRep_def]
  rfl

/-- Counting finite fibers gives at most two representations per actual root sum. -/
theorem sumRep_le_twice_card_cubeRootSums (n : ℕ) :
    sumRep cubes n ≤ 2 * (cubeRootSums n).card := by
  classical
  rw [sumRep_eq_card_cubeRepresentations]
  change (cubeRepresentations n).card ≤ 2 * ((cubeRepresentations n).image cubeRootSum).card
  exact Finset.card_le_mul_card_image (cubeRepresentations n) 2
    (fun s _ => cubeRootSum_fiber_card_le_two n s)

/-- An antichain inside any pairwise-comparable finite set has at most one element. -/
theorem card_le_one_of_antichain_and_comparable {α : Type*} {r : α → α → Prop}
    (S : Finset α) (ha : IsAntichain r (S : Set α))
    (hc : ∀ a ∈ S, ∀ b ∈ S, r a b ∨ r b a) : S.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a h_a b h_b
  rcases hc a h_a b h_b with hab | hba
  · exact ha.eq h_a h_b hab
  · exact (ha.eq h_b h_a hba).symm

/-- If all divisors of `n` are comparable, at most one root sum can occur. -/
theorem cubeRootSums_card_le_one_of_divisors_comparable (n : ℕ)
    (hchain : ∀ s t : ℕ, s ∣ n → t ∣ n → s ∣ t ∨ t ∣ s) :
    (cubeRootSums n).card ≤ 1 := by
  apply card_le_one_of_antichain_and_comparable (cubeRootSums n) (cubeRootSums_antichain n)
  intro s hs t ht
  exact hchain s t (cubeRootSums_dvd hs) (cubeRootSums_dvd ht)

/-- A number whose divisors are comparable has at most two ordered cube representations. -/
theorem sumRep_le_two_of_divisors_comparable (n : ℕ)
    (hchain : ∀ s t : ℕ, s ∣ n → t ∣ n → s ∣ t ∨ t ∣ s) : sumRep cubes n ≤ 2 := by
  calc
    sumRep cubes n ≤ 2 * (cubeRootSums n).card := sumRep_le_twice_card_cubeRootSums n
    _ ≤ 2 * 1 := Nat.mul_le_mul_left 2
      (cubeRootSums_card_le_one_of_divisors_comparable n hchain)
    _ = 2 := by norm_num

/-- Any two divisors of a prime power are comparable by divisibility. -/
theorem divisors_prime_power_comparable {p e s t : ℕ} (hp : p.Prime)
    (hs : s ∣ p ^ e) (ht : t ∣ p ^ e) : s ∣ t ∨ t ∣ s := by
  obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hs
  obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp ht
  rcases le_total i j with hij | hji
  · exact Or.inl (Nat.pow_dvd_pow p hij)
  · exact Or.inr (Nat.pow_dvd_pow p hji)

/-- At most one root sum can occur for a prime power, including the zeroth power. -/
theorem cubeRootSums_prime_power_card_le_one (p e : ℕ) (hp : p.Prime) :
    (cubeRootSums (p ^ e)).card ≤ 1 := by
  apply cubeRootSums_card_le_one_of_divisors_comparable
  intro s t hs ht
  exact divisors_prime_power_comparable hp hs ht

/-- Every prime power, including the zeroth power `1`, has at most two ordered
 representations as a sum of two nonnegative cubes. -/
theorem sumRep_prime_power_le_two (p e : ℕ) (hp : p.Prime) :
    sumRep cubes (p ^ e) ≤ 2 := by
  apply sumRep_le_two_of_divisors_comparable
  intro s t hs ht
  exact divisors_prime_power_comparable hp hs ht

end Erdos829
