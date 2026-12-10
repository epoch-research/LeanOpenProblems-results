import FormalConjecturesUtil

/-!
# Exact elementary reduction for sums of two nonnegative cubes

For positive `n`, the admissible divisors are exactly the sums of the roots in
unordered representations of `n` as a sum of two nonnegative cubes.  The square
parameter is `Nat.dist a b`, i.e. the absolute difference of the two roots.

The resulting exact count is `R n + diag n = 2 * (admissibleSums n).card`.
Only elementary arithmetic and finite-set counting are used.
-/

namespace CubeReduction

/-- The set of nonnegative perfect cubes. -/
def cubes : Set ℕ := {m | ∃ a : ℕ, a ^ 3 = m}

/-- The ordered representation count used in Erdős 829. -/
noncomputable def R (n : ℕ) : ℕ := AdditiveCombinatorics.sumRep cubes n

/-- Divisors satisfying the exact square and parity criterion. -/
noncomputable def admissibleSums (n : ℕ) : Finset ℕ := by
  classical
  exact n.divisors.filter fun d =>
    ∃ t : ℕ, t ≤ d ∧ Even (d + t) ∧ 4 * n = d * (d ^ 2 + 3 * t ^ 2)

/-- The contribution of a diagonal representation. -/
noncomputable def diag (n : ℕ) : ℕ := by
  classical
  exact if ∃ a : ℕ, 2 * a ^ 3 = n then 1 else 0

@[simp]
theorem mem_admissibleSums {n d : ℕ} :
    d ∈ admissibleSums n ↔ d ∈ n.divisors ∧
      ∃ t : ℕ, t ≤ d ∧ Even (d + t) ∧ 4 * n = d * (d ^ 2 + 3 * t ^ 2) := by
  classical
  simp [admissibleSums]

private lemma ordered_certificate {a b : ℕ} (hab : a ≤ b) :
    b - a ≤ a + b ∧ Even (a + b + (b - a)) ∧
      4 * (a ^ 3 + b ^ 3) = (a + b) * ((a + b) ^ 2 + 3 * (b - a) ^ 2) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
  simp only [Nat.add_sub_cancel_left]
  refine ⟨by omega, ⟨a + t, by omega⟩, ?_⟩
  ring

/-- Every root pair has the required square parameter, its absolute difference. -/
theorem representation_certificate (a b : ℕ) :
    Nat.dist a b ≤ a + b ∧ Even (a + b + Nat.dist a b) ∧
      4 * (a ^ 3 + b ^ 3) =
        (a + b) * ((a + b) ^ 2 + 3 * (Nat.dist a b) ^ 2) := by
  rcases le_total a b with hab | hba
  · simpa only [Nat.dist_eq_sub_of_le hab] using ordered_certificate hab
  · simpa only [Nat.dist_eq_sub_of_le_right hba, add_comm] using ordered_certificate hba

/-- A representation of positive `n` gives an admissible sum `d = a + b`. -/
theorem sum_mem_admissibleSums {n a b : ℕ} (hn : 0 < n)
    (hab : a ^ 3 + b ^ 3 = n) : a + b ∈ admissibleSums n := by
  rw [mem_admissibleSums]
  refine ⟨Nat.mem_divisors.mpr ⟨?_, hn.ne'⟩, ?_⟩
  · rw [← hab]
    exact Odd.nat_add_dvd_pow_add_pow a b (by decide : Odd 3)
  · obtain ⟨ht, he, hid⟩ := representation_certificate a b
    exact ⟨Nat.dist a b, ht, he, by simpa only [hab] using hid⟩

/-- The inverse construction uses the two half sums; no division is truncated. -/
theorem half_sums_representation {n d t : ℕ} (ht : t ≤ d) (he : Even (d + t))
    (hid : 4 * n = d * (d ^ 2 + 3 * t ^ 2)) :
    (d - t) / 2 ≤ (d + t) / 2 ∧
      ((d - t) / 2) ^ 3 + ((d + t) / 2) ^ 3 = n ∧
      (d - t) / 2 + (d + t) / 2 = d ∧
      Nat.dist ((d - t) / 2) ((d + t) / 2) = t := by
  obtain ⟨k, hk⟩ := he
  have hle : (d - t) / 2 ≤ (d + t) / 2 := by omega
  have hsum : (d - t) / 2 + (d + t) / 2 = d := by omega
  have hdist : Nat.dist ((d - t) / 2) ((d + t) / 2) = t := by
    rw [Nat.dist_eq_sub_of_le hle]
    omega
  refine ⟨hle, ?_, hsum, hdist⟩
  have hc := (representation_certificate ((d - t) / 2) ((d + t) / 2)).2.2
  rw [hsum, hdist, ← hid] at hc
  omega

/-- A fixed sum and cube sum determine at most one pair in increasing order. -/
theorem ordered_roots_unique {a b c e : ℕ} (hab : a ≤ b) (hce : c ≤ e)
    (hs : a + b = c + e) (hc : a ^ 3 + b ^ 3 = c ^ 3 + e ^ 3) :
    a = c ∧ b = e := by
  by_cases hz : a + b = 0
  · constructor <;> omega
  have hp : (a + b) * ((a + b) ^ 2 + 3 * (Nat.dist a b) ^ 2) =
      (a + b) * ((a + b) ^ 2 + 3 * (Nat.dist c e) ^ 2) := by
    calc
      _ = 4 * (a ^ 3 + b ^ 3) := (representation_certificate a b).2.2.symm
      _ = 4 * (c ^ 3 + e ^ 3) := by rw [hc]
      _ = (c + e) * ((c + e) ^ 2 + 3 * (Nat.dist c e) ^ 2) :=
        (representation_certificate c e).2.2
      _ = _ := by rw [← hs]
  have hcancel := mul_left_cancel₀ hz hp
  have hsq : (Nat.dist a b) ^ 2 = (Nat.dist c e) ^ 2 := by omega
  have hd := Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0) hsq
  rw [Nat.dist_eq_sub_of_le hab, Nat.dist_eq_sub_of_le hce] at hd
  constructor <;> omega

/-- Exact bidirectional parametrization by admissible sum divisors. -/
theorem mem_admissibleSums_iff_exists {n d : ℕ} (hn : 0 < n) :
    d ∈ admissibleSums n ↔
      ∃ a b : ℕ, a ≤ b ∧ a ^ 3 + b ^ 3 = n ∧ a + b = d := by
  constructor
  · intro hd
    obtain ⟨_, t, ht, he, hid⟩ := mem_admissibleSums.mp hd
    obtain ⟨hle, hc, hs, _⟩ := half_sums_representation ht he hid
    exact ⟨(d - t) / 2, (d + t) / 2, hle, hc, hs⟩
  · rintro ⟨a, b, _, hc, rfl⟩
    exact sum_mem_admissibleSums hn hc

/-- Each admissible divisor has exactly one unordered representation. -/
theorem mem_admissibleSums_iff_existsUnique {n d : ℕ} (hn : 0 < n) :
    d ∈ admissibleSums n ↔
      ∃! p : ℕ × ℕ, p.1 ≤ p.2 ∧ p.1 ^ 3 + p.2 ^ 3 = n ∧ p.1 + p.2 = d := by
  rw [mem_admissibleSums_iff_exists hn]
  constructor
  · rintro ⟨a, b, hab, hc, hs⟩
    refine ⟨(a, b), ⟨hab, hc, hs⟩, ?_⟩
    rintro ⟨c, e⟩ ⟨hce, hcecube, hcesum⟩
    obtain ⟨rfl, rfl⟩ := ordered_roots_unique hce hab
      (hcesum.trans hs.symm) (hcecube.trans hc.symm)
    rfl
  · rintro ⟨⟨a, b⟩, hp, _⟩
    exact ⟨a, b, hp⟩

/-- All ordered pairs of nonnegative cube roots representing `n`. -/
def rootPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (n + 1)).product (Finset.range (n + 1))).filter
    fun p => p.1 ^ 3 + p.2 ^ 3 = n

/-- Representatives of unordered root pairs, including the diagonal. -/
def unorderedPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (rootPairs n).filter fun p => p.1 ≤ p.2

@[simp]
theorem mem_rootPairs {n : ℕ} {p : ℕ × ℕ} :
    p ∈ rootPairs n ↔ p.1 ^ 3 + p.2 ^ 3 = n := by
  simp only [rootPairs, Finset.mem_filter, Finset.product_eq_sprod,
    Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    have ha := Nat.le_pow (a := p.1) (b := 3) (by decide)
    have hb := Nat.le_pow (a := p.2) (b := 3) (by decide)
    exact ⟨⟨by omega, by omega⟩, h⟩

@[simp]
theorem mem_unorderedPairs {n : ℕ} {p : ℕ × ℕ} :
    p ∈ unorderedPairs n ↔ p.1 ≤ p.2 ∧ p.1 ^ 3 + p.2 ^ 3 = n := by
  simp [unorderedPairs, and_comm]

/-- Counting root pairs agrees exactly with counting pairs of cube values. -/
theorem card_rootPairs (n : ℕ) : (rootPairs n).card = R n := by
  classical
  rw [R, AdditiveCombinatorics.sumRep_def]
  apply Finset.card_bij (fun p _ => (p.1 ^ 3, p.2 ^ 3))
  · intro p hp
    exact Finset.mem_filter.mpr
      ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (mem_rootPairs.mp hp),
        ⟨p.1, rfl⟩, ⟨p.2, rfl⟩⟩
  · intro p _ q _ hpq
    apply Prod.ext
    · exact Nat.pow_left_injective (by decide : (3 : ℕ) ≠ 0) (congrArg Prod.fst hpq)
    · exact Nat.pow_left_injective (by decide : (3 : ℕ) ≠ 0) (congrArg Prod.snd hpq)
  · intro p hp
    obtain ⟨hs, ha, hb⟩ := Finset.mem_filter.mp hp
    obtain ⟨a, ha⟩ := ha
    obtain ⟨b, hb⟩ := hb
    refine ⟨(a, b), mem_rootPairs.mpr ?_, Prod.ext ha hb⟩
    change a ^ 3 + b ^ 3 = n
    rw [ha, hb]
    exact Finset.HasAntidiagonal.mem_antidiagonal.mp hs

/-- The sum map is a bijection from unordered root pairs to admissible divisors. -/
theorem card_unorderedPairs {n : ℕ} (hn : 0 < n) :
    (unorderedPairs n).card = (admissibleSums n).card := by
  classical
  apply Finset.card_bij (fun p _ => p.1 + p.2)
  · intro p hp
    exact sum_mem_admissibleSums hn (mem_unorderedPairs.mp hp).2
  · intro p hp q hq hpq
    obtain ⟨hle, hc⟩ := mem_unorderedPairs.mp hp
    obtain ⟨hle', hc'⟩ := mem_unorderedPairs.mp hq
    obtain ⟨ha, hb⟩ := ordered_roots_unique hle hle' hpq (hc.trans hc'.symm)
    exact Prod.ext ha hb
  · intro d hd
    obtain ⟨a, b, hab, hc, hs⟩ := (mem_admissibleSums_iff_exists hn).mp hd
    exact ⟨(a, b), mem_unorderedPairs.mpr ⟨hab, hc⟩, hs⟩

/-- There is either one diagonal pair or none, as recorded by `diag`. -/
theorem card_diagonalPairs (n : ℕ) :
    ((rootPairs n).filter fun p => p.1 = p.2).card = diag n := by
  classical
  unfold diag
  split_ifs with h
  · obtain ⟨a, ha⟩ := h
    have hset : (rootPairs n).filter (fun p => p.1 = p.2) = {(a, a)} := by
      ext p
      simp only [Finset.mem_filter, mem_rootPairs, Finset.mem_singleton]
      constructor
      · rintro ⟨hc, he⟩
        have hpow : p.1 ^ 3 = a ^ 3 := by rw [← he] at hc; omega
        have hroot := Nat.pow_left_injective (by decide : (3 : ℕ) ≠ 0) hpow
        exact Prod.ext hroot (by omega)
      · rintro rfl
        exact ⟨by simpa only [← two_mul] using ha, rfl⟩
    rw [hset, Finset.card_singleton]
  · apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hc, he⟩ := Finset.mem_filter.mp hp
    have hc' := mem_rootPairs.mp hc
    apply h
    refine ⟨p.1, ?_⟩
    rw [← he] at hc'
    omega

private theorem rootPairs_card_add_diag (n : ℕ) :
    (rootPairs n).card + diag n = 2 * (unorderedPairs n).card := by
  have hswap : ((rootPairs n).filter fun p => p.2 < p.1).card =
      ((rootPairs n).filter fun p => p.1 < p.2).card := by
    apply Finset.card_equiv (Equiv.prodComm ℕ ℕ)
    intro p
    simp [add_comm]
  have hsplit : (unorderedPairs n).card +
      ((rootPairs n).filter fun p => p.2 < p.1).card = (rootPairs n).card := by
    simpa only [unorderedPairs, not_le] using
      (Finset.card_filter_add_card_filter_not (s := rootPairs n) (fun p => p.1 ≤ p.2))
  have hstrict : (unorderedPairs n).filter (fun p => p.1 < p.2) =
      (rootPairs n).filter (fun p => p.1 < p.2) := by
    ext p
    simp only [Finset.mem_filter, mem_unorderedPairs, mem_rootPairs]
    omega
  have hdiagonal : (unorderedPairs n).filter (fun p => ¬p.1 < p.2) =
      (rootPairs n).filter (fun p => p.1 = p.2) := by
    ext p
    simp only [Finset.mem_filter, mem_unorderedPairs, mem_rootPairs]
    omega
  have hsorted := Finset.card_filter_add_card_filter_not
    (s := unorderedPairs n) (fun p => p.1 < p.2)
  rw [hstrict, hdiagonal, card_diagonalPairs] at hsorted
  omega

/-- Exact count: off-diagonal unordered pairs contribute two, diagonal pairs one. -/
theorem count_exact {n : ℕ} (hn : 0 < n) :
    R n + diag n = 2 * (admissibleSums n).card := by
  rw [← card_rootPairs n, ← card_unorderedPairs hn]
  exact rootPairs_card_add_diag n

open scoped Classical in
/-- The exact formula written directly with the original ordered sum-representation count. -/
theorem sumRep_cubes_add_diag {n : ℕ} (hn : 0 < n) :
    AdditiveCombinatorics.sumRep {m : ℕ | ∃ a : ℕ, a ^ 3 = m} n +
      (if ∃ a : ℕ, 2 * a ^ 3 = n then 1 else 0) =
        2 * (admissibleSums n).card := by
  simpa only [R, cubes, diag] using count_exact hn

/-- In particular, each admissible sum gives at least one ordered representation. -/
theorem admissibleSums_card_le_R {n : ℕ} (hn : 0 < n) :
    (admissibleSums n).card ≤ R n := by
  rw [← card_unorderedPairs hn, ← card_rootPairs n]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- Each admissible sum gives at most two ordered representations. -/
theorem R_le_two_mul_admissibleSums_card {n : ℕ} (hn : 0 < n) :
    R n ≤ 2 * (admissibleSums n).card := by
  have h := count_exact hn
  omega

open Asymptotics Filter in
/-- The divisor criterion preserves every real-valued Big-O comparison at infinity. -/
theorem isBigO_iff_admissible (f : ℕ → ℝ) :
    (fun n : ℕ => (R n : ℝ)) =O[atTop] f ↔
      (fun n : ℕ => ((admissibleSums n).card : ℝ)) =O[atTop] f := by
  have h₁ : (fun n : ℕ => ((admissibleSums n).card : ℝ)) =O[atTop]
      (fun n : ℕ => (R n : ℝ)) := by
    apply IsBigO.of_bound 1
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simp only [Real.norm_natCast, one_mul]
    exact_mod_cast admissibleSums_card_le_R hn
  have h₂ : (fun n : ℕ => (R n : ℝ)) =O[atTop]
      (fun n : ℕ => ((admissibleSums n).card : ℝ)) := by
    apply IsBigO.of_bound 2
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simp only [Real.norm_natCast]
    exact_mod_cast R_le_two_mul_admissibleSums_card hn
  exact ⟨fun h => h₁.trans h, fun h => h₂.trans h⟩

open Asymptotics Filter in
/-- Exact reduction of the requested polylogarithmic bound; no bound is assumed or proved here. -/
theorem polylog_iff_admissible :
    (∃ C : ℕ, (fun n : ℕ =>
      (AdditiveCombinatorics.sumRep {m : ℕ | ∃ a : ℕ, a ^ 3 = m} n : ℝ))
        =O[atTop] (fun n : ℕ => (Real.log n) ^ C)) ↔
    (∃ C : ℕ, (fun n : ℕ => ((admissibleSums n).card : ℝ))
        =O[atTop] (fun n : ℕ => (Real.log n) ^ C)) := by
  apply exists_congr
  intro C
  exact isBigO_iff_admissible (fun n : ℕ => (Real.log n) ^ C)


/- Kernel dependency checks for the elementary reduction. -/
#print axioms representation_certificate
#print axioms sum_mem_admissibleSums
#print axioms half_sums_representation
#print axioms ordered_roots_unique
#print axioms mem_admissibleSums_iff_existsUnique
#print axioms card_rootPairs
#print axioms count_exact
#print axioms sumRep_cubes_add_diag
#print axioms admissibleSums_card_le_R
#print axioms R_le_two_mul_admissibleSums_card
#print axioms isBigO_iff_admissible
#print axioms polylog_iff_admissible

end CubeReduction
