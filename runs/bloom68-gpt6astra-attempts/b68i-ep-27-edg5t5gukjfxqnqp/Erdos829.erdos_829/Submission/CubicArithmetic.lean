import FormalConjecturesUtil

/-! Arithmetic reductions for the representation count in Erdős problem 829.
This module does not use either of the conjecture declarations. -/

open AdditiveCombinatorics Asymptotics Filter

namespace Erdos829.Arithmetic

def cubeSet : Set ℕ := {n | ∃ k, k ^ 3 = n}

theorem bigO_iff_explicit (C : ℕ) :
    (fun n : ℕ => (sumRep cubeSet n : ℝ)) =O[atTop]
      (fun n : ℕ => (Real.log n) ^ C) ↔
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      (sumRep cubeSet n : ℝ) ≤ K * (Real.log n) ^ C := by
  constructor
  · intro h
    obtain ⟨K, hK, h⟩ := Asymptotics.isBigO_iff'.mp h
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
    refine ⟨K, hK, max N 2, le_max_right _ _, ?_⟩
    intro n hn
    have h2 : 2 ≤ n := le_trans (le_max_right _ _) hn
    have hl : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    simpa only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg (pow_nonneg hl C)] using
      hN n (le_trans (le_max_left _ _) hn)
  · rintro ⟨K, hK, N, hN, h⟩
    apply Asymptotics.isBigO_iff'.mpr
    refine ⟨K, hK, Filter.eventually_atTop.mpr ⟨N, ?_⟩⟩
    intro n hn
    have hl : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    simpa only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg (pow_nonneg hl C)] using h n hn

theorem not_bigO_iff_explicit :
    (¬ ∃ C : ℕ, (fun n : ℕ => (sumRep cubeSet n : ℝ)) =O[atTop]
      (fun n : ℕ => (Real.log n) ^ C)) ↔
    ∀ C : ℕ, ∀ K : ℝ, 0 < K → ∀ N : ℕ, 2 ≤ N → ∃ n : ℕ,
      N ≤ n ∧ K * (Real.log n) ^ C < (sumRep cubeSet n : ℝ) := by
  simp only [bigO_iff_explicit]
  push Not
  rfl

theorem same_sum_cubes {a b c d : ℕ} (hs : a + b = c + d)
    (hc : a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  by_cases hz : a + b = 0
  · left
    omega
  have hs' : (a : ℤ) + b = c + d := by exact_mod_cast hs
  have hc' : (a : ℤ) ^ 3 + (b : ℤ) ^ 3 = (c : ℤ) ^ 3 + (d : ℤ) ^ 3 := by
    exact_mod_cast hc
  have hz' : 3 * ((a : ℤ) + b) ≠ 0 := by
    have : (a : ℤ) + b ≠ 0 := by exact_mod_cast hz
    exact mul_ne_zero (by norm_num) this
  have hp : (a : ℤ) * b = (c : ℤ) * d := by
    apply mul_left_cancel₀ hz'
    calc
      3 * ((a : ℤ) + b) * ((a : ℤ) * b) =
          ((a : ℤ) + b) ^ 3 - ((a : ℤ) ^ 3 + (b : ℤ) ^ 3) := by ring
      _ = ((c : ℤ) + d) ^ 3 - ((c : ℤ) ^ 3 + (d : ℤ) ^ 3) := by rw [hs', hc']
      _ = 3 * ((c : ℤ) + d) * ((c : ℤ) * d) := by ring
      _ = 3 * ((a : ℤ) + b) * ((c : ℤ) * d) := by rw [hs']
  have hroots : ((a : ℤ) - c) * ((a : ℤ) - d) = 0 := by
    calc
      ((a : ℤ) - c) * ((a : ℤ) - d) =
          (a : ℤ) * ((a : ℤ) + b - ((c : ℤ) + d)) + ((c : ℤ) * d - (a : ℤ) * b) := by ring
      _ = 0 := by rw [hs', hp]; ring
  rcases mul_eq_zero.mp hroots with h | h
  · have h : a = c := by exact_mod_cast (sub_eq_zero.mp h)
    exact Or.inl ⟨h, by omega⟩
  · have h : a = d := by exact_mod_cast (sub_eq_zero.mp h)
    exact Or.inr ⟨h, by omega⟩

theorem add_dvd_sum_cubes (a b : ℕ) : a + b ∣ a ^ 3 + b ^ 3 := by
  exact_mod_cast (Odd.add_dvd_pow_add_pow (a : ℤ) (b : ℤ) (show Odd 3 by decide))

private def code (p : ℕ × ℕ) : ℕ × Bool :=
  (Nat.floorRoot 3 p.1 + Nat.floorRoot 3 p.2,
    decide (Nat.floorRoot 3 p.1 ≤ Nat.floorRoot 3 p.2))

private theorem code_cubes (a b : ℕ) :
    code (a ^ 3, b ^ 3) = (a + b, decide (a ≤ b)) := by
  simp [code, Nat.floorRoot_pow_self (by decide : 3 ≠ 0)]

theorem sumRep_le_twice_divisors {n : ℕ} (hn : n ≠ 0) :
    sumRep cubeSet n ≤ 2 * n.divisors.card := by
  classical
  rw [sumRep_def]
  have hcard := Finset.card_le_card_of_injOn (s := (Finset.HasAntidiagonal.antidiagonal n).filter
      (fun p : ℕ × ℕ => p.1 ∈ cubeSet ∧ p.2 ∈ cubeSet))
    (t := (n.divisors ×ˢ (Finset.univ : Finset Bool))) code
  have hmap : Set.MapsTo code
      (↑((Finset.HasAntidiagonal.antidiagonal n).filter (fun p : ℕ × ℕ => p.1 ∈ cubeSet ∧ p.2 ∈ cubeSet)))
      (↑((n.divisors ×ˢ (Finset.univ : Finset Bool)))) := by
    rintro ⟨x, y⟩ hp
    obtain ⟨hs, ⟨a, rfl⟩, ⟨b, rfl⟩⟩ := Finset.mem_filter.mp hp
    rw [code_cubes]
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true, Nat.mem_divisors]
    exact ⟨by simpa only [Finset.HasAntidiagonal.mem_antidiagonal.mp hs] using add_dvd_sum_cubes a b, hn⟩
  have hinj : Set.InjOn code
      (↑((Finset.HasAntidiagonal.antidiagonal n).filter (fun p : ℕ × ℕ => p.1 ∈ cubeSet ∧ p.2 ∈ cubeSet))) := by
    rintro ⟨x, y⟩ hp ⟨z, w⟩ hq hcode
    obtain ⟨hp, ⟨a, rfl⟩, ⟨b, rfl⟩⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq, ⟨c, rfl⟩, ⟨d, rfl⟩⟩ := Finset.mem_filter.mp hq
    rw [code_cubes, code_cubes] at hcode
    have hs : a + b = c + d := congrArg Prod.fst hcode
    have ho : (a ≤ b) ↔ (c ≤ d) := by
      have h := congrArg Prod.snd hcode
      simpa only [decide_eq_decide] using h
    have hc : a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3 :=
      (Finset.HasAntidiagonal.mem_antidiagonal.mp hp).trans (Finset.HasAntidiagonal.mem_antidiagonal.mp hq).symm
    rcases same_sum_cubes hs hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h1, h2]
    · have heq : a = b := by omega
      simp_all
  simpa only [Finset.card_product, Finset.card_univ, Fintype.card_bool, Nat.mul_comm] using
    hcard hmap hinj

theorem cube_discriminant_identity (a b : ℤ) :
    (a + b) * ((a + b) ^ 2 + 3 * (a - b) ^ 2) = 4 * (a ^ 3 + b ^ 3) := by
  ring

theorem sumRep_zero : sumRep cubeSet 0 = 1 := by
  classical
  have hc : 0 ∈ cubeSet := ⟨0, by norm_num⟩
  simp [sumRep_def, Finset.filter_singleton, hc]


/-- The exact divisor-and-square condition for an unordered sum of two cubes. -/
def Admissible (n d : ℕ) : Prop :=
  ∃ t : ℕ, t ≤ d ∧ d % 2 = t % 2 ∧ d * (d ^ 2 + 3 * t ^ 2) = 4 * n

theorem admissible_iff_sum (n d : ℕ) :
    Admissible n d ↔ ∃ a b : ℕ, a ≤ b ∧ a + b = d ∧ a ^ 3 + b ^ 3 = n := by
  constructor
  · rintro ⟨t, htd, hpar, heq⟩
    let a := (d - t) / 2
    let b := (d + t) / 2
    have hab : a + b = d := by dsimp [a, b]; omega
    have hba : a + t = b := by dsimp [a, b]; omega
    refine ⟨a, b, by omega, hab, ?_⟩
    have hidentity : d * (d ^ 2 + 3 * t ^ 2) = 4 * (a ^ 3 + b ^ 3) := by
      rw [← hab, ← hba]
      ring
    omega
  · rintro ⟨a, b, hab, rfl, hn⟩
    refine ⟨b - a, by omega, by omega, ?_⟩
    have hba : a + (b - a) = b := by omega
    calc
      (a + b) * ((a + b) ^ 2 + 3 * (b - a) ^ 2) = 4 * (a ^ 3 + b ^ 3) := by
        rw [← hba]
        simp only [Nat.add_sub_cancel_left]
        ring
      _ = 4 * n := by rw [hn]

theorem admissible_sum (a b : ℕ) : Admissible (a ^ 3 + b ^ 3) (a + b) := by
  rw [admissible_iff_sum]
  rcases le_total a b with h | h
  · exact ⟨a, b, h, rfl, rfl⟩
  · exact ⟨b, a, h, Nat.add_comm _ _, Nat.add_comm _ _⟩

theorem Admissible.dvd {n d : ℕ} (h : Admissible n d) : d ∣ n := by
  obtain ⟨a, b, _, rfl, rfl⟩ := (admissible_iff_sum n d).mp h
  exact add_dvd_sum_cubes a b

theorem Admissible.bounds {n d : ℕ} (h : Admissible n d) : n ≤ d ^ 3 ∧ d ^ 3 ≤ 4 * n := by
  obtain ⟨t, htd, _, heq⟩ := h
  have ht2 : t ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left htd 2
  have hmul := Nat.mul_le_mul_left d ht2
  constructor <;> nlinarith

open scoped Classical in
/-- Only those divisors that satisfy the global square condition are retained. -/
noncomputable def admissibleDivisors (n : ℕ) : Finset ℕ :=
  n.divisors.filter (Admissible n)

theorem mem_admissibleDivisors {n d : ℕ} (hn : n ≠ 0) :
    d ∈ admissibleDivisors n ↔ Admissible n d := by
  classical
  simp only [admissibleDivisors, Finset.mem_filter, Nat.mem_divisors]
  exact ⟨fun h => h.2, fun h => ⟨⟨h.dvd, hn⟩, h⟩⟩

theorem sumRep_le_twice_admissibleDivisors {n : ℕ} (hn : n ≠ 0) :
    sumRep cubeSet n ≤ 2 * (admissibleDivisors n).card := by
  classical
  rw [sumRep_def]
  have hcard := Finset.card_le_card_of_injOn (s := (Finset.HasAntidiagonal.antidiagonal n).filter
      (fun p : ℕ × ℕ => p.1 ∈ cubeSet ∧ p.2 ∈ cubeSet))
    (t := ((admissibleDivisors n) ×ˢ (Finset.univ : Finset Bool))) code
  have hmap : Set.MapsTo code
      (↑((Finset.HasAntidiagonal.antidiagonal n).filter (fun p : ℕ × ℕ => p.1 ∈ cubeSet ∧ p.2 ∈ cubeSet)))
      (↑(((admissibleDivisors n) ×ˢ (Finset.univ : Finset Bool)))) := by
    rintro ⟨x, y⟩ hp
    obtain ⟨hs, ⟨a, rfl⟩, ⟨b, rfl⟩⟩ := Finset.mem_filter.mp hp
    rw [code_cubes]
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true]
    rw [mem_admissibleDivisors hn]
    simpa only [Finset.HasAntidiagonal.mem_antidiagonal.mp hs] using admissible_sum a b
  have hinj : Set.InjOn code
      (↑((Finset.HasAntidiagonal.antidiagonal n).filter (fun p : ℕ × ℕ => p.1 ∈ cubeSet ∧ p.2 ∈ cubeSet))) := by
    rintro ⟨x, y⟩ hp ⟨z, w⟩ hq hcode
    obtain ⟨hp, ⟨a, rfl⟩, ⟨b, rfl⟩⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq, ⟨c, rfl⟩, ⟨d, rfl⟩⟩ := Finset.mem_filter.mp hq
    rw [code_cubes, code_cubes] at hcode
    have hs : a + b = c + d := congrArg Prod.fst hcode
    have ho : (a ≤ b) ↔ (c ≤ d) := by
      have h := congrArg Prod.snd hcode
      simpa only [decide_eq_decide] using h
    have hc : a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3 :=
      (Finset.HasAntidiagonal.mem_antidiagonal.mp hp).trans (Finset.HasAntidiagonal.mem_antidiagonal.mp hq).symm
    rcases same_sum_cubes hs hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h1, h2]
    · have heq : a = b := by omega
      simp_all
  simpa only [Finset.card_product, Finset.card_univ, Fintype.card_bool, Nat.mul_comm] using
    hcard hmap hinj

theorem admissibleDivisors_card_le_sumRep {n : ℕ} (hn : n ≠ 0) :
    (admissibleDivisors n).card ≤ sumRep cubeSet n := by
  classical
  rw [sumRep_def]
  apply Finset.card_le_card_of_surjOn
    (fun p : ℕ × ℕ => Nat.floorRoot 3 p.1 + Nat.floorRoot 3 p.2)
  intro d hd
  obtain ⟨a, b, _, hab, hc⟩ := (admissible_iff_sum n d).mp
    ((mem_admissibleDivisors hn).mp hd)
  refine ⟨(a ^ 3, b ^ 3), ?_, ?_⟩
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
    exact ⟨hc, ⟨a, rfl⟩, ⟨b, rfl⟩⟩
  · simpa only [Nat.floorRoot_pow_self (by decide : 3 ≠ 0)] using hab

theorem sumRep_isBigO_admissibleDivisors :
    (fun n : ℕ => (sumRep cubeSet n : ℝ)) =O[atTop]
      (fun n : ℕ => ((admissibleDivisors n).card : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound 2
  refine Filter.eventually_atTop.mpr ⟨1, ?_⟩
  intro n hn
  simp only [Real.norm_eq_abs, Nat.abs_cast]
  exact_mod_cast sumRep_le_twice_admissibleDivisors (by omega : n ≠ 0)

theorem admissibleDivisors_isBigO_sumRep :
    (fun n : ℕ => ((admissibleDivisors n).card : ℝ)) =O[atTop]
      (fun n : ℕ => (sumRep cubeSet n : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound 1
  refine Filter.eventually_atTop.mpr ⟨1, ?_⟩
  intro n hn
  simp only [Real.norm_eq_abs, Nat.abs_cast, one_mul]
  exact_mod_cast admissibleDivisors_card_le_sumRep (by omega : n ≠ 0)

/-- The conjecture is exactly the polylogarithmic bound for the globally
admissible divisors, rather than for all divisors. -/
theorem polylog_iff_admissibleDivisors (C : ℕ) :
    ((fun n : ℕ => (sumRep cubeSet n : ℝ)) =O[atTop]
      (fun n : ℕ => (Real.log n) ^ C)) ↔
    ((fun n : ℕ => ((admissibleDivisors n).card : ℝ)) =O[atTop]
      (fun n : ℕ => (Real.log n) ^ C)) := by
  exact ⟨fun h => admissibleDivisors_isBigO_sumRep.trans h,
    fun h => sumRep_isBigO_admissibleDivisors.trans h⟩

end Erdos829.Arithmetic
