import Submission.Kernel

/-!
# The local arithmetic kernel of a prime

For a finite family of distinct positive natural numbers, this file constructs signs and a
finite-valued ultrametric similarity which simultaneously describe the valuations of pairwise
sums and differences.  The diagonal is filled in by a finite dominating sum, not by the
valuation of zero.
-/

namespace SumPrime

open scoped BigOperators

private theorem intVal_neg (p : ℕ) (z : ℤ) :
    padicValInt p (-z) = padicValInt p z := by
  simp [padicValInt]

private theorem intVal_sub_comm (p : ℕ) (x y : ℤ) :
    padicValInt p (x - y) = padicValInt p (y - x) := by
  rw [← neg_sub y x, intVal_neg]

private theorem intVal_add_min {p : ℕ} [Fact p.Prime] (x y : ℤ)
    (hxy : x + y ≠ 0) :
    min (padicValInt p x) (padicValInt p y) ≤ padicValInt p (x + y) := by
  have h := padicValRat.min_le_padicValRat_add (p := p)
    (q := (x : ℚ)) (r := (y : ℚ)) (by exact_mod_cast hxy)
  rw [← Int.cast_add, padicValRat.of_int, padicValRat.of_int,
    padicValRat.of_int] at h
  exact_mod_cast h

private theorem intVal_add_eq_min {p : ℕ} [Fact p.Prime] (x y : ℤ)
    (hxy : x + y ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hv : padicValInt p x ≠ padicValInt p y) :
    padicValInt p (x + y) = min (padicValInt p x) (padicValInt p y) := by
  have h := padicValRat.add_eq_min (p := p) (q := (x : ℚ)) (r := (y : ℚ))
    (by exact_mod_cast hxy) (by exact_mod_cast hx) (by exact_mod_cast hy)
    (by
      intro h
      apply hv
      have h' : (padicValInt p x : ℤ) = padicValInt p y := by simpa only [padicValRat.of_int] using h
      exact_mod_cast h')
  rw [← Int.cast_add, padicValRat.of_int, padicValRat.of_int,
    padicValRat.of_int] at h
  exact_mod_cast h

private theorem intVal_sub_triangle {p : ℕ} [Fact p.Prime] (x y z : ℤ)
    (hxz : x ≠ z) :
    min (padicValInt p (x - y)) (padicValInt p (y - z)) ≤
      padicValInt p (x - z) := by
  simpa only [sub_add_sub_cancel] using
    intVal_add_min (p := p) (x - y) (y - z) (by
      simpa only [sub_add_sub_cancel, sub_ne_zero] using hxz)

private theorem intVal_scale {p : ℕ} [hp : Fact p.Prime] (n : ℕ) (x : ℤ)
    (hx : x ≠ 0) :
    padicValInt p ((p : ℤ) ^ n * x) = n + padicValInt p x := by
  rw [padicValInt.mul (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)) hx,
    ← Nat.cast_pow, padicValInt.of_nat, padicValNat.prime_pow]

private theorem intVal_sign (p : ℕ) (s x : ℤ) (hs : s = 1 ∨ s = -1) :
    padicValInt p (s * x) = padicValInt p x := by
  rcases hs with rfl | rfl <;> simp [intVal_neg]

private theorem intVal_signed_pair (p : ℕ) (s t x y : ℤ)
    (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    (padicValInt p (x + y) =
      if s = t then padicValInt p (s * x + t * y)
      else padicValInt p (s * x - t * y)) ∧
    (padicValInt p (x - y) =
      if s = t then padicValInt p (s * x - t * y)
      else padicValInt p (s * x + t * y)) := by
  by_cases h : s = t
  · subst t
    simp only [ite_true, ← mul_add, ← mul_sub, intVal_sign p s _ hs]
    exact ⟨trivial, trivial⟩
  · have hneg : t = -s := by rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> omega
    have hadd : s * x - t * y = s * (x + y) := by rw [hneg]; ring
    have hsub : s * x + t * y = s * (x - y) := by rw [hneg]; ring
    simp only [if_neg h, hadd, hsub, intVal_sign p s _ hs]
    exact ⟨trivial, trivial⟩

/-- Representatives for nonzero residues modulo sign.  At two we use the class `1 mod 4`. -/
private def GoodResidue (p : ℕ) (z : ℤ) : Prop :=
  if p = 2 then z % 4 = 1 else 0 < z % (p : ℤ) ∧ 2 * (z % (p : ℤ)) < (p : ℤ)

private theorem exists_good_sign (p : ℕ) (hp : p.Prime) (u : ℤ)
    (hu : ¬(p : ℤ) ∣ u) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ GoodResidue p (s * u) := by
  by_cases hp2 : p = 2
  · subst p
    have hu2 : u % 2 ≠ 0 := fun h => hu (Int.dvd_iff_emod_eq_zero.mpr h)
    by_cases h : u % 4 = 1
    · exact ⟨1, Or.inl rfl, by simpa [GoodResidue] using h⟩
    · refine ⟨-1, Or.inr rfl, ?_⟩
      simp only [GoodResidue, ite_true, neg_one_mul]
      omega
  · have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
    have hr0 : 0 ≤ u % (p : ℤ) := Int.emod_nonneg _ (ne_of_gt hp0)
    have hrp : u % (p : ℤ) < p := Int.emod_lt_of_pos _ hp0
    have hrne : u % (p : ℤ) ≠ 0 := fun h => hu (Int.dvd_iff_emod_eq_zero.mpr h)
    have hpodd : (p : ℤ) % 2 = 1 := by
      exact_mod_cast hp.eq_two_or_odd.resolve_left hp2
    by_cases h : 2 * (u % (p : ℤ)) < (p : ℤ)
    · exact ⟨1, Or.inl rfl, by simp only [one_mul, GoodResidue, if_neg hp2]; omega⟩
    · refine ⟨-1, Or.inr rfl, ?_⟩
      have hneg : (-u) % (p : ℤ) = (p : ℤ) - u % (p : ℤ) := by
        rw [Int.neg_emod, if_neg hu]
        simp
      simp only [neg_one_mul, GoodResidue, if_neg hp2, hneg]
      omega

private theorem good_sum {p : ℕ} [Fact p.Prime] {x y : ℤ}
    (hx : GoodResidue p x) (hy : GoodResidue p y) :
    x + y ≠ 0 ∧ padicValInt p (x + y) = (if p = 2 then 1 else 0) := by
  by_cases hp2 : p = 2
  · subst p
    simp only [GoodResidue, ite_true] at hx hy ⊢
    have hmod : (x + y) % 4 = 2 := by omega
    have hne : x + y ≠ 0 := by intro h; rw [h] at hmod; norm_num at hmod
    have hd : (2 : ℤ) ^ 1 ∣ x + y := by
      norm_num only [pow_one]
      rw [Int.dvd_iff_emod_eq_zero]
      omega
    have hnd : ¬(2 : ℤ) ^ 2 ∣ x + y := by
      norm_num only [Int.reducePow]
      rw [Int.dvd_iff_emod_eq_zero, hmod]
      norm_num
    have hlo : 1 ≤ padicValInt 2 (x + y) :=
      ((padicValInt_dvd_iff 1 (x + y)).mp hd).resolve_left hne
    have hhi : ¬2 ≤ padicValInt 2 (x + y) := fun h =>
      hnd ((padicValInt_dvd_iff 2 (x + y)).mpr (Or.inr h))
    exact ⟨hne, by omega⟩
  · simp only [GoodResidue, if_neg hp2] at hx hy ⊢
    have hmod : (x + y) % (p : ℤ) = x % (p : ℤ) + y % (p : ℤ) := by
      rw [Int.add_emod, Int.emod_eq_of_lt] <;> omega
    have hnd : ¬(p : ℤ) ∣ x + y := by
      rw [Int.dvd_iff_emod_eq_zero, hmod]
      omega
    exact ⟨fun h => hnd (h ▸ dvd_zero _), padicValInt.eq_zero_of_not_dvd hnd⟩

private theorem good_sub_lower {p : ℕ} [Fact p.Prime] {x y : ℤ}
    (hx : GoodResidue p x) (hy : GoodResidue p y) (hne : x ≠ y) :
    (if p = 2 then 1 else 0) ≤ padicValInt p (x - y) := by
  by_cases hp2 : p = 2
  · subst p
    simp only [GoodResidue, ite_true] at hx hy ⊢
    have hd : (2 : ℤ) ^ 1 ∣ x - y := by
      norm_num only [pow_one]
      rw [Int.dvd_iff_emod_eq_zero]
      omega
    exact ((padicValInt_dvd_iff 1 (x - y)).mp hd).resolve_left (sub_ne_zero.mpr hne)
  · simp [hp2]


private theorem exists_ultra_completion {ι : Type*} [Fintype ι]
    (d : ι → ι → ℝ) (hsymm : ∀ i j, d i j = d j i)
    (hnonneg : ∀ i j, 0 ≤ d i j)
    (htri : ∀ i j k, i ≠ j → i ≠ k → k ≠ j → min (d i k) (d k j) ≤ d i j) :
    ∃ q : ι → ι → ℝ, Ultra q ∧ ∀ i j, i ≠ j → q i j = d i j := by
  classical
  let D : ℝ := ∑ i, ∑ j, d i j
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hnonneg i j
  have hle : ∀ i j, d i j ≤ D := by
    intro i j
    exact (Finset.single_le_sum (fun k _ => hnonneg i k) (Finset.mem_univ j)).trans
      (Finset.single_le_sum
        (fun k _ => Finset.sum_nonneg fun l _ => hnonneg k l) (Finset.mem_univ i))
  let q : ι → ι → ℝ := fun i j => if i = j then D else d i j
  have hqle : ∀ i j, q i j ≤ D := by
    intro i j
    by_cases hij : i = j <;> simp [q, hij, hle]
  refine ⟨q, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i j
    by_cases hij : i = j
    · subst j; rfl
    · simp only [q, if_neg hij, if_neg (Ne.symm hij), hsymm i j]
  · intro i j
    by_cases hij : i = j <;> simp [q, hij, hD, hnonneg]
  · intro i j
    simpa only [q, ite_true] using hqle i j
  · intro i j k
    by_cases hij : i = j
    · subst j
      exact (min_le_left _ _).trans (by simpa only [q, ite_true] using hqle i k)
    by_cases hik : i = k
    · subst k
      exact min_le_right _ _
    by_cases hkj : k = j
    · subst k
      exact min_le_left _ _
    simpa only [q, if_neg hij, if_neg hik, if_neg hkj] using htri i j k hij hik hkj
  · intro i j hij
    exact if_neg hij

private theorem exists_shell_ultra {ι : Type*} [Fintype ι]
    {p : ℕ} [Fact p.Prime] (t : ι → ℕ) (b : ι → ℤ) (δ : ℕ)
    (hne : ∀ i j, i ≠ j → t i = t j → b i ≠ b j)
    (hlower : ∀ i j, i ≠ j → t i = t j → δ ≤ padicValInt p (b i - b j)) :
    ∃ q : ι → ι → ℝ, Ultra q ∧
      ∀ i j, i ≠ j → q i j =
        if t i = t j then (padicValInt p (b i - b j) : ℝ) - (δ : ℝ) else 0 := by
  classical
  let d : ι → ι → ℝ := fun i j =>
    if i = j then 0 else
      if t i = t j then (padicValInt p (b i - b j) : ℝ) - (δ : ℝ) else 0
  have hnonneg : ∀ i j, 0 ≤ d i j := by
    intro i j
    by_cases hij : i = j
    · simp [d, hij]
    by_cases ht : t i = t j
    · simp only [d, if_neg hij, if_pos ht]
      exact sub_nonneg.mpr (by exact_mod_cast hlower i j hij ht)
    · simp [d, hij, ht]
  have hsymm : ∀ i j, d i j = d j i := by
    intro i j
    by_cases hij : i = j
    · subst j; rfl
    by_cases ht : t i = t j
    · simp only [d, if_neg hij, if_neg (Ne.symm hij), if_pos ht, if_pos ht.symm,
        intVal_sub_comm p (b i) (b j)]
    · simp [d, hij, (Ne.symm hij), ht, Ne.symm ht]
  have htri : ∀ i j k, i ≠ j → i ≠ k → k ≠ j →
      min (d i k) (d k j) ≤ d i j := by
    intro i j k hij hik hkj
    by_cases htk : t i = t k
    · by_cases htj : t k = t j
      · have ht : t i = t j := htk.trans htj
        simp only [d, if_neg hij, if_neg hik, if_neg hkj,
          if_pos htk, if_pos htj, if_pos ht, min_sub_sub_right]
        apply sub_le_sub_right
        exact_mod_cast intVal_sub_triangle (p := p) (b i) (b k) (b j) (hne i j hij ht)
      · have hz : d k j = 0 := by simp [d, hkj, htj]
        exact (min_le_right _ _).trans (hz ▸ hnonneg i j)
    · have hz : d i k = 0 := by simp [d, hik, htk]
      exact (min_le_left _ _).trans (hz ▸ hnonneg i j)
  obtain ⟨q, hq, hqoff⟩ := exists_ultra_completion d hsymm hnonneg htri
  refine ⟨q, hq, ?_⟩
  intro i j hij
  simpa only [d, if_neg hij] using hqoff i j hij

/-- The part of the local sum and difference valuations independent of the chosen signs. -/
def primeBaseline {ι : Type*} (p : ℕ) (a : ι → ℕ) (i j : ι) : ℝ :=
  ((min (padicValNat p (a i)) (padicValNat p (a j)) : ℕ) : ℝ) +
    (if p = 2 then (1 : ℝ) else 0) *
      (if padicValNat p (a i) = padicValNat p (a j) then 1 else 0)

/-- Local arithmetic decomposition at a prime.  The similarity has a finite real diagonal;
no valuation of zero is used to define that diagonal.  The sum identity includes the diagonal,
whereas the difference identity is asserted only for distinct indices. -/
theorem exists_prime_kernel {ι : Type*} [Fintype ι]
    (a : ι → ℕ) (hpos : ∀ i, 0 < a i) (hinj : Function.Injective a)
    (p : ℕ) (hp : p.Prime) :
    ∃ (e : ι → ℝ) (q : ι → ι → ℝ),
      (∀ i, e i = 1 ∨ e i = -1) ∧ Ultra q ∧
      (∀ i j, (padicValNat p (a i + a j) : ℝ) =
        primeBaseline p a i j + cut e q i j) ∧
      (∀ i j, i ≠ j → (padicValInt p ((a i : ℤ) - (a j : ℤ)) : ℝ) =
        primeBaseline p a i j + if e i = e j then q i j else 0) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let t : ι → ℕ := fun i => padicValNat p (a i)
  let δ : ℕ := if p = 2 then 1 else 0
  let u : ι → ℤ := fun i => ((a i).divMaxPow p : ℤ)
  have hu : ∀ i, ¬(p : ℤ) ∣ u i := by
    intro i
    exact fun h => Nat.not_dvd_divMaxPow hp.one_lt (ne_of_gt (hpos i))
      (Int.natCast_dvd_natCast.mp h)
  choose s hs hg using fun i => exists_good_sign p hp (u i) (hu i)
  let b : ι → ℤ := fun i => s i * u i
  have hscale : ∀ i, (p : ℤ) ^ t i * u i = (a i : ℤ) := by
    intro i
    dsimp only [t, u]
    exact_mod_cast Nat.pow_padicValNat_mul_divMaxPow p (a i)
  have habs : ∀ i, (b i).natAbs = (a i).divMaxPow p := by
    intro i
    rcases hs i with hi | hi <;> simp [b, u, hi]
  have hbne : ∀ i j, i ≠ j → t i = t j → b i ≠ b j := by
    intro i j hij ht hb
    have huij : (a i).divMaxPow p = (a j).divMaxPow p := by
      simpa only [habs i, habs j] using congrArg Int.natAbs hb
    apply hij
    apply hinj
    calc
      a i = p ^ t i * (a i).divMaxPow p := (Nat.pow_padicValNat_mul_divMaxPow p (a i)).symm
      _ = p ^ t j * (a j).divMaxPow p := by rw [ht, huij]
      _ = a j := Nat.pow_padicValNat_mul_divMaxPow p (a j)
  have hbsum : ∀ i j, padicValInt p (b i + b j) = δ := by
    intro i j
    exact (good_sum (hg i) (hg j)).2
  have hunit : ∀ i j,
      (padicValInt p (u i + u j) =
        if s i = s j then δ else padicValInt p (b i - b j)) ∧
      (padicValInt p (u i - u j) =
        if s i = s j then padicValInt p (b i - b j) else δ) := by
    intro i j
    have h := intVal_signed_pair p (s i) (s j) (u i) (u j) (hs i) (hs j)
    change
      (padicValInt p (u i + u j) =
        if s i = s j then padicValInt p (b i + b j) else padicValInt p (b i - b j)) ∧
      (padicValInt p (u i - u j) =
        if s i = s j then padicValInt p (b i - b j) else padicValInt p (b i + b j)) at h
    simpa only [hbsum i j] using h
  have hane : ∀ i, (a i : ℤ) ≠ 0 := fun i => by exact_mod_cast ne_of_gt (hpos i)
  have hsumne : ∀ i j, (a i : ℤ) + (a j : ℤ) ≠ 0 := by
    intro i j
    exact_mod_cast ne_of_gt (add_pos (hpos i) (hpos j))
  have hdiffne : ∀ i j, i ≠ j → (a i : ℤ) - (a j : ℤ) ≠ 0 := by
    intro i j hij
    apply sub_ne_zero.mpr
    intro h
    exact hij (hinj (by exact_mod_cast h))
  have hsum_same : ∀ i j, t i = t j →
      padicValNat p (a i + a j) =
        t i + if s i = s j then δ else padicValInt p (b i - b j) := by
    intro i j ht
    have hf : (p : ℤ) ^ t i * (u i + u j) = (a i : ℤ) + (a j : ℤ) := by
      rw [mul_add, hscale i, ht, hscale j]
    have hun : u i + u j ≠ 0 := by
      intro h
      apply hsumne i j
      rw [← hf, h, mul_zero]
    have hv := intVal_scale (p := p) (t i) (u i + u j) hun
    rw [hf, (hunit i j).1] at hv
    simpa only [← Nat.cast_add, padicValInt.of_nat] using hv
  have hdiff_same : ∀ i j, i ≠ j → t i = t j →
      padicValInt p ((a i : ℤ) - (a j : ℤ)) =
        t i + if s i = s j then padicValInt p (b i - b j) else δ := by
    intro i j hij ht
    have hf : (p : ℤ) ^ t i * (u i - u j) = (a i : ℤ) - (a j : ℤ) := by
      rw [mul_sub, hscale i, ht, hscale j]
    have hun : u i - u j ≠ 0 := by
      intro h
      apply hdiffne i j hij
      rw [← hf, h, mul_zero]
    have hv := intVal_scale (p := p) (t i) (u i - u j) hun
    rwa [hf, (hunit i j).2] at hv
  have hsum_cross : ∀ i j, t i ≠ t j →
      padicValNat p (a i + a j) = min (t i) (t j) := by
    intro i j ht
    have hv := intVal_add_eq_min (p := p) (a i : ℤ) (a j : ℤ)
      (hsumne i j) (hane i) (hane j)
      (by simpa only [padicValInt.of_nat] using ht)
    simpa only [← Nat.cast_add, padicValInt.of_nat] using hv
  have hdiff_cross : ∀ i j, i ≠ j → t i ≠ t j →
      padicValInt p ((a i : ℤ) - (a j : ℤ)) = min (t i) (t j) := by
    intro i j hij ht
    have hv := intVal_add_eq_min (p := p) (a i : ℤ) (-(a j : ℤ))
      (by simpa only [sub_eq_add_neg] using hdiffne i j hij)
      (hane i) (neg_ne_zero.mpr (hane j))
      (by simpa only [intVal_neg, padicValInt.of_nat] using ht)
    simpa only [← sub_eq_add_neg, intVal_neg, padicValInt.of_nat] using hv
  obtain ⟨q, hq, hqoff⟩ := exists_shell_ultra (p := p) t b δ hbne
    (fun i j hij ht => good_sub_lower (hg i) (hg j) (hbne i j hij ht))
  let e : ι → ℝ := fun i => (s i : ℝ)
  have hesign : ∀ i, e i = 1 ∨ e i = -1 := by
    intro i
    rcases hs i with hi | hi
    · exact Or.inl (by simp [e, hi])
    · exact Or.inr (by simp [e, hi])
  have heq : ∀ i j, e i = e j ↔ s i = s j := by
    intro i j
    exact Int.cast_inj
  have hbase : ∀ i j, primeBaseline p a i j =
      ((min (t i) (t j) : ℕ) : ℝ) + (δ : ℝ) * (if t i = t j then 1 else 0) := by
    intro i j
    by_cases hp2 : p = 2 <;> simp [primeBaseline, t, δ, hp2]
  refine ⟨e, q, hesign, hq, ?_, ?_⟩
  · intro i j
    rw [hbase i j]
    by_cases ht : t i = t j
    · rw [if_pos ht, min_eq_left (le_of_eq ht), mul_one]
      by_cases hsij : s i = s j
      · have he : e i = e j := (heq i j).mpr hsij
        rw [cut, if_pos he, add_zero, hsum_same i j ht, if_pos hsij, Nat.cast_add]
      · have he : e i ≠ e j := fun h => hsij ((heq i j).mp h)
        have hij : i ≠ j := fun h => hsij (congrArg s h)
        rw [cut, if_neg he, hqoff i j hij, if_pos ht,
          hsum_same i j ht, if_neg hsij, Nat.cast_add]
        ring
    · have hij : i ≠ j := fun h => ht (congrArg t h)
      have hq0 : q i j = 0 := by rw [hqoff i j hij, if_neg ht]
      rw [if_neg ht, mul_zero, add_zero, hsum_cross i j ht]
      simp [cut, hq0]
  · intro i j hij
    rw [hbase i j]
    by_cases ht : t i = t j
    · rw [if_pos ht, min_eq_left (le_of_eq ht), mul_one]
      by_cases hsij : s i = s j
      · have he : e i = e j := (heq i j).mpr hsij
        rw [if_pos he, hqoff i j hij, if_pos ht,
          hdiff_same i j hij ht, if_pos hsij, Nat.cast_add]
        ring
      · have he : e i ≠ e j := fun h => hsij ((heq i j).mp h)
        rw [if_neg he, add_zero, hdiff_same i j hij ht, if_neg hsij, Nat.cast_add]
    · have hq0 : q i j = 0 := by rw [hqoff i j hij, if_neg ht]
      rw [if_neg ht, mul_zero, add_zero, hdiff_cross i j hij ht]
      simp [hq0]

end SumPrime
