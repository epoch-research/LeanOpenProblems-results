import Submission.Proof.W31.TreeBridge

/-!
# Omitting one marker from the ordinary Rosser main

A multiple of `q` in the passed support is a single positive product `q * n`,
not one term for each ordering of its factors. This bounds the cost of erasing
that part of the independent main, without cancellation. At a lower root,
erasing a *prime* from the Boolean pool gives exactly this divisibility mask.
-/

namespace Pass31

open Finset Real
open scoped ArithmeticFunction.Moebius

/-- Bound the reciprocal mass of the multiples of `q` in a positive integer support.
The quotients lie in `[1, ⌊E⌋₊ / q]`; this interval may be empty. -/
private theorem reciprocal_mass_dvd_le {S : Finset ℕ} {E : ℝ} (hE : 1 ≤ E)
    (hS : S ⊆ Icc 1 ⌊E⌋₊) {q : ℕ} (hq : 0 < q) :
    (∑ d ∈ S with q ∣ d, (d : ℝ)⁻¹) ≤ (1 + log E) / q := by
  let I := Icc 1 (⌊E⌋₊ / q)
  have hsub : S.filter (q ∣ ·) ⊆ I.image (q * ·) := by
    intro d hd
    obtain ⟨hdS, n, rfl⟩ := mem_filter.mp hd
    obtain ⟨hpos, hle⟩ := mem_Icc.mp (hS hdS)
    exact mem_image.mpr ⟨n, mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left hpos,
      (Nat.le_div_iff_mul_le hq).mpr ((Nat.mul_comm n q).le.trans hle)⟩, rfl⟩
  calc
    _ ≤ ∑ d ∈ I.image (q * ·), (d : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = (∑ n ∈ I, (n : ℝ)⁻¹) / q := by
      rw [sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hq h), sum_div]
      simp only [Nat.cast_mul, mul_inv_rev, div_eq_mul_inv]
    _ ≤ (∑ n ∈ Icc 1 ⌊E⌋₊, (n : ℝ)⁻¹) / q := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.div_le_self ..))
        fun _ _ _ => by positivity
    _ ≤ _ := div_le_div_of_nonneg_right (by simpa only [harmonic_eq_sum_Icc,
      Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using harmonic_floor_le_one_add_log E hE)
      (Nat.cast_nonneg _)

/-- Removing paths with product divisible by `q` costs at most `(1 + log E)/q`
for any coefficients bounded in absolute value by one on the paths. -/
theorem abs_weighted_sum_omit_dvd_sub_le {s : State} (hE : 1 ≤ s.E) {q : ℕ} (hq : 0 < q)
    (a : List ℕ → ℝ) (ha : ∀ ps ∈ s.paths, |a ps| ≤ 1) :
    |(∑ ps ∈ s.paths with ¬q ∣ ps.prod, a ps / ps.prod) -
      ∑ ps ∈ s.paths, a ps / ps.prod| ≤ (1 + log s.E) / q := by
  rw [abs_sub_comm, ← sum_filter_add_sum_filter_not s.paths (fun ps => q ∣ ps.prod)
    (fun ps => a ps / ps.prod), add_sub_cancel_right]
  calc
    _ ≤ ∑ ps ∈ s.paths with q ∣ ps.prod, |a ps / ps.prod| := abs_sum_le_sum_abs ..
    _ ≤ ∑ ps ∈ s.paths with q ∣ ps.prod, (ps.prod : ℝ)⁻¹ := by
      refine sum_le_sum fun ps hp => ?_
      rw [abs_div, abs_of_nonneg (Nat.cast_nonneg ps.prod : (0 : ℝ) ≤ ps.prod), ← one_div]
      exact div_le_div_of_nonneg_right (ha ps (mem_filter.mp hp).1) (Nat.cast_nonneg _)
    _ = ∑ d ∈ s.pathProducts with q ∣ d, (d : ℝ)⁻¹ := by simp only [sum_filter, sum_pathProducts]
    _ ≤ _ := by
      apply reciprocal_mass_dvd_le hE _ hq
      intro d hd
      obtain ⟨ps, hps, rfl⟩ := mem_image.mp hd
      have h := mem_paths.mp hps
      exact mem_Icc.mpr ⟨h.prod_pos, Nat.le_floor (h.prod_le hE)⟩

/-- The omitted ordinary signed main versus the full main, in either phase. -/
theorem abs_signed_main_omit_dvd_sub_le {s : State} (hs : s.Good) {q : ℕ} (hq : 0 < q) :
    |(∑ ps ∈ s.paths with ¬q ∣ ps.prod, (-1 : ℝ)^ps.length / ps.prod) -
      ∑ ps ∈ s.paths, (-1 : ℝ)^ps.length / ps.prod| ≤ (1 + log s.E) / q :=
  abs_weighted_sum_omit_dvd_sub_le ((Nat.one_le_cast.mpr (one_le_two.trans hs.1)).trans hs.2) hq
    _ (fun ps _ => (abs_neg_one_pow ps.length).le)

/-- On prime paths, erasing a prime label is the arithmetic nondivisibility test. -/
theorem Passes.notMem_toFinset_iff_not_dvd_prod {s : State} {ps : List ℕ} (h : Passes s ps)
    {q : ℕ} (hq : q.Prime) : q ∉ ps.toFinset ↔ ¬q ∣ ps.prod := by
  rw [List.mem_toFinset]
  exact not_congr ⟨List.dvd_prod, mem_list_primes_of_dvd_prod hq.prime
    (fun _ hp => (h.prime _ hp).prime)⟩

/-- Product reindexing of a masked signed row sum. In particular `f d = 1 / d`
gives the restricted independent main exactly as a sum of `μ d / d`. -/
theorem signed_sum_omit_eq_pathProducts (s : State) (q : ℕ) (f : ℕ → ℝ) :
    (∑ ps ∈ s.paths with ¬q ∣ ps.prod, (-1 : ℝ)^ps.length * f ps.prod) =
      ∑ d ∈ s.pathProducts with ¬q ∣ d, (μ d : ℝ) * f d := by
  simp only [sum_filter, sum_pathProducts]
  apply sum_congr rfl
  intro ps hps
  have h := mem_paths.mp hps
  have hlen := (Nat.primeFactorsList_unique rfl h.prime).length_eq
  simp only [ArithmeticFunction.moebius_apply_of_squarefree h.squarefree_prod,
    ArithmeticFunction.cardFactors_apply, ← hlen, Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- The independent main with the same arithmetic mask used to pool actual rows. -/
theorem signed_main_omit_eq_pathProducts (s : State) (q : ℕ) :
    (∑ ps ∈ s.paths with ¬q ∣ ps.prod, (-1 : ℝ)^ps.length / ps.prod) =
      ∑ d ∈ s.pathProducts with ¬q ∣ d, (μ d : ℝ) / d := by
  simpa only [div_eq_mul_inv, one_mul] using signed_sum_omit_eq_pathProducts s q (fun d => 1 / d)

namespace TreeBridge

open BuchstabTree18 (Node modulus)

variable {D : ℝ} {Z q : ℕ}

/-- Sorting the actual nodes for the erased pool gives precisely the nonmultiples
of the marker among the ordinary paths. No assumption `q < Z` is needed. -/
theorem map_sort_erase_support (hZD : (Z : ℝ)^2 ≤ D) (hq : q.Prime) :
    (ordinarySupport D ((primesBelow Z).erase q)).map sortPath =
      (root D Z).paths.filter fun ps => ¬q ∣ ps.prod := by
  have hfit : Fits ((primesBelow Z).erase q) D Z := by
    intro p hp
    obtain ⟨hpr, hlt⟩ := mem_primesBelow.mp (mem_of_mem_erase hp)
    exact ⟨hpr, hlt, (pow_le_pow_left₀ (Nat.cast_nonneg p) (Nat.cast_le.mpr hlt.le) 2).trans hZD⟩
  rw [map_sort_support hfit, poolPaths]
  apply filter_congr
  intro ps hps
  have h := mem_paths.mp hps
  rw [subset_erase, and_iff_right (toFinset_subset_primesBelow h), h.notMem_toFinset_iff_not_dvd_prod hq]

/-- The common integer support for pooling rows, including `d = 1`. -/
theorem image_modulus_erase_support (hZD : (Z : ℝ)^2 ≤ D) (hq : q.Prime) :
    (ordinarySupport D ((primesBelow Z).erase q)).image modulus =
      (root D Z).pathProducts.filter fun d => ¬q ∣ d := by
  rw [State.pathProducts, filter_image, ← map_sort_erase_support hZD hq]
  ext d; simp [mem_image, mem_map]

private theorem primeFactors_modulus_erase {T : Node}
    (hT : T ∈ ordinarySupport D ((primesBelow Z).erase q)) : (modulus T).primeFactors = T :=
  Nat.primeFactors_prod fun _ hp =>
    (mem_primesBelow.mp (mem_of_mem_erase ((BuchstabTree18.mem_support.mp hT).1 hp))).1

/-- No multiplicities in the erased pool, irrespective of the level. -/
theorem modulus_injOn_erase_support (D : ℝ) (Z q : ℕ) :
    Set.InjOn modulus (ordinarySupport D ((primesBelow Z).erase q) : Set Node) := by
  intro T hT U hU he
  simpa only [primeFactors_modulus_erase hT, primeFactors_modulus_erase hU] using
    congrArg Nat.primeFactors he

/-- Reindex actual signed rows by `d`, without changing either their labels or
modulus. Use `f T _` for hit indicators, or `f _ d` for CRT counts. -/
theorem signed_sum_erase_support_eq_pathProducts (hZD : (Z : ℝ)^2 ≤ D) (hq : q.Prime)
    (f : Node → ℕ → ℝ) :
    (∑ T ∈ ordinarySupport D ((primesBelow Z).erase q), (-1 : ℝ)^T.card * f T (modulus T)) =
      ∑ d ∈ (root D Z).pathProducts with ¬q ∣ d, (μ d : ℝ) * f d.primeFactors d := by
  rw [← signed_sum_omit_eq_pathProducts, ← map_sort_erase_support hZD hq, sum_map]
  exact sum_congr rfl fun T hT => by
    simp only [sortPath_apply, length_sort, prod_sort, primeFactors_modulus_erase hT]

/-- The masked actual polynomial is a lower sieve for the erased prime pool.
`H` is the entire hit set: it may contain `q` and primes `p ≥ Z`. -/
theorem signed_sum_omit_le_sift (hZD : (Z : ℝ)^2 ≤ D) (hq : q.Prime) (H : Node) :
    (∑ d ∈ (root D Z).pathProducts with ¬q ∣ d,
      (μ d : ℝ) * (if d.primeFactors ⊆ H then 1 else 0)) ≤
      if Disjoint ((primesBelow Z).erase q) H then 1 else 0 := by
  rw [← signed_sum_erase_support_eq_pathProducts hZD hq (fun T _ => if T ⊆ H then 1 else 0),
    BuchstabTree18.rosser_defect _ H ⌊D⌋₊]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => BuchstabTree18.remaining_nonneg ..)

/-- The erased pool has the masked independent main, with the original level and endpoint. -/
theorem signed_main_erase_support_eq_omit (hZD : (Z : ℝ)^2 ≤ D) (hq : q.Prime) :
    (∑ T ∈ ordinarySupport D ((primesBelow Z).erase q), (-1 : ℝ)^T.card / modulus T) =
      ∑ ps ∈ (root D Z).paths with ¬q ∣ ps.prod, (-1 : ℝ)^ps.length / ps.prod := by
  rw [← map_sort_erase_support hZD hq, sum_map]
  simp only [sortPath_apply, length_sort, prod_sort]

/-- Independent main of the erased Boolean support versus the *full* `m(D,Z)`.
Only the reciprocal mass of the omitted terms enters the bound. -/
theorem abs_signed_main_erase_support_sub_le (hD : 1 ≤ D) (hZD : (Z : ℝ)^2 ≤ D) (hq : q.Prime) :
    |(∑ T ∈ ordinarySupport D ((primesBelow Z).erase q), (-1 : ℝ)^T.card / modulus T) -
      ∑ ps ∈ (root D Z).paths, (-1 : ℝ)^ps.length / ps.prod| ≤ (1 + log D) / q := by
  rw [signed_main_erase_support_eq_omit hZD hq]
  exact abs_weighted_sum_omit_dvd_sub_le (s := root D Z) hD hq.pos _
    (fun ps _ => (abs_neg_one_pow ps.length).le)

end TreeBridge
end Pass31
