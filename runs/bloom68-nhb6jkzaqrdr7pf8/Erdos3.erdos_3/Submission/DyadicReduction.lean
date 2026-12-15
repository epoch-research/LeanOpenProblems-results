import FormalConjecturesUtil

/-!
# Dyadic Reduction for Erdős Problem 3
-/

namespace Erdos3

open scoped BigOperators
open Filter

/-- A `Set ℕ` has a positive-step AP of length `k` if it contains `a + n * d` for all `n < k`
with `d > 0`. -/
def HasPosAP (S : Set ℕ) (k : ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ ∀ n < k, a + n * d ∈ S

lemma isAPOfLength_of_hasPosAP {A : Set ℕ} {k : ℕ} (h : HasPosAP A k) :
    ∃ S ⊆ A, S.IsAPOfLength k := by
  rcases h with ⟨a, d, hd, hmem⟩
  let f : ℕ → ℕ := fun n ↦ a + n * d
  have hinj : Function.Injective f := by
    intro x y hxy
    dsimp [f] at hxy
    have hxy' : x * d = y * d := Nat.add_left_cancel hxy
    exact Nat.eq_of_mul_eq_mul_right hd hxy'
  let S : Finset ℕ := (Finset.range k).image f
  refine ⟨(S : Set ℕ), ?_, a, d, ?_, ?_⟩
  · intro x hx
    simp only [S, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hx
    rcases hx with ⟨n, hn, rfl⟩
    exact hmem n hn
  · rw [ENat.card_eq_coe_natCard, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    simp only [S, Finset.card_image_of_injective _ hinj, Finset.card_range]
  · ext x
    simp only [S, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio,
      smul_eq_mul, f, Nat.cast_lt]
    aesop

/-- If `A` has no positive-step AP of length `k`, then the shifted dyadic slice
`{x ∈ Finset.range (2^m) | 2^m + x ∈ A}` also has no positive-step AP of length `k`. -/
lemma dyadicSlice_not_hasPosAP {A : Set ℕ} {k : ℕ} (hA : ¬ HasPosAP A k) (m : ℕ) :
    ¬ HasPosAP {x : ℕ | x < 2 ^ m ∧ 2 ^ m + x ∈ A} k := by
  rintro ⟨a, d, hd, hmem⟩
  apply hA
  refine ⟨2 ^ m + a, d, hd, fun n hn ↦ ?_⟩
  have h := (hmem n hn).2
  rwa [← Nat.add_assoc] at h

open Classical in
/-- The shifted dyadic slice `{x < 2^m | 2^m + x ∈ A}`. -/
noncomputable def dyadicSlice (A : Set ℕ) (m : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ m)).filter (fun x ↦ 2 ^ m + x ∈ A)

lemma sum_Ico_dyadic_le (A : Set ℕ) (m : ℕ) :
    (∑ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), A.indicator (fun x : ℕ ↦ 1 / (x : ℝ)) n) ≤
      ((dyadicSlice A m).card : ℝ) / (2 ^ m : ℝ) := by
  classical
  have hpow : 2 ^ (m + 1) = 0 + 2 ^ m + 2 ^ m := by ring
  have hshift :=
    Finset.sum_Ico_add' (fun n ↦ A.indicator (fun x : ℕ ↦ 1 / (x : ℝ)) n) 0 (2 ^ m) (2 ^ m)
  simp only [Nat.zero_add, Nat.Ico_zero_eq_range] at hpow hshift
  rw [hpow, ← hshift]
  calc
    (∑ x ∈ Finset.range (2 ^ m), A.indicator (fun y : ℕ ↦ 1 / (y : ℝ)) (x + 2 ^ m))
      = ∑ x ∈ dyadicSlice A m, (1 / ((2 ^ m + x : ℕ) : ℝ)) := by
        rw [dyadicSlice, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Nat.add_comm x (2 ^ m)]
        by_cases hx : 2 ^ m + x ∈ A <;> simp [hx]
    _ ≤ ∑ _x ∈ dyadicSlice A m, (1 / (2 ^ m : ℝ)) := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        gcongr
        exact_mod_cast Nat.le_add_right (2 ^ m) x
    _ = ((dyadicSlice A m).card : ℝ) / (2 ^ m : ℝ) := by
        simp [div_eq_mul_inv]

lemma sum_range_pow_two_le (A : Set ℕ) (M : ℕ) :
    (∑ n ∈ Finset.range (2 ^ M), A.indicator (fun x : ℕ ↦ 1 / (x : ℝ)) n) ≤
      ∑ m ∈ Finset.range M, ((dyadicSlice A m).card : ℝ) / (2 ^ m : ℝ) := by
  induction M with
  | zero =>
    by_cases h0 : 0 ∈ A <;> simp [h0]
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have hsplit : Finset.range (2 ^ (M + 1)) =
        Finset.range (2 ^ M) ∪ Finset.Ico (2 ^ M) (2 ^ (M + 1)) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range (2 ^ M)) (Finset.Ico (2 ^ M) (2 ^ (M + 1))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    exact add_le_add ih (sum_Ico_dyadic_le A M)

/-- If for a given `k`, there is a summable sequence `b : ℕ → ℝ` bounding `(S.card : ℝ) / 2^m`
for every `k`-AP-free subset `S ⊆ Finset.range (2^m)`, then every `A : Set ℕ` with divergent
harmonic sum contains an AP of length `k`. -/
theorem hasPosAP_of_summable_bound {A : Set ℕ} {k : ℕ}
    (hA : ¬ Summable fun a : A ↦ 1 / (a : ℝ))
    {b : ℕ → ℝ} (hb_nonneg : ∀ m, 0 ≤ b m) (hb_sum : Summable b)
    (hbound : ∀ (m : ℕ) (S : Finset ℕ), S ⊆ Finset.range (2 ^ m) →
      ¬ HasPosAP (S : Set ℕ) k → ((S.card : ℝ) / (2 ^ m : ℝ)) ≤ b m) :
    HasPosAP A k := by
  classical
  by_contra hno
  have hslice : ∀ m, ((dyadicSlice A m).card : ℝ) / (2 ^ m : ℝ) ≤ b m := by
    intro m
    apply hbound m (dyadicSlice A m) (by rw [dyadicSlice]; exact Finset.filter_subset _ _)
    intro hap
    apply dyadicSlice_not_hasPosAP hno m
    rcases hap with ⟨a, d, hd, hmem⟩
    refine ⟨a, d, hd, fun n hn ↦ ?_⟩
    have := hmem n hn
    simpa [dyadicSlice] using this
  have hdiv := (not_summable_subtype_iff_tendsto_sum_indicator
    (f := fun x : ℕ ↦ 1 / (x : ℝ)) (fun n ↦ by positivity)).mp hA
  have hdiv_pow : Tendsto (fun M : ℕ ↦
      ∑ n ∈ Finset.range (2 ^ M), A.indicator (fun x : ℕ ↦ 1 / (x : ℝ)) n) atTop atTop :=
    hdiv.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hle : ∀ M, (∑ n ∈ Finset.range (2 ^ M), A.indicator (fun x : ℕ ↦ 1 / (x : ℝ)) n) ≤
      ∑' m, b m := by
    intro M
    calc
      (∑ n ∈ Finset.range (2 ^ M), A.indicator (fun x : ℕ ↦ 1 / (x : ℝ)) n)
        ≤ ∑ m ∈ Finset.range M, ((dyadicSlice A m).card : ℝ) / (2 ^ m : ℝ) :=
          sum_range_pow_two_le A M
      _ ≤ ∑ m ∈ Finset.range M, b m := Finset.sum_le_sum (fun m _ ↦ hslice m)
      _ ≤ ∑' m, b m := hb_sum.sum_le_tsum (Finset.range M) (fun m _ ↦ hb_nonneg m)
  exact not_tendsto_atTop_of_tendsto_nhds (tendsto_const_nhds (x := ∑' m, b m))
    (tendsto_atTop_mono hle hdiv_pow)

/-- If for infinitely many `k`, there is a summable dyadic density bound for `k`-AP-free subsets
of `Finset.range (2^m)`, then `erdos_3` holds. -/
theorem erdos_3_of_frequently_summable_bound
    (h : ∃ᶠ k : ℕ in atTop, ∃ b : ℕ → ℝ, (∀ m, 0 ≤ b m) ∧ Summable b ∧
      ∀ (m : ℕ) (S : Finset ℕ), S ⊆ Finset.range (2 ^ m) →
        ¬ HasPosAP (S : Set ℕ) k → ((S.card : ℝ) / (2 ^ m : ℝ)) ≤ b m) :
    ∀ A : Set ℕ, (¬ Summable fun a : A ↦ 1 / (a : ℝ)) →
      ∃ᶠ (k : ℕ) in atTop, ∃ S ⊆ A, S.IsAPOfLength k := by
  intro A hA
  refine h.mono fun k ⟨b, hb_nonneg, hb_sum, hbound⟩ ↦ ?_
  exact isAPOfLength_of_hasPosAP (hasPosAP_of_summable_bound hA hb_nonneg hb_sum hbound)

end Erdos3
