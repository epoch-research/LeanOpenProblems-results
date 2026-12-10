import FormalConjecturesUtil

/-!
# Sampling a finite product grid without replacement

`exists_grid_sample` preserves the mean of an arbitrary signed tuple score on a
box, using exactly `K > 0` distinct values on each axis. The axes need not be
disjoint or even have the same type. Put any mask into the score itself.

`exists_grid_sample_of_sizes` allows different positive sample sizes (in
particular, some axes can be kept whole). `exists_grid_sample_mul` is the
version before division, valid even for zero sizes. A normalized conclusion
for `K = 0` would be false on one nonempty axis with constant score `1`.
-/

namespace Grid15

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}

/-- Number of `k`-subsets containing a fixed member of an `n`-element axis. -/
private def incidence (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (n - 1).choose k

private theorem card_choices_containing {β : Type*} [DecidableEq β] (s : Finset β)
    {x : β} (hx : x ∈ s) (k : ℕ) :
    ((s.powersetCard k).filter (x ∈ ·)).card = incidence s.card k := by
  cases k with
  | zero => simp [incidence]
  | succ k =>
    simpa [incidence] using card_filter_powersetCard_subset {x} s (k + 1)
      (singleton_subset_iff.mpr hx) (by simp)

/-- Double-count pairs `(G, x)` with `x` in the chosen box `G`. Every full-box
point occurs the same number of times. -/
private theorem sum_grid_sums (A : ∀ i, Finset (α i)) (k : ι → ℕ)
    (f : (∀ i, α i) → ℝ) :
    (∑ G ∈ Fintype.piFinset (fun i => (A i).powersetCard (k i)),
      ∑ x ∈ Fintype.piFinset G, f x) =
    ((∏ i, incidence (A i).card (k i) : ℕ) : ℝ) * ∑ x ∈ Fintype.piFinset A, f x := by
  classical
  let C (i : ι) := (A i).powersetCard (k i)
  let Cx (x : ∀ i, α i) (i : ι) := (C i).filter (x i ∈ ·)
  calc
    _ = ∑ x ∈ Fintype.piFinset A, ∑ _G ∈ Fintype.piFinset (Cx x), f x := by
      apply sum_comm' (f := fun _ x => f x)
      intro G x
      change G ∈ Fintype.piFinset C ∧ x ∈ Fintype.piFinset G ↔ _
      simp only [Cx, C, Fintype.mem_piFinset, mem_filter, mem_powersetCard, forall_and]
      exact ⟨fun h => ⟨h, fun i => h.1.1 i (h.2 i)⟩, And.left⟩
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x hx
      have hcard (i : ι) : (Cx x i).card = incidence (A i).card (k i) :=
        card_choices_containing _ (Fintype.mem_piFinset.mp hx i) _
      simp only [sum_const, nsmul_eq_mul, Fintype.card_piFinset, hcard]

/-- Cross-multiplied sampler for arbitrary per-axis sizes, including zero.
Axes need not be nonempty, and the score need not be nonnegative or factor across axes. -/
theorem exists_grid_sample_mul (A : ∀ i, Finset (α i)) (k : ι → ℕ)
    (hsize : ∀ i, k i ≤ (A i).card) (f : (∀ i, α i) → ℝ) :
    ∃ G : ∀ i, Finset (α i), (∀ i, G i ⊆ A i) ∧ (∀ i, (G i).card = k i) ∧
      (∑ x ∈ Fintype.piFinset A, f x) * (∏ i, (k i : ℝ)) ≤
      (∑ x ∈ Fintype.piFinset G, f x) * (∏ i, ((A i).card : ℝ)) := by
  classical
  let V : ℝ := ∏ i, ((A i).card : ℝ)
  let S := ∑ x ∈ Fintype.piFinset A, f x
  let g (x : ∀ i, α i) := f x * V - S
  have hcenter : ∑ x ∈ Fintype.piFinset A, g x = 0 := by
    simp only [g, sum_sub_distrib, ← sum_mul, sum_const, nsmul_eq_mul,
      Fintype.card_piFinset, Nat.cast_prod]
    exact sub_eq_zero.mpr (mul_comm S V)
  let grids := Fintype.piFinset (fun i => (A i).powersetCard (k i))
  have hgrids : grids.Nonempty := Fintype.piFinset_nonempty.mpr fun i =>
    powersetCard_nonempty.mpr (hsize i)
  have htotal : (∑ _G ∈ grids, (0 : ℝ)) ≤ ∑ G ∈ grids, ∑ x ∈ Fintype.piFinset G, g x := by
    simp only [grids, sum_const_zero, sum_grid_sums, hcenter, mul_zero, le_refl]
  obtain ⟨G, hG, hsum⟩ := exists_le_of_sum_le hgrids htotal
  have hGi (i : ι) := mem_powersetCard.mp (Fintype.mem_piFinset.mp hG i)
  have hc (i : ι) := (hGi i).2
  refine ⟨G, fun i => (hGi i).1, hc, ?_⟩
  simpa only [g, sum_sub_distrib, ← sum_mul, sum_const, nsmul_eq_mul, Fintype.card_piFinset,
    hc, Nat.cast_prod, sub_nonneg, mul_comm _ S] using hsum

/-- Preserve the signed box mean with a positive prescribed size on each axis. -/
theorem exists_grid_sample_of_sizes (A : ∀ i, Finset (α i)) (k : ι → ℕ)
    (hpos : ∀ i, 0 < k i) (hsize : ∀ i, k i ≤ (A i).card) (f : (∀ i, α i) → ℝ) :
    ∃ G : ∀ i, Finset (α i), (∀ i, G i ⊆ A i) ∧ (∀ i, (G i).card = k i) ∧
      (∑ x ∈ Fintype.piFinset A, f x) / (∏ i, ((A i).card : ℝ)) ≤
      (∑ x ∈ Fintype.piFinset G, f x) / (∏ i, (k i : ℝ)) := by
  obtain ⟨G, hsub, hc, h⟩ := exists_grid_sample_mul A k hsize f
  have hA : 0 < ∏ i, ((A i).card : ℝ) :=
    prod_pos fun i _ => by exact_mod_cast (hpos i).trans_le (hsize i)
  have hk : 0 < ∏ i, (k i : ℝ) := prod_pos fun i _ => by exact_mod_cast hpos i
  exact ⟨G, hsub, hc, (div_le_div_iff₀ hA hk).mpr h⟩

/-- Uniform `K`-subset sampler. The full mean is at most the mean on some
Cartesian product of `K`-element sub-finsets, for every real tuple score. -/
theorem exists_grid_sample (A : ∀ i, Finset (α i)) (K : ℕ)
    (hK : 0 < K) (hsize : ∀ i, K ≤ (A i).card) (f : (∀ i, α i) → ℝ) :
    ∃ G : ∀ i, Finset (α i), (∀ i, G i ⊆ A i) ∧ (∀ i, (G i).card = K) ∧
      (∑ x ∈ Fintype.piFinset A, f x) / (∏ i, ((A i).card : ℝ)) ≤
      (∑ x ∈ Fintype.piFinset G, f x) / (K : ℝ) ^ Fintype.card ι := by
  simpa only [prod_const, card_univ] using
    exists_grid_sample_of_sizes A (fun _ => K) (fun _ => hK) hsize f

end Grid15

