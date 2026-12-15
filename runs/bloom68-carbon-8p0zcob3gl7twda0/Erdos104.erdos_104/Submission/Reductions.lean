import Submission.Preliminaries

/-!
# Classical Upper Bound and `K`-Bounded Reduction for Erdős Problem 104

Using `ncard_rich_unit_spheres_mul_le` from `Submission.Preliminaries`, this module proves:
1. Erdős's classical quadratic bound `3 * unitCircleCount P ≤ P.card * (P.card - 1)`.
2. `BddAbove` for `{k | ∃ P : Finset ℝ², P.card = n ∧ ...}` and `3 * sSup ... ≤ n * (n - 1)`.
3. The `K`-bounded pruning decomposition: splitting 3-rich unit circles into `[3, K)`-rich
   unit circles plus `≥ K`-rich unit circles (at most `2 * n * (n - 1) / (K * (K - 1))`).
-/

open Filter
open scoped EuclideanGeometry

namespace Erdos104

open EuclideanGeometry

/-- The number of unit spheres containing between `3` and `K - 1` points of `P`. -/
noncomputable def boundedUnitCircleCount (K : ℕ) (P : Finset ℝ²) : ℕ :=
  Set.ncard {s : Sphere ℝ² |
    s.radius = 1 ∧ 3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard ∧ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard < K}

/-- Erdős's classical pair-counting bound: any `n` points in `ℝ²` determine at most
`n * (n - 1) / 3` unit circles containing at least `3` points. -/
theorem three_mul_ncard_three_rich_le (P : Finset ℝ²) :
    3 * ({s : Sphere ℝ² | s.radius = 1 ∧ 3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard} :
      Set (Sphere ℝ²)).ncard ≤ P.card * (P.card - 1) := by
  have h := ncard_rich_unit_spheres_mul_le P (K := 3) (by omega)
  rw [Finset.offDiag_card, ← Nat.mul_sub_one] at h
  omega

/-- Pruning decomposition: every 3-rich unit circle is either `< K`-rich or `≥ K`-rich, giving
`ncard_three_rich ≤ boundedUnitCircleCount K P + ncard_K_rich`. -/
theorem ncard_three_rich_le_bounded_add_rich (P : Finset ℝ²) {K : ℕ} (hK : 3 ≤ K) :
    ({s : Sphere ℝ² | s.radius = 1 ∧ 3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard} :
      Set (Sphere ℝ²)).ncard ≤
    boundedUnitCircleCount K P +
      ({s : Sphere ℝ² | s.radius = 1 ∧ K ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard} :
        Set (Sphere ℝ²)).ncard := by
  have hfin₃ := (finite_and_ncard_rich_unit_spheres P (K := 3) (by omega)).1
  let A : Set (Sphere ℝ²) :=
    {s : Sphere ℝ² | s.radius = 1 ∧ 3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard ∧
      {p ∈ (P : Set ℝ²) | p ∈ s}.ncard < K}
  let B : Set (Sphere ℝ²) :=
    {s : Sphere ℝ² | s.radius = 1 ∧ K ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard}
  have hA_fin : A.Finite := hfin₃.subset fun _ h => ⟨h.1, h.2.1⟩
  have hB_fin : B.Finite := (finite_and_ncard_rich_unit_spheres P (K := K) (by omega)).1
  have hsub : {s : Sphere ℝ² | s.radius = 1 ∧ 3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard} ⊆ A ∪ B := by
    intro s ⟨hr, h3⟩
    by_cases hlt : {p ∈ (P : Set ℝ²) | p ∈ s}.ncard < K
    · exact Or.inl ⟨hr, h3, hlt⟩
    · exact Or.inr ⟨hr, Nat.le_of_not_lt hlt⟩
  exact (Set.ncard_le_ncard hsub (hA_fin.union hB_fin)).trans (Set.ncard_union_le A B)

/-- Equivalence reduction: if for every multiplicity cap `K ≥ 3`, `boundedUnitCircleCount K P`
is `o(|P|^2)`, then the unrestricted 3-rich unit-circle count is `o(n^2)`. -/
theorem isLittleO_of_boundedUnitCircleCount
    (f : ℕ → ℕ)
    (hf : ∀ n, f n = sSup {k | ∃ P : Finset ℝ², P.card = n ∧
      ({s : Sphere ℝ² | s.radius = 1 ∧ 3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard} :
        Set (Sphere ℝ²)).ncard = k})
    (hbounded : ∀ K : ℕ, 3 ≤ K → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ P : Finset ℝ², N ≤ P.card →
      (boundedUnitCircleCount K P : ℝ) ≤ ε * (P.card : ℝ) ^ 2) :
    (fun n : ℕ => (f n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ 2) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨K, hK_gt⟩ := exists_nat_gt (4 / c + 3)
  have hK3 : 3 ≤ K := by
    have : (0 : ℝ) < 4 / c := div_pos (by norm_num) hc
    have : (3 : ℝ) < K := by linarith
    exact_mod_cast this.le
  obtain ⟨N, hN⟩ := hbounded K hK3 (c / 2) (half_pos hc)
  rw [Filter.eventually_atTop]
  refine ⟨max N 1, fun n hn => ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _), hf n]
  have hbdd : BddAbove {k | ∃ P : Finset ℝ², P.card = n ∧
      ({s : Sphere ℝ² | s.radius = 1 ∧ 3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard} :
        Set (Sphere ℝ²)).ncard = k} := by
    refine ⟨n * (n - 1), ?_⟩
    rintro k ⟨P, rfl, rfl⟩
    have h3 := three_mul_ncard_three_rich_le P
    omega
  have hne : ({k | ∃ P : Finset ℝ², P.card = n ∧
      ({s : Sphere ℝ² | s.radius = 1 ∧ 3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard} :
        Set (Sphere ℝ²)).ncard = k} : Set ℕ).Nonempty := by
    obtain ⟨P, hP⟩ := Infinite.exists_subset_card_eq ℝ² n
    exact ⟨_, P, hP, rfl⟩
  have hsup_le : ∀ k ∈ {k | ∃ P : Finset ℝ², P.card = n ∧
      ({s : Sphere ℝ² | s.radius = 1 ∧ 3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard} :
        Set (Sphere ℝ²)).ncard = k}, (k : ℝ) ≤ c * (n : ℝ) ^ 2 := by
    rintro k ⟨P, hPcard, rfl⟩
    have hdecomp := ncard_three_rich_le_bounded_add_rich P hK3
    have hrich := ncard_rich_unit_spheres_mul_le P (K := K) (by omega)
    rw [Finset.offDiag_card, hPcard] at hrich
    have hPN : N ≤ P.card := hPcard ▸ le_of_max_le_left hn
    have hbnd := hN P hPN
    rw [hPcard] at hbnd
    have hK_prod : (4 / c : ℝ) < (K : ℝ) * ((K - 1 : ℕ) : ℝ) := by
      have hK1 : (2 : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by
        have hK3' : 3 ≤ K := hK3
        exact_mod_cast (by omega : 2 ≤ K - 1)
      have hK_real : (4 / c + 3 : ℝ) < K := hK_gt
      have hc_pos : (0 : ℝ) < 4 / c := div_pos (by norm_num) hc
      nlinarith
    have hrich_real : (({s : Sphere ℝ² | s.radius = 1 ∧ K ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard} :
        Set (Sphere ℝ²)).ncard : ℝ) ≤ (c / 2) * (n : ℝ) ^ 2 := by
      have hrich_cast : (({s : Sphere ℝ² | s.radius = 1 ∧ K ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard} :
          Set (Sphere ℝ²)).ncard : ℝ) * ((K : ℝ) * ((K - 1 : ℕ) : ℝ)) ≤ 2 * (n : ℝ) ^ 2 := by
        have hrich' : ({s : Sphere ℝ² | s.radius = 1 ∧ K ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard} :
            Set (Sphere ℝ²)).ncard * (K * (K - 1)) ≤ 2 * (n ^ 2) := by
          rw [sq]
          exact hrich.trans (Nat.mul_le_mul_left 2 (Nat.sub_le (n * n) n))
        exact_mod_cast hrich'
      have : (({s : Sphere ℝ² | s.radius = 1 ∧ K ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard} :
          Set (Sphere ℝ²)).ncard : ℝ) * (4 / c) ≤ 2 * (n : ℝ) ^ 2 := by
        have hnn : (0 : ℝ) ≤ (({s : Sphere ℝ² | s.radius = 1 ∧ K ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard} :
            Set (Sphere ℝ²)).ncard : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hdiv : 2 * (n : ℝ) ^ 2 / (4 / c) = (c / 2) * (n : ℝ) ^ 2 := by
        field_simp [hc.ne']
        ring
      exact ((le_div_iff₀ (div_pos (by norm_num) hc)).mpr this).trans_eq hdiv
    have hdecomp_real : (({s : Sphere ℝ² | s.radius = 1 ∧ 3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard} :
        Set (Sphere ℝ²)).ncard : ℝ) ≤
        (boundedUnitCircleCount K P : ℝ) +
          (({s : Sphere ℝ² | s.radius = 1 ∧ K ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard} :
            Set (Sphere ℝ²)).ncard : ℝ) := by
      exact_mod_cast hdecomp
    linarith
  have hcsSup : sSup {k | ∃ P : Finset ℝ², P.card = n ∧
      ({s : Sphere ℝ² | s.radius = 1 ∧ 3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard} :
        Set (Sphere ℝ²)).ncard = k} ∈ {k | ∃ P : Finset ℝ², P.card = n ∧
      ({s : Sphere ℝ² | s.radius = 1 ∧ 3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard} :
        Set (Sphere ℝ²)).ncard = k} :=
    Nat.sSup_mem hne hbdd
  exact hsup_le _ hcsSup

end Erdos104
