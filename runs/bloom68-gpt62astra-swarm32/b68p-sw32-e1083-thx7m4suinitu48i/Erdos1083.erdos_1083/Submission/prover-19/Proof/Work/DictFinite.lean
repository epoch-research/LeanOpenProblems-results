import Submission.Proof.Work.RealRank

/-! # Finite sets from bounded coordinate sign dictionaries

Quantifier elimination is an **input**: each one-coordinate projection has a `Dict` with at
most `A` tests of total degree at most `D`. If no singleton projection is active (in particular,
if the set is countable), the set lies in a grid of size at most `(A * D) ^ Fintype.card ι`.

The one-slot types `J i` can all be `Fin 1`, or be the subtypes of singleton finsets `{i}`.
The only project import is `Work.RealRank` (`Dict`, `vanisher`, `project`, `active`). Mathlib
supplies real interval uncountability, `uniqueAlgEquiv`, the root bound and `piFinset`.
-/

namespace Erdos1083.RealRank
open MvPolynomial Set

variable {ι σ K : Type*} {S : Set (ι → ℝ)}

/-- A countable subset of the real line contains no open interval. -/
theorem interior_real_eq_empty_of_countable {s : Set ℝ} (hs : s.Countable) : interior s = ∅ := by
  apply not_nonempty_iff_eq_empty.mp
  rintro ⟨x, hx⟩
  obtain ⟨a, b, ⟨ha, hb⟩, hab⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (mem_interior_iff_mem_nhds.mp hx)
  exact (ha.trans hb).not_ge (Cardinal.Real.Ioo_countable_iff.mp (Set.Countable.mono hab hs))

/-- Identifying the one-slot function space with `ℝ` preserves projection interiors. -/
theorem interior_project_unique_iff [Unique σ] (f : σ → ι) (S : Set (ι → ℝ)) :
    (interior (project f S)).Nonempty ↔ (interior ((fun x ↦ x (f default)) '' S)).Nonempty := by
  let e := Homeomorph.funUnique σ ℝ
  rw [← image_nonempty (f := ⇑e), e.image_interior, project, image_image]
  rfl

theorem singleton_mem_active_iff [Fintype ι] (S : Set (ι → ℝ)) (i : ι) :
    {i} ∈ active S ↔ (interior ((fun x ↦ x i) '' S)).Nonempty :=
  mem_active.trans (interior_project_unique_iff (fun j : ({i} : Finset ι) ↦ (j : ι)) S)

theorem singleton_not_active_of_countable [Fintype ι] (hS : S.Countable) (i : ι) :
    {i} ∉ active S := (singleton_mem_active_iff S i).not.mpr <| not_nonempty_iff_eq_empty.mpr <|
  interior_real_eq_empty_of_countable (hS.image (fun x ↦ x i))

/-- Switch a native singleton-finset query to the constant one-slot indexing used below. -/
lemma project_singleton_eq_const (i : ι) :
    project (fun j : ({i} : Finset ι) ↦ (j : ι)) S = project (fun _ : ({i} : Finset ι) ↦ i) S := by
  congr 1
  funext j
  exact Finset.mem_singleton.mp j.property

/-- A supplied sign dictionary, with both format bounds made explicit. -/
def BoundedDict (K : Type*) [Field K] [Algebra K ℝ] (s : Set (σ → ℝ)) (A D : ℕ) : Prop :=
  ∃ T : Finset (MvPolynomial σ K), Dict s T ∧ T.card ≤ A ∧ ∀ p ∈ T, p.totalDegree ≤ D

/-- Converting a one-slot multivariate polynomial to a polynomial does not increase degree. -/
theorem natDegree_uniqueAlgEquiv_le_totalDegree {R : Type*} [CommSemiring R] [Unique σ]
    (p : MvPolynomial σ R) : (uniqueAlgEquiv R σ p).natDegree ≤ p.totalDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [coeff_uniqueAlgEquiv]
  by_contra h
  apply hn.not_ge
  simpa using le_totalDegree (MvPolynomial.mem_support_iff.mpr h)

variable [Field K] [Algebra K ℝ] {A D : ℕ}

/-- One nonzero univariate equation covers the entire one-slot projection. -/
theorem univariate_vanisher [Unique σ] {s : Set (σ → ℝ)} (h : BoundedDict K s A D)
    (hi : ¬(interior s).Nonempty) : ∃ q : Polynomial K, q ≠ 0 ∧ q.natDegree ≤ A * D ∧
      ∀ y ∈ s, Polynomial.aeval (y default) q = 0 := by
  obtain ⟨T, hT, hA, hD⟩ := h
  obtain ⟨p, hp, hdeg, hz⟩ := vanisher hT hi hD
  refine ⟨uniqueAlgEquiv K σ p, (map_ne_zero_iff _ (uniqueAlgEquiv K σ).injective).mpr hp,
    (natDegree_uniqueAlgEquiv_le_totalDegree p).trans (hdeg.trans (Nat.mul_le_mul_right D hA)), ?_⟩
  exact fun y hy ↦ (eval₂_uniqueAlgEquiv (a := y) (φ := algebraMap K ℝ)).trans (hz y hy)

theorem coordinate_root_cover [Unique σ] {s : Set (σ → ℝ)} (h : BoundedDict K s A D)
    (hi : ¬(interior s).Nonempty) :
    ∃ R : Finset ℝ, R.card ≤ A * D ∧ ∀ y ∈ s, y default ∈ R := by
  classical
  obtain ⟨q, hq, hdeg, hz⟩ := univariate_vanisher h hi
  refine ⟨(q.aroots ℝ).toFinset, (Multiset.toFinset_card_le _).trans <|
    (q.card_roots_map_le_natDegree (f := algebraMap K ℝ)).trans hdeg, ?_⟩
  exact fun y hy ↦ Multiset.mem_toFinset.mpr (Polynomial.mem_aroots.mpr ⟨hq, hz y hy⟩)

variable [Fintype ι] {J : ι → Type*} [∀ i, Unique (J i)]
variable (hD : ∀ i, BoundedDict K (project (fun _ : J i ↦ i) S) A D)
include hD

/-- The rank-zero grid bound. The dictionaries may be different for every coordinate. -/
theorem finset_cover_of_inactive_singletons (hn : ∀ i : ι, {i} ∉ active S) :
    ∃ T : Finset (ι → ℝ), S ⊆ ↑T ∧ T.card ≤ (A * D) ^ Fintype.card ι := by
  classical
  have one (i : ι) : ∃ R : Finset ℝ, R.card ≤ A * D ∧ ∀ x ∈ S, x i ∈ R := by
    have hi := (singleton_mem_active_iff S i).not.mp (hn i)
    obtain ⟨R, hR, hmem⟩ := coordinate_root_cover (hD i) ((interior_project_unique_iff _ _).not.mpr hi)
    exact ⟨R, hR, fun x hx ↦ hmem (fun _ ↦ x i) ⟨x, hx, rfl⟩⟩
  choose R hR hmem using one
  refine ⟨Fintype.piFinset R, fun x hx ↦ Fintype.mem_piFinset.mpr (fun i ↦ hmem i x hx), ?_⟩
  rw [Fintype.card_piFinset]
  simpa only [Finset.prod_const, Finset.card_univ] using
    Finset.prod_le_prod' (s := Finset.univ) (g := fun _ ↦ A * D) (fun i _ ↦ hR i)

theorem finite_encard_le_of_inactive_singletons (hn : ∀ i : ι, {i} ∉ active S) :
    S.Finite ∧ S.encard ≤ ((A * D) ^ Fintype.card ι : ℕ) := by
  obtain ⟨T, hsub, hc⟩ := finset_cover_of_inactive_singletons hD hn
  exact ⟨T.finite_toSet.subset hsub, (encard_mono hsub).trans <|
    (encard_coe_eq_coe_finsetCard T).le.trans (ENat.natCast_le_natCast.mpr hc)⟩

/-- A countable set with bounded sign dictionaries on its coordinate projections is finite,
with the same bound even when `ι` is empty or `A * D = 0`. -/
theorem finite_encard_le_of_countable_dict (hc : S.Countable) :
    S.Finite ∧ S.encard ≤ ((A * D) ^ Fintype.card ι : ℕ) :=
  finite_encard_le_of_inactive_singletons hD (singleton_not_active_of_countable hc)

end Erdos1083.RealRank
