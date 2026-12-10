import FormalConjecturesUtil

/-! # Uniform nonvanishing on finite grids and disjoint coordinate blocks -/

namespace Erdos571

open MvPolynomial
open scoped BigOperators

universe v

/-- Mapping coefficients cannot increase the degree, so a degree bound over the original
coefficient ring still works on a grid over the field of evaluation. -/
private theorem exists_eval_map_ne_zero_on_grid {R K τ : Type*}
    [CommSemiring R] [Field K] [Finite τ] (f : R →+* K) (P : MvPolynomial τ R)
    (hn : MvPolynomial.map f P ≠ 0) (S : τ → Finset K)
    (hS : ∀ i, P.totalDegree < (S i).card) :
    ∃ x : τ → K, (∀ i, x i ∈ S i) ∧ eval x (MvPolynomial.map f P) ≠ 0 := by
  classical
  by_contra! h
  apply hn
  apply eq_zero_of_eval_zero_at_prod_finset _ S _ h
  intro i
  calc
    (MvPolynomial.map f P).degreeOf i ≤ (MvPolynomial.map f P).totalDegree :=
      degreeOf_le_totalDegree _ _
    _ ≤ P.totalDegree := Finset.sup_mono (support_map_subset f P)
    _ < (S i).card := hS i

/-- Evaluation after reordering and splitting the variables is ordinary joint evaluation. -/
private theorem eval_split {K₀ K σ κ : Type*} [Field K₀] [Field K] [Algebra K₀ K]
    (c : σ → K) (y : κ → K) (P : MvPolynomial (σ ⊕ κ) K₀) :
    eval y (MvPolynomial.map (aeval c : MvPolynomial σ K₀ →ₐ[K₀] K).toRingHom
      (sumAlgEquiv K₀ κ σ (rename (Equiv.sumComm σ κ) P))) = aeval (Sum.elim c y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => cases i <;> simp [← hp, -eval_map]

/-- For all sufficiently large finite extension fields one can fix the `σ` variables
so that on *every* sufficiently large `κ`-grid there is a point where *all* the given
polynomials are nonzero. The bound is chosen before the field. -/
theorem exists_simultaneous_grid_specialization {K₀ ι σ κ : Type*} [Field K₀]
    [Finite ι] [Finite σ] [Finite κ] (Ψ : ι → MvPolynomial (σ ⊕ κ) K₀)
    (hΨ : ∀ j, Ψ j ≠ 0) :
    ∃ D : ℕ, ∀ (K : Type v) [Field K] [Algebra K₀ K] [Fintype K], D < Fintype.card K →
      ∃ c : σ → K, ∀ S : κ → Finset K, (∀ k, D < (S k).card) →
        ∃ y : κ → K, (∀ k, y k ∈ S k) ∧ ∀ j, aeval (Sum.elim c y) (Ψ j) ≠ 0 := by
  classical
  let _ := Fintype.ofFinite ι
  let P := ∏ j, Ψ j
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hΨ j
  let Q := sumAlgEquiv K₀ κ σ (rename (Equiv.sumComm σ κ) P)
  have hQ : Q ≠ 0 := by
    change (sumAlgEquiv K₀ κ σ) (renameEquiv K₀ (Equiv.sumComm σ κ) P) ≠ 0
    simpa only [ne_eq, EmbeddingLike.map_eq_zero_iff] using hP
  obtain ⟨d, hd⟩ := exists_coeff_ne_zero hQ
  let A := Q.coeff d
  refine ⟨max A.totalDegree Q.totalDegree, ?_⟩
  intro K _ _ _ hK
  have hA : MvPolynomial.map (algebraMap K₀ K) A ≠ 0 := by
    intro h
    apply hd
    apply map_injective (algebraMap K₀ K) (algebraMap K₀ K).injective
    simpa [A] using h
  obtain ⟨c, _, hc⟩ := exists_eval_map_ne_zero_on_grid (algebraMap K₀ K) A hA
    (fun _ => Finset.univ) (fun _ => by simpa using lt_of_le_of_lt (le_max_left _ _) hK)
  rw [eval_map] at hc
  change aeval c A ≠ 0 at hc
  let f := (aeval c : MvPolynomial σ K₀ →ₐ[K₀] K).toRingHom
  have hQ' : MvPolynomial.map f Q ≠ 0 := by
    intro h
    apply hc
    change f (Q.coeff d) = 0
    rw [← coeff_map f, h, coeff_zero]
  refine ⟨c, fun S hS => ?_⟩
  obtain ⟨y, hy, h⟩ := exists_eval_map_ne_zero_on_grid f Q hQ' S
    (fun k => lt_of_le_of_lt (le_max_right _ _) (hS k))
  refine ⟨y, hy, ?_⟩
  change eval y (MvPolynomial.map _ (sumAlgEquiv _ _ _ (rename _ P))) ≠ 0 at h
  rw [eval_split] at h
  simpa [P, Finset.prod_ne_zero_iff] using h

/-- Uniform grid specialization, with the evaluation point chosen for a specified relation. -/
theorem exists_grid_specialization {K₀ ι σ κ : Type*} [Field K₀]
    [Finite ι] [Finite σ] [Finite κ] (Ψ : ι → MvPolynomial (σ ⊕ κ) K₀)
    (hΨ : ∀ j, Ψ j ≠ 0) :
    ∃ D : ℕ, ∀ (K : Type v) [Field K] [Algebra K₀ K] [Fintype K], D < Fintype.card K →
      ∃ c : σ → K, ∀ (j : ι) (S : κ → Finset K), (∀ k, D < (S k).card) →
        ∃ y : κ → K, (∀ k, y k ∈ S k) ∧ aeval (Sum.elim c y) (Ψ j) ≠ 0 := by
  obtain ⟨D, hD⟩ := exists_simultaneous_grid_specialization Ψ hΨ
  refine ⟨D, ?_⟩
  intro K _ _ _ hK
  obtain ⟨c, hc⟩ := hD K hK
  refine ⟨c, fun j S hS => ?_⟩
  obtain ⟨y, hy, hj⟩ := hc S hS
  exact ⟨y, hy, hj j⟩

/-- Among more than `(s * (D + 1)) ^ B` distinct `B`-vectors, one coordinate
contains `s` pairwise disjoint blocks of `D + 1` values, all attained there.
No finiteness or algebraic structure on the value type is needed. -/
theorem exists_disjoint_coordinate_blocks {K : Type*} {B t s D : ℕ}
    (v : Fin t → Fin B → K) (hv : Function.Injective v) (ht : (s * (D + 1)) ^ B < t) :
    ∃ (j : Fin B) (S : Fin s → Finset K),
      (∀ a, (S a).card = D + 1) ∧ (Pairwise fun a b => Disjoint (S a) (S b)) ∧
      ∀ a x, x ∈ S a → ∃ i, v i j = x := by
  classical
  let U (j : Fin B) := Finset.univ.image fun i => v i j
  have hbig : ∃ j, s * (D + 1) < (U j).card := by
    by_contra! h
    apply ht.not_ge
    let V := Finset.univ.image v
    have hV : V ⊆ Fintype.piFinset U := by
      intro w hw
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
      exact Fintype.mem_piFinset.mpr fun _ => Finset.mem_image_of_mem _ (Finset.mem_univ i)
    calc
      t = V.card := by simp [V, Finset.card_image_of_injective _ hv]
      _ ≤ (Fintype.piFinset U).card := Finset.card_le_card hV
      _ = ∏ j, (U j).card := Fintype.card_piFinset _
      _ ≤ ∏ _ : Fin B, s * (D + 1) := Finset.prod_le_prod' fun j _ => h j
      _ = _ := by simp
  obtain ⟨j, hj⟩ := hbig
  have hcard : Fintype.card (Fin s × Fin (D + 1)) ≤ (U j).card := by simpa using hj.le
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset hcard
  let S (a : Fin s) := Finset.univ.image (fun b : Fin (D + 1) => e (a, b))
  refine ⟨j, S, ?_, ?_, ?_⟩
  · intro a
    have hi : Function.Injective (fun b : Fin (D + 1) => e (a, b)) :=
      e.injective.comp (Prod.mk_right_injective a)
    simp [S, Finset.card_image_of_injective _ hi]
  · intro a b hab
    apply Finset.disjoint_left.mpr
    intro x hxa hxb
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hxa
    obtain ⟨l, _, h⟩ := Finset.mem_image.mp hxb
    exact hab (Prod.mk.inj (e.injective h)).1.symm
  · intro a x hx
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (he ⟨(a, b), rfl⟩)
    exact ⟨i, hi⟩

/-- Application form of the block lemma: a predicate that meets every large grid can
be witnessed by reading one coordinate at `s` distinct rows of the given family. -/
theorem exists_distinct_rows_of_grid {K : Type*} {B t s D : ℕ}
    (P : Fin B → (Fin s → K) → Prop)
    (hP : ∀ (j : Fin B) (S : Fin s → Finset K), (∀ a, D < (S a).card) →
      ∃ y : Fin s → K, (∀ a, y a ∈ S a) ∧ P j y)
    (v : Fin t → Fin B → K) (hv : Function.Injective v) (ht : (s * (D + 1)) ^ B < t) :
    ∃ (j : Fin B) (e : Fin s ↪ Fin t), P j (fun a => v (e a) j) := by
  obtain ⟨j, S, hsize, hdisj, hrow⟩ := exists_disjoint_coordinate_blocks v hv ht
  obtain ⟨y, hy, h⟩ := hP j S (fun a => by simp [hsize])
  choose e he using fun a => hrow a (y a) (hy a)
  have hinj : Function.Injective e := by
    intro a b hab
    by_contra hn
    have hyab : y a = y b := by rw [← he a, hab, he b]
    exact Finset.disjoint_left.mp (hdisj hn) (hy a) (hyab ▸ hy b)
  exact ⟨j, ⟨e, hinj⟩, by simpa only [Function.Embedding.coeFn_mk, he] using h⟩

end Erdos571
