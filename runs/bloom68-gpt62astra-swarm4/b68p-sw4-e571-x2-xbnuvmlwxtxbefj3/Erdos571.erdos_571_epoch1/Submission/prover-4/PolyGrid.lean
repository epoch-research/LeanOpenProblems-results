import Mathlib

/-!
# Monomial evaluations on finite point sets and polynomial grids
-/

namespace Erdos571.Poly

open MvPolynomial
open scoped BigOperators

/-- The grid nonvanishing argument only needs finitely many variables at a time. -/
private theorem exists_eval_field {σ K : Type*} [Field K] [Fintype K]
    (p : MvPolynomial σ K) (hp : p ≠ 0) (hK : p.totalDegree < Fintype.card K) :
    ∃ w : σ → K, eval w p ≠ 0 := by
  classical
  by_contra! hz
  apply hp
  obtain ⟨n, f, hf, q, rfl⟩ := p.exists_fin_rename
  suffices q = 0 by rw [this, map_zero]
  apply eq_zero_of_eval_zero_at_prod_finset q (fun _ => Finset.univ)
  · intro i
    rw [Finset.card_univ, ← degreeOf_rename_of_injective hf]
    exact lt_of_le_of_lt (degreeOf_le_totalDegree _ _) hK
  · intro w _
    simpa only [eval_rename, Function.extend_comp hf] using hz (Function.extend f w (fun _ => 0))

/-- A nonzero polynomial over `ZMod 2` has a nonzero value in any finite extension
field larger than its total degree. The variable type need not be finite. -/
theorem exists_eval_ne_zero {σ : Type*} (φ : MvPolynomial σ (ZMod 2)) (hφ : φ ≠ 0)
    (K : Type*) [Field K] [Algebra (ZMod 2) K] [Fintype K]
    (hK : φ.totalDegree < Fintype.card K) :
    ∃ w : σ → K, aeval w φ ≠ 0 := by
  let f := algebraMap (ZMod 2) K
  have hf : map f φ ≠ 0 := fun h => hφ <| (map_injective f f.injective) <| h.trans (map_zero _).symm
  have hd : (map f φ).totalDegree ≤ φ.totalDegree :=
    Finset.sup_mono (support_map_subset f φ)
  obtain ⟨w, hw⟩ := exists_eval_field (map f φ) hf (hd.trans_lt hK)
  exact ⟨w, by simpa only [eval_map, aeval_def, f] using hw⟩

/-- If a nonzero polynomial vanishes on all injective tuples drawn from `A`, then
`A` is bounded in terms of the number of variables and the total degree. -/
theorem bound_grid_inj {K : Type*} [Field K] {t : ℕ}
    (P : MvPolynomial (Fin t) K) (hP : P ≠ 0) (A : Finset K)
    (h : ∀ y : Fin t → K, Function.Injective y → (∀ i, y i ∈ A) → eval y P = 0) :
    A.card ≤ P.totalDegree + t * t := by
  classical
  let s := (Finset.univ : Finset (Fin t × Fin t)).filter (fun p => p.1 ≠ p.2)
  let F : Fin t × Fin t → MvPolynomial (Fin t) K := fun p => X p.1 - X p.2
  let D := ∏ p ∈ s, F p
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp =>
    sub_ne_zero.mpr (X_injective.ne (Finset.mem_filter.mp hp).2)
  have hdeg : D.totalDegree ≤ t * t := calc
    _ ≤ ∑ p ∈ s, (F p).totalDegree := totalDegree_finsetProd s F
    _ ≤ ∑ _p ∈ s, 1 := Finset.sum_le_sum fun p _ => by
      simpa only [F, totalDegree_X, max_self] using totalDegree_sub (X p.1 : MvPolynomial _ K) (X p.2)
    _ = s.card := by simp
    _ ≤ _ := by simpa using Finset.card_le_univ s
  by_contra! hlt
  apply mul_ne_zero hP hD
  apply eq_zero_of_eval_zero_at_prod_finset (P * D) (fun _ => A)
  · intro i
    exact ((degreeOf_le_totalDegree _ _).trans ((totalDegree_mul _ _).trans
      (Nat.add_le_add_left hdeg _))).trans_lt hlt
  · intro y hy
    rw [map_mul]
    by_cases hinj : Function.Injective y
    · rw [h y hinj hy, zero_mul]
    · obtain ⟨i, j, heq, hne⟩ : ∃ i j, y i = y j ∧ i ≠ j := by
        simpa [Function.Injective] using hinj
      have hm : (i, j) ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      have hzero : eval y D = 0 := by
        simp only [D, map_prod]
        exact Finset.prod_eq_zero hm (by simp [F, heq])
      rw [hzero, mul_zero]

section Pivots

variable {K I C : Type*} [Field K] [Fintype C]

/-- A column of bounded monomial evaluations. -/
private def monoCol (x : I → C → K) {m : ℕ} (a : C → Fin m) : I → K :=
  fun i => ∏ k, x i k ^ (a k).val

/-- Each monomial in a polynomial of total degree `< m` has all coordinate
exponents `< m`, so evaluating such a polynomial lands in the column span. -/
private theorem eval_mem_monoSpan (x : I → C → K) {m : ℕ} (p : MvPolynomial C K)
    (hp : p.totalDegree < m) :
    (fun i => eval (x i) p) ∈ Submodule.span K (Set.range (monoCol (m := m) x)) := by
  classical
  have hexp : (fun i => eval (x i) p) =
      ∑ d ∈ p.support, p.coeff d • (fun i => ∏ k, x i k ^ d k) := by
    funext i
    simp only [eval_eq', Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hexp]
  refine Submodule.sum_mem _ fun d hd => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  let a : C → Fin m := fun k => ⟨d k,
    ((monomial_le_degreeOf k hd).trans (degreeOf_le_totalDegree p k)).trans_lt hp⟩
  exact ⟨a, rfl⟩

/-- A spanning family of columns contains a square nonsingular minor. -/
private theorem exists_basis_minor {J : Type*} [Fintype I] [DecidableEq I]
    (v : J → I → K) (hs : ⊤ ≤ Submodule.span K (Set.range v)) :
    ∃ e : I ↪ J, Matrix.det (fun i j : I => v (e j) i) ≠ 0 := by
  classical
  let b := Module.Basis.ofSpan hs
  let b' := b.reindex (b.indexEquiv (Pi.basisFun K I))
  have hb : Set.range b' ⊆ Set.range v := by
    simpa only [b', Module.Basis.range_reindex, b] using Module.Basis.ofSpan_subset hs
  choose f hf using fun j : I => hb (Set.mem_range_self j)
  have hinj : Function.Injective f := fun i j h =>
    b'.injective ((hf i).symm.trans ((congrArg v h).trans (hf j)))
  refine ⟨⟨f, hinj⟩, ?_⟩
  change Matrix.det (fun i j : I => v (f j) i) ≠ 0
  simp_rw [hf]
  exact ((Pi.basisFun K I).isUnit_det b').ne_zero

/-- For distinct points, the evaluation matrix of the monomials with all exponents
`< m` has full row rank as soon as there are at most `m` points. In particular,
a nonsingular minor can be chosen with one distinct monomial per point. -/
theorem mono_exists_pivot [Fintype I] [DecidableEq I] (x : I → C → K)
    (hx : Function.Injective x) (m : ℕ) (hm : Fintype.card I ≤ m) :
    ∃ e : I ↪ (C → Fin m), Matrix.det (fun i j : I => ∏ k, x i k ^ (e j k).val) ≠ 0 := by
  classical
  apply exists_basis_minor (monoCol (m := m) x)
  rw [← (Pi.basisFun K I).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  let J := {j : I // j ≠ i}
  have hcoord (j : J) : ∃ k, x i k ≠ x j.val k := by
    by_contra! h
    exact j.property (hx (funext h)).symm
  choose k hk using hcoord
  let F : J → MvPolynomial C K := fun j => X (k j) - MvPolynomial.C (x j.val (k j))
  let p := ∏ j, F j
  have hp : p.totalDegree < m := calc
    _ ≤ ∑ j, (F j).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ _j : J, 1 := Finset.sum_le_sum fun j _ => by
      simpa only [totalDegree_X] using totalDegree_sub_C_le (X (k j) : MvPolynomial C K) (x j.val (k j))
    _ = Fintype.card J := by simp
    _ < Fintype.card I := Fintype.card_subtype_lt (p := fun j => j ≠ i) (x := i) (by simp)
    _ ≤ m := hm
  have hself : eval (x i) p ≠ 0 := by
    simp only [p, map_prod, F, map_sub, eval_X, eval_C]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (hk j)
  have hother (j : I) (hj : j ≠ i) : eval (x j) p = 0 := by
    simp only [p, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨j, hj⟩ : J)) (by simp [F])
  have hsingle : Pi.single i (1 : K) = (eval (x i) p)⁻¹ • (fun j => eval (x j) p) := by
    funext j
    by_cases hj : j = i
    · subst j; simp [hself]
    · simp [Pi.single_eq_of_ne hj, hother j hj]
  rw [Pi.basisFun_apply, hsingle]
  exact Submodule.smul_mem _ _ (eval_mem_monoSpan x p hp)

end Pivots

end Erdos571.Poly
