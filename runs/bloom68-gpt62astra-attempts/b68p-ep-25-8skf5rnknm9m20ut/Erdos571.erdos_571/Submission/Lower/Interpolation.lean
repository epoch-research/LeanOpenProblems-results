import Mathlib

namespace BCResearch
open MvPolynomial Finset

/-- A degree-`h-1` delta function on `h` distinct vector points. No condition on field size. -/
theorem vector_delta {ι σ K : Type} [Field K] [Fintype ι]
    (v : ι → σ → K) (hv : Function.Injective v) (i : ι) :
    ∃ P : MvPolynomial σ K, P.totalDegree ≤ Fintype.card ι - 1 ∧
      eval (v i) P = 1 ∧ ∀ j, j ≠ i → eval (v j) P = 0 := by
  classical
  let J := {j : ι // j ≠ i}
  have diff (j : J) : ∃ k, v i k ≠ v j k := by
    by_contra! h
    exact j.2 (hv (funext h)).symm
  choose k hk using diff
  let f (j : J) : MvPolynomial σ K :=
    C ((v i (k j) - v j (k j))⁻¹) * (X (k j) - C (v j (k j)))
  have hd (j : J) : (f j).totalDegree ≤ 1 :=
    (totalDegree_mul _ _).trans (by simpa using totalDegree_sub_C_le (X (k j)) (v j (k j)))
  refine ⟨∏ j, f j, (totalDegree_finsetProd _ _).trans ?_, ?_, ?_⟩
  · calc
      (∑ j, (f j).totalDegree) ≤ ∑ _j : J, 1 := sum_le_sum (fun j _ ↦ hd j)
      _ = _ := by simp [J, Fintype.card_subtype_compl]
  · simp [f, sub_ne_zero.mpr (hk _)]
  · intro j hj
    rw [map_prod]
    apply prod_eq_zero (mem_univ (⟨j, hj⟩ : J))
    simp [f]

/-- Arbitrary prescribed values extend to a polynomial from the same bounded degree space. -/
theorem vector_interpolate {ι σ K : Type} [Field K] [Fintype ι]
    (v : ι → σ → K) (hv : Function.Injective v) (y : ι → K) :
    ∃ P : MvPolynomial σ K, P.totalDegree ≤ Fintype.card ι - 1 ∧
      ∀ i, eval (v i) P = y i := by
  classical
  choose p hd hself hother using vector_delta v hv
  refine ⟨∑ i, C (y i) * p i, totalDegree_finsetSum_le ?_, ?_⟩
  · intro i _
    exact (totalDegree_mul _ _).trans (by simpa using hd i)
  · intro i
    simp only [map_sum, map_mul, eval_C]
    rw [sum_eq_single i]
    · simp [hself]
    · intro j _ hj; simp [hother _ _ hj.symm]
    · simp

/-- The same column index over every possible coefficient field. -/
def Monomials (σ : Type) (d : ℕ) := {m : σ →₀ ℕ // m.sum (fun _ k ↦ k) ≤ d}

private theorem monExpBound {σ : Type} [Fintype σ] {d : ℕ} (m : Monomials σ d) (i : σ) : m.1 i ≤ d := by
  have hh := m.2
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hh
  have h : ∑ j, m.1 j ≤ d := hh
  exact (Finset.single_le_sum (f := m.1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans h

noncomputable instance {σ : Type} [Fintype σ] {d : ℕ} : Fintype (Monomials σ d) := by
  classical
  let f : Monomials σ d → (σ → Fin (d+1)) := fun m i ↦ ⟨m.1 i, Nat.lt_succ_of_le (monExpBound m i)⟩
  apply Fintype.ofInjective f
  intro u v h
  apply Subtype.ext
  ext i; exact congrArg Fin.val (congrFun h i)

/-- Interpolation expressed in the coefficient-column matrix form used by the pivot lemma. -/
theorem monomial_matrix_surjective {σ E : Type} [Fintype σ] [Field E] {d h : ℕ}
    (points : Fin h → σ → E) (hinj : Function.Injective points) (hd : h-1 ≤ d) :
    Function.Surjective (Matrix.mulVec (fun i (m : Monomials σ d) ↦ ∏ j, points i j ^ m.1 j :
      Matrix (Fin h) (Monomials σ d) E)) := by
  classical
  intro y
  obtain ⟨p, hdeg, hy⟩ := vector_interpolate points hinj y
  rw [Fintype.card_fin] at hdeg
  let emb : Monomials σ d ↪ (σ →₀ ℕ) := ⟨Subtype.val, Subtype.val_injective⟩
  have hs : p.support ⊆ univ.map emb := by
    intro m hm
    exact mem_map.mpr ⟨⟨m, (le_totalDegree hm).trans (hdeg.trans hd)⟩, mem_univ _, rfl⟩
  refine ⟨fun m ↦ p.coeff m.1, funext fun i ↦ ?_⟩
  have hh := sum_subset (f := fun m : σ →₀ ℕ ↦ p.coeff m * ∏ j, points i j ^ m j) hs
    (fun m _ hm ↦ by rw [notMem_support_iff.mp hm, zero_mul])
  rw [sum_map] at hh
  change (∑ m : Monomials σ d, (∏ j, points i j ^ m.1 j) * p.coeff m.1) = y i
  rw [← hy, eval_eq']; convert hh.symm using 1
  apply sum_congr rfl; intro m _
  exact mul_comm _ _

#print axioms vector_interpolate
#print axioms monomial_matrix_surjective
end BCResearch
