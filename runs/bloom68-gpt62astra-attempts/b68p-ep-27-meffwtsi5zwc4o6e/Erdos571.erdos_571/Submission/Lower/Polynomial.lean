import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.FieldTheory.Finite.GaloisField

/-! Scratch proofs for an elementary approach to the lower bound. -/
namespace RootPow571.Algebra
open MvPolynomial

/-- A polynomial chart with strictly fewer inputs than outputs satisfies a nontrivial
polynomial relation after every field specialization. -/
theorem chartRelation (k : Type) [Field k] {I : Type} [Fintype I]
    {d : ℕ} (h : d < Fintype.card I) (f : I → MvPolynomial (Fin d) k) :
    ∃ P : MvPolynomial I k, P ≠ 0 ∧
      ∀ (K : Type) [Field K] [Algebra k K] (z : Fin d → K),
        aeval (fun i ↦ aeval z (f i)) P = 0 := by
  have hd : ¬ AlgebraicIndependent k f := by
    intro hf
    have hc : Fintype.card I ≤ d := by simpa using hf.cardinalMk_le_trdeg
    omega
  rw [algebraicIndependent_iff] at hd
  push Not at hd
  obtain ⟨P, hP0, hP⟩ := hd
  refine ⟨P, hP, ?_⟩
  intro K _ _ z
  rw [← MvPolynomial.comp_aeval_apply, hP0, map_zero]

/-- A polynomial relation vanishing on the full product of one coordinate projection
with itself bounds that projection's cardinality. -/
theorem gridBound (K : Type*) [Field K] {m : ℕ}
    (P : MvPolynomial (Fin m) K) (hp : P ≠ 0) (s : Finset K)
    (hz : ∀ v : Fin m → K, (∀ i, v i ∈ s) → eval v P = 0) :
    s.card ≤ P.totalDegree := by
  by_contra! h
  exact hp (eq_zero_of_eval_zero_at_prod_finset P (fun _ ↦ s)
    (fun i ↦ (P.degreeOf_le_totalDegree i).trans_lt h) hz)


/-- Separate the projected coordinates from the parameter coordinates. -/
private theorem evalSplit (k K : Type) [Field k] [Field K] [Algebra k K]
    {t p : ℕ} (P : MvPolynomial (Fin t ⊕ Fin p) k) (v : Fin t → K) (c : Fin p → K) :
    eval v (map (aeval c : MvPolynomial (Fin p) k →ₐ[k] K).toRingHom
      ((sumAlgEquiv k (Fin t) (Fin p)) P)) = aeval (Sum.elim v c) P := by
  induction P using MvPolynomial.induction_on with
  | C x => simp
  | add P Q h₁ h₂ => simp only [map_add, h₁, h₂]
  | mul_X P j h =>
    simp only [map_mul, h]; cases j <;> simp

/-- Uniform elimination for a finite chart cover of grids.  The dimensions and charts and
exceptional polynomial are all over the same base field, independent of the eventual host. -/
theorem boundCoveredGrids (k : Type) [Field k] {I : Type} [Fintype I] {t p : ℕ}
    (d : I → ℕ) (hd : ∀ i, d i < t+p)
    (f : ∀ i, (Fin t ⊕ Fin p) → MvPolynomial (Fin (d i)) k) :
    ∃ H : MvPolynomial (Fin p) k, H ≠ 0 ∧ ∃ B : ℕ,
      ∀ (K : Type) [Field K] [Algebra k K] (c : Fin p → K),
        aeval c H ≠ 0 → ∀ (s : Finset K),
          (∀ v : Fin t → K, (∀ j, v j ∈ s) → ∃ i, ∃ z : Fin (d i) → K,
            (fun j ↦ aeval z (f i j)) = Sum.elim v c) → s.card ≤ B := by
  classical
  choose P hP hChart using fun i ↦ chartRelation k
    (show d i < Fintype.card (Fin t ⊕ Fin p) by simpa using hd i) (f i)
  let Q := ∏ i, P i
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hP i
  let A := sumAlgEquiv k (Fin t) (Fin p) Q
  have hA : A ≠ 0 := (sumAlgEquiv k (Fin t) (Fin p)).injective.ne hQ |>.trans_eq (map_zero _)
  obtain ⟨e, he⟩ := exists_coeff_ne_zero hA
  refine ⟨A.coeff e, he, A.totalDegree, ?_⟩
  intro K _ _ c hc s hs
  let φ := (aeval c : MvPolynomial (Fin p) k →ₐ[k] K).toRingHom
  have hAc : map φ A ≠ 0 := by
    intro hz
    exact hc (by simpa [coeff_map, φ] using congrArg (coeff e) hz)
  have hD : (map φ A).totalDegree ≤ A.totalDegree := Finset.sup_mono (support_map_subset ..)
  refine (gridBound K (map φ A) hAc s ?_).trans hD
  intro v hv
  obtain ⟨i, z, heq⟩ := hs v hv
  change eval v (map _ (sumAlgEquiv k (Fin t) (Fin p) Q)) = 0
  rw [evalSplit]
  simp only [Q, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (heq ▸ hChart i K z)

/-- Effective threshold for finding a good parameter over a finite extension. -/
theorem goodParameter (k K : Type) [Field k] [Field K] [Fintype K] [Algebra k K]
    {p : ℕ} (H : MvPolynomial (Fin p) k) (hn : H ≠ 0)
    (hK : H.totalDegree < Fintype.card K) : ∃ c : Fin p → K, aeval c H ≠ 0 := by
  classical
  let φ := algebraMap k K
  have hi : Function.Injective (map (σ := Fin p) φ) := map_injective φ φ.injective
  have hn' : map φ H ≠ 0 := (hi.ne hn).trans_eq (map_zero _)
  have hD : (map φ H).totalDegree ≤ H.totalDegree := Finset.sup_mono (support_map_subset ..)
  by_contra! he
  have h := gridBound K (map φ H) hn' Finset.univ (fun c _ ↦ by
    rw [← eval₂_eq_eval_map]; exact he c)
  simp only [Finset.card_univ] at h
  omega

end RootPow571.Algebra
