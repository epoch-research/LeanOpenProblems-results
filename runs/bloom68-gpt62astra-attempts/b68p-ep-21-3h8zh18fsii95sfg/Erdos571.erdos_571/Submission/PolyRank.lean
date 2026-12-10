import Submission.PolyInterp

/-! The recoverable block removes `a*m` generators from the coefficient and vertex field. -/
namespace TurEx.Poly
noncomputable section
open MvPolynomial

private lemma independent_card_le {K : Type} [Field K] [Algebra Over2 K] (U S : Finset K)
    (hi : AlgebraicIndepOn Over2 id (U : Set K))
    (hU : ∀ x ∈ U, x ∈ IntermediateField.adjoin Over2 (S : Set K)) : U.card ≤ S.card := by
  let M := AlgebraicIndependent.matroid Over2 K
  have hs : (U : Set K) ⊆ M.closure (S : Set K) := by
    rw [AlgebraicIndependent.matroid_closure_eq]
    intro x hx
    apply (Subalgebra.mem_algebraicClosure _ _).mpr
    apply IntermediateField.isAlgebraic_adjoin_iff.mp
    exact isAlgebraic_algebraMap (⟨x,hU x hx⟩ : IntermediateField.adjoin Over2 (S : Set K))
  have hI : M.Indep (U : Set K) := AlgebraicIndependent.matroid_indep_iff.mpr hi
  have h := hI.encard_le_eRk_of_subset hs
  rw [M.eRk_closure_eq] at h
  simpa using h.trans (M.eRk_le_encard (S : Set K))

/-- `S` contains all input and output coordinates of `m` distinct rows. Any independent
subset `U` of `S` and the coefficients has at most `#coefficients + |S| - a*m` elements. -/
theorem dimension_bound {K : Type} [Field K] [Algebra Over2 K] {b a m : ℕ}
    (c : Coeff b a m → K) (q : Fin m ↪ (XY b a → K)) (out : Fin m → Fin a → K)
    (heq : ∀ e i, out e i = eval (q e) (specialize (family b a m) c i))
    (S U : Finset K) (hq : ∀ e j, q e j ∈ S) (ho : ∀ e i, out e i ∈ S)
    (hi : AlgebraicIndepOn Over2 id (U : Set K))
    (hU : ∀ x ∈ U, x ∈ Set.range c ∨ x ∈ S) :
    U.card + a*m ≤ Fintype.card (Coeff b a m) + S.card := by
  classical
  obtain ⟨d0,hd0⟩ := family_separates q
  let R : Finset (Coeff b a m) := (Finset.univ.erase d0) ×ˢ Finset.univ
  let X := S ∪ R.image c
  let B := IntermediateField.adjoin Over2 (X : Set K)
  have fromS {x : K} (h : x ∈ S) : x ∈ B := IntermediateField.subset_adjoin _ _
    (Finset.mem_union_left _ h : x ∈ X)
  have fromR {d : Dir b a m} (hd : d ≠ d0) (i : Fin a) (k : Fin m) : c (d,i,k) ∈ B := by
    apply IntermediateField.subset_adjoin Over2 (X : Set K)
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(d,i,k),by simp [R,hd],rfl⟩)
  let z (d : Dir b a m) (e : Fin m) := project (algebraMap Over2 K (slope d)) (q e ∘ axis b a)
  have hz (d e) : z d e ∈ B := B.sum_mem fun j _ ↦ B.mul_mem (fromS (hq _ _))
    (B.toSubalgebra.pow_mem (B.algebraMap_mem (slope d)) (j : ℕ))
  have missing (i : Fin a) : ∀ k, c (d0,i,k) ∈ B := by
    apply recover B (z d0) _ hd0 (hz d0)
    intro e
    let G (d : Dir b a m) := ∑ k : Fin m, c (d,i,k) * z d e ^ (k : ℕ)
    have full : ∑ d, G d ∈ B := by
      have h := fromS (ho e i)
      rwa [heq, family_eval] at h
    have rest : ∑ d ∈ Finset.univ.erase d0, G d ∈ B := B.sum_mem fun d hd ↦ B.sum_mem
      fun k _ ↦ B.mul_mem (fromR (Finset.mem_erase.mp hd).1 i k) (B.toSubalgebra.pow_mem (hz d e) _)
    have h := B.sub_mem full rest
    simpa only [← Finset.sum_erase_add Finset.univ G (Finset.mem_univ d0), add_sub_cancel_left] using h
  have all (j : Coeff b a m) : c j ∈ B := by
    rcases j with ⟨d,i,k⟩
    rcases eq_or_ne d d0 with rfl | hd
    · exact missing i k
    · exact fromR hd i k
  have hUX : U.card ≤ X.card := independent_card_le U X hi fun x hx ↦
    (hU x hx).elim (fun ⟨j,hj⟩ ↦ hj ▸ all j) fromS
  have hcard : U.card ≤ S.card + R.card := hUX.trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add_left Finset.card_image_le _))
  have hr : R.card + a*m = Fintype.card (Coeff b a m) := by
    simp [R, Coeff, Dir, Finset.card_erase_of_mem, Nat.add_mul]
  omega
end
end TurEx.Poly
