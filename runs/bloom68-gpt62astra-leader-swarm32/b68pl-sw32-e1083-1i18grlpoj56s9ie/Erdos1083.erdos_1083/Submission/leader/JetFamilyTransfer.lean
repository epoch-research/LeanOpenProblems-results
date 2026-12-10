import Submission.FamilyTransfer
import Submission.FrameTransfer

/-!
# Reindexing differential witnesses on a finite family of isolated components

Only the *one* polynomial vanishing on the whole chosen union is transported.
Nonstability of each component is transported separately. No chosen coordinates in
any of the component function fields, or their embeddings, enter the transfer.
-/
namespace Erdos1083.FamilyInterpolation
open Erdos1083.Affine FrameDerivation MvPolynomial

variable {k K σ γ : Type*} [Field k] [Field K] [Algebra k K] [Fintype σ]

/-- A uniform bounded transverse-equation theorem on `Fin d` implies the same
bound on any equivalently indexed polynomial ring. The cutoff `B` may be any
function of `card σ`, `L`, `r` and other parameters external to the assertion. -/
theorem jet_family_lower_of_fin {r L B : ℕ} (δ : Derivation k K K)
    (hfin : ∀ (v : Fin (Fintype.card σ) → MvPolynomial (Fin (Fintype.card σ)) K)
      (f : γ → MvPolynomial (Fin (Fintype.card σ)) K), (∀ i, (f i).totalDegree ≤ L) →
      ∀ U : Finset (Ideal (MvPolynomial (Fin (Fintype.card σ)) K)), U.Nonempty →
      (∀ q ∈ U, q ∈ (Ideal.span (Set.range f)).minimalPrimes ∧ dim K q = r) →
      (∀ q ∈ U, ∃ g ∈ q, lift δ v g ∉ q) →
      ∃ g, g.totalDegree ≤ B ∧ (∀ q ∈ U, g ∈ q) ∧ ∃ q ∈ U, lift δ v g ∉ q)
    (v : σ → MvPolynomial σ K) (f : γ → MvPolynomial σ K) (hL : ∀ i, (f i).totalDegree ≤ L)
    (U : Finset (Ideal (MvPolynomial σ K))) (hne : U.Nonempty)
    (hU : ∀ q ∈ U, q ∈ (Ideal.span (Set.range f)).minimalPrimes ∧ dim K q = r)
    (hnon : ∀ q ∈ U, ∃ g ∈ q, lift δ v g ∉ q) :
    ∃ g, g.totalDegree ≤ B ∧ (∀ q ∈ U, g ∈ q) ∧ ∃ q ∈ U, lift δ v g ∉ q := by
  classical
  let E := Fintype.equivFin σ
  let e := renameEquiv K E
  let qmap (q : Ideal (MvPolynomial σ K)) := q.map e.toRingEquiv
  let U' := U.image qmap
  let v' (j : Fin (Fintype.card σ)) := e (v (E.symm j))
  have he (p) : (e p).totalDegree = p.totalDegree := totalDegree_renameEquiv E p
  have hd (g) : e (lift δ v g) = lift δ v' (e g) := rename_lift E δ v g
  have hmem (q : Ideal (MvPolynomial σ K)) (g) : e g ∈ qmap q ↔ g ∈ q :=
    Ideal.apply_mem_of_equiv_iff (f := e.toRingEquiv)
  have hdim (q') (hq' : q' ∈ U') : q' ∈ (Ideal.span (Set.range (e ∘ f))).minimalPrimes ∧ dim K q' = r := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hq'
    obtain ⟨hm,hr⟩ := hU q hq
    constructor
    · have H := map_mem_minimalPrimes e.toRingEquiv hm
      rw [Ideal.map_span] at H
      rw [Set.range_comp]
      exact H
    · exact (dim_eq_of_equiv e q).symm.trans hr
  have hns (q') (hq' : q' ∈ U') : ∃ g ∈ q', lift δ v' g ∉ q' := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hq'
    obtain ⟨g,hg,hw⟩ := hnon q hq
    refine ⟨e g,(hmem q g).2 hg,?_⟩
    rwa [← hd, hmem]
  obtain ⟨g,hgB,hall,q',hq',hout⟩ := hfin v' (e ∘ f) (fun i => (he _).trans_le (hL i))
    U' (hne.image qmap) hdim hns
  obtain ⟨p,rfl⟩ := e.surjective g
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hq'
  exact ⟨p, (he p).symm.trans_le hgB, fun t ht => (hmem t p).1 (hall (qmap t) (Finset.mem_image_of_mem _ ht)),
    q,hq, fun hp => hout ((hd p) ▸ (hmem q _).2 hp)⟩

end Erdos1083.FamilyInterpolation

#print axioms Erdos1083.FamilyInterpolation.jet_family_lower_of_fin
