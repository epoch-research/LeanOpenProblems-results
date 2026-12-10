import Submission.AffineDegree

/-!
# Finite reduced unions and the ordinary filtered Hilbert function

Products of quotient slices separate the residue of a bounded degree polynomial
modulo the intersection. No degree shift is required in the upper estimate.
-/
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

namespace Erdos1083.Affine
open MvPolynomial Module BezoutCut
variable {k σ ι : Type*} [Field k] [Fintype σ] [Fintype ι]
local notation "Pols" => MvPolynomial σ k

/-- Bound a filtered slice on an intersection of ideals by the sum of the individual slices. -/
theorem hilb_iInf_le_sum (J : ι → Ideal Pols) (D : ℕ) :
    hilb (⨅ i, J i) D ≤ ∑ i, hilb (J i) D := by
  classical
  let I := ⨅ i, J i
  let g i : (Pols ⧸ I) →ₐ[k] (Pols ⧸ J i) := Ideal.Quotient.factorₐ k (iInf_le J i)
  let l i := (g i).toLinearMap.comp (slice I D).subtype
  have hmem i (x : slice I D) : l i x ∈ slice (J i) D := by
    obtain ⟨p,hp,hpx⟩ := x.property
    refine ⟨p,hp,?_⟩
    change Ideal.Quotient.mk (J i) p = g i x.val
    rw [← hpx]; rfl
  let L : slice I D →ₗ[k] ((i : ι) → slice (J i) D) :=
    LinearMap.pi (fun i => (l i).codRestrict _ (hmem i))
  have hin : Function.Injective L := by
    intro x y h
    apply Subtype.ext
    apply Ideal.quotientInfToPiQuotient_inj J
    funext i
    have hh := congrArg Subtype.val (congrFun h i)
    change g i x.val = g i y.val at hh
    obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective x.val
    obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective y.val
    rw [← ha,← hb] at hh ⊢
    exact hh
  have h := LinearMap.finrank_le_finrank_of_injective hin
  have hfrees (i : ι) : Module.Free k (slice (J i) D) := by infer_instance
  rw [Module.finrank_pi_fintype k (M := fun i => slice (J i) D)] at h
  exact h

/-- The ordinary filtered Hilbert rank of a reduced scheme is at most the sum
over *all* of its reduced irreducible components. -/
theorem hilb_radical_le_sum_components (I : Ideal Pols) (D : ℕ) :
    hilb I.radical D ≤ ∑ Q ∈ components I, hilb Q D := by
  classical
  have he : (⨅ Q : components I, Q.val) = I.radical := by
    rw [← I.sInf_minimalPrimes]
    apply le_antisymm
    · exact le_sInf fun Q hQ => iInf_le _ (⟨Q,mem_components.mpr hQ⟩ : components I)
    · exact le_iInf fun Q => sInf_le (mem_components.mp Q.property)
  rw [← he, Finset.sum_subtype (components I) (fun _ => Iff.rfl)]
  exact hilb_iInf_le_sum (fun Q : components I => Q.val) D

end Erdos1083.Affine

#print axioms Erdos1083.Affine.hilb_radical_le_sum_components
