import Submission.Proof.ACDimension
import Submission.Proof.StratUniform

/-! .                                                          

                                                                                         
                                                                                        
                                                                                         
-/

open MvPolynomial Finset Set
open scoped Classical
noncomputable section
namespace Erdos1083.Strat

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {N J : Type*} [Fintype N] [Fintype J] [CharZero L]

/-- .                                                                                        
                                                                                          -/
theorem independent_probes_le {p : N → L} {b : Block N K}
    (h : b.ValidAt (aeval p).toRingHom) (g : J → MvPolynomial N K)
    (hind : AlgebraicIndependent K (fun i => aeval p (g i))) :
    Fintype.card J + b.k ≤ Fintype.card N := by
  have hi : AlgebraicIndependent K (fun j => aeval (pointLift K p) (g j)) := by
    apply AlgebraicIndependent.of_comp (PointField K p).val
    change AlgebraicIndependent K (fun j => ((aeval (pointLift K p) (g j) : PointField K p) : L))
    simpa only [coe_aeval_pointLift] using hind
  have hle : (Fintype.card J : Cardinal) ≤ Algebra.trdeg K (PointField K p) := by
    apply Cardinal.lift_le.mp
    simpa only [Cardinal.mk_fintype,Cardinal.lift_natCast] using hi.lift_cardinalMk_le_trdeg
  have he : (evalJacobian p b.eqn).submatrix id b.col = (aeval p).mapMatrix b.jac := rfl
  have hdet : ((evalJacobian p b.eqn).submatrix id b.col).det ≠ 0 := by
    rw [he, ←AlgHom.map_det]
    exact h.2
  have H := trdeg_add_minor_le (f := b.eqn) h.1 id b.col hdet
  rw [Fintype.card_fin] at H
  exact_mod_cast (add_le_add hle le_rfl).trans H

/-- .                                                                                            
                                                                                               
                                                  -/
theorem uniform_probe_relation {J ι : Type*} [Fintype J] (S : Set (ι ⊕ J → ℂ)) (hdef : AC.DefSet S) :
    ∃ D, ∀ u : ι → ℂ, ∀ (K : Subfield ℂ) [Countable K],
      (∀ y : J → ℂ, Sum.elim u y ∈ S →
        ∃ (n : ℕ) (b : Block (Fin n) K) (x : Fin n → ℂ) (g : J → MvPolynomial (Fin n) K),
          n < Fintype.card J + b.k ∧ b.ValidAt (aeval x).toRingHom ∧
          y = fun j => aeval x (g j)) →
      ∃ q : MvPolynomial J ℂ, q ≠ 0 ∧ q.totalDegree ≤ D ∧
        ∀ y : J → ℂ, Sum.elim u y ∈ S → aeval y q = 0 := by
  obtain ⟨D,hD⟩ := hdef.uniform_fiber_relation
  refine ⟨D, fun u K _ hg => hD u (fun hd => ?_)⟩
  obtain ⟨c,he⟩ := hdef
  rw [←he,←AC.evalCode_specialize] at hd
  obtain ⟨y,hy,hi⟩ := AC.exists_independent_of_polyDense (K := K) _ hd
  rw [AC.evalCode_specialize,he] at hy
  obtain ⟨n,b,x,g,hn,hb,rfl⟩ := hg y hy
  exact hn.not_ge (by simpa only [Fintype.card_fin] using independent_probes_le hb g hi)

end Erdos1083.Strat
end
