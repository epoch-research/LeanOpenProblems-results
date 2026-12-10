import Submission.Proof.RealSupport29
import Submission.Proof.FlatDivisor17
import Submission.Proof.ConeDep17

/-! .                                                     

                                                                                  
                                                                                    
                                                                                
                                        
-/

namespace Erdos1083.RegularPatch17
open Strat FlatDivisor MvPolynomial Module
noncomputable section

/-- .                                                                                      -/
theorem tangent_range_eq_equationTangent {ι σ F : Type*} [Fintype σ] [Field F]
    (p : ι → MvPolynomial σ F) (x : σ → F) :
    tangent (Set.range p) x = equationTangent (K := F) x p := by
  ext v
  constructor
  · intro hv
    apply _root_.funext
    intro r
    change ∑ i, aeval x (pderiv i (p r)) * v i = 0
    simpa only [aeval_eq_eval, grad_apply] using
      (show grad (p r) x v = 0 from (Submodule.mem_iInf _).mp hv ⟨p r, r, rfl⟩)
  · intro hv
    apply (Submodule.mem_iInf _).mpr
    rintro ⟨_, r, rfl⟩
    change grad (p r) x v = 0
    have H := congrFun (show (evalJacobian x p).mulVecLin v = 0 from hv) r
    simpa only [grad_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, evalJacobian,
      Matrix.of_apply, Pi.zero_apply, aeval_eq_eval] using H

variable {K : Type*} [CommRing K] {n D h : ℕ}

/-- .                                                                                       -/
def equations (b : Block (Fin n) K) (ν : K →+* ℝ) : Set (MvPolynomial (Fin n) ℝ) :=
  Set.range (b.mapCoeff ν).eqn

/-- .                                                                                  -/
theorem finrank_tangent (b : Block (Fin n) K) (ν : K →+* ℝ) {x : Fin n → ℝ}
    (hx : (b.mapCoeff ν).ValidAt (eval x)) :
    finrank ℝ (tangent (equations b ν) x) = n - b.k := by
  have hv : b.ValidAt ((aeval (R := ℝ) x).toRingHom.comp (MvPolynomial.map ν)) :=
    (b.validAt_mapCoeff_iff ν x).mp hx
  have ht := hv.finrank_tangent_add_eq
  rw [Fintype.card_fin] at ht
  rw [equations, tangent_range_eq_equationTangent]
  change finrank ℝ (equationTangent x (fun i => MvPolynomial.map ν (b.eqn i))) = _
  omega

/-- .                                                                       
                                                                           -/
theorem regular_projection (b : Block (Fin n) K) (ν : K →+* ℝ)
    (hD : ∀ i, (b.eqn i).totalDegree ≤ D) {S : Set (Fin n → ℝ)}
    (hS : S ⊆ (b.mapCoeff ν).regLocus) (hh : n - b.k ≤ h) :
    ConeDep17.ProjectionCertificate (h+1) (realProbeBound n (h+1) (max 1 D)) S := by
  intro e
  have hb (i : Fin b.k) : ((b.mapCoeff ν).eqn i).totalDegree ≤ max 1 D :=
    (Block.map_totalDegree_le ν _).trans ((hD i).trans (le_max_right ..))
  obtain ⟨p, hp, hd, hz⟩ := realProbeBound_spec (b.mapCoeff ν) (fun i => X (e i)) hb
    (fun _ => (totalDegree_X _).le.trans (le_max_left ..)) (by change n < h+1+b.k; omega)
  exact ⟨p, hp, hd, fun y hy => by simpa only [eval_X, Function.comp_def] using hz y (hS hy)⟩

/-- .                                              -/
def projectionBudget (n D : ℕ) : ℕ :=
  Finset.univ.sup fun r : Fin (n+1) => realProbeBound n (r.val+1) (max 1 D)

/-- .                                                                    -/
structure SupportData (S : Set (Fin n → ℝ)) (A : Set (MvPolynomial (Fin n) ℝ)) (h D P : ℕ) : Prop where
  degree : ∀ p ∈ A, p.totalDegree ≤ D
  vanishes : ∀ x ∈ S, ∀ p ∈ A, eval x p = 0
  tangent_eq : ∀ x ∈ S, finrank ℝ (tangent A x) = h
  projection : ConeDep17.ProjectionCertificate (h+1) P S

/-- .                                                                                     
                                                                                        -/
theorem regular_support_of_degrees (b : Block (Fin n) K) (ν : K →+* ℝ)
    (hD : ∀ i, (b.eqn i).totalDegree ≤ D) {S : Set (Fin n → ℝ)} (hS : S ⊆ (b.mapCoeff ν).regLocus) :
    SupportData S (equations b ν) (n-b.k) D (projectionBudget n D) := by
  constructor
  · rintro _ ⟨i, rfl⟩
    exact (Block.map_totalDegree_le ν _).trans (hD i)
  · rintro x hx _ ⟨i, rfl⟩
    exact (hS hx).1 i
  · exact fun _ hx => finrank_tangent b ν (hS hx)
  · intro e
    obtain ⟨p, hp, hd, hz⟩ := regular_projection b ν hD hS le_rfl e
    let r : Fin (n+1) := ⟨n - b.k, by omega⟩
    exact ⟨p, hp, hd.trans (Finset.le_sup (s := Finset.univ)
      (f := fun t : Fin (n+1) => realProbeBound n (t.val+1) (max 1 D)) (Finset.mem_univ r)), hz⟩

/-- .                                                                                 -/
theorem regular_support (b : Block (Fin n) K) (ν : K →+* ℝ) (hD : b.guardedComplexity ≤ D)
    {S : Set (Fin n → ℝ)} (hS : S ⊆ (b.mapCoeff ν).regLocus) :
    SupportData S (equations b ν) (n-b.k) D (projectionBudget n D) :=
  regular_support_of_degrees b ν (fun i => (b.eqnDegree_le_guard i).trans hD) hS

/-- .                                                                                 
                                                                                          
                                                                                      -/
theorem support_of_patchAt (b : Block (Fin n) K) (ν : K →+* ℝ) (hD : b.guardedComplexity ≤ D)
    {T : Set (Fin n → ℝ)} {x : Fin n → ℝ} (hx : b.PatchAt ν T x) :
    b.PatchAt ν (T ∩ (b.mapCoeff ν).regLocus) x ∧
      SupportData (T ∩ (b.mapCoeff ν).regLocus) (equations b ν) (n-b.k) D (projectionBudget n D) :=
  ⟨⟨hx.1, Filter.inter_mem hx.2 hx.1.eventually_valid⟩, regular_support b ν hD Set.inter_subset_right⟩

end
end Erdos1083.RegularPatch17
