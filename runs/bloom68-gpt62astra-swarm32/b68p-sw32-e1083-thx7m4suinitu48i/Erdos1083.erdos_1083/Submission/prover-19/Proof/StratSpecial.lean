import Submission.Proof.StratAnalytic
import Submission.Proof.StratBlockRank

/-! .                                                         

                                                                                                 
                                                                                                 
                                                                                              
                                                                                             
                                                                                         
-/

open MvPolynomial Matrix Filter
open scoped Topology Classical
noncomputable section
namespace Erdos1083.Strat.Block

variable {σ B C : Type*} [CommRing B] [CommRing C]

/-- .                                                                                          -/
def mapCoeff (μ : B →+* C) (b : Block σ B) : Block σ C :=
  ⟨b.k, fun i => MvPolynomial.map μ (b.eqn i), b.col⟩

@[simp] lemma mapCoeff_jac (μ : B →+* C) (b : Block σ B) :
    (b.mapCoeff μ).jac = b.jac.map (MvPolynomial.map μ) := by
  apply Matrix.ext
  intro r j
  exact pderiv_map

@[simp] lemma mapCoeff_minor (μ : B →+* C) (b : Block σ B) :
    (b.mapCoeff μ).minor = MvPolynomial.map μ b.minor := by
  unfold minor
  rw [mapCoeff_jac]
  exact ((MvPolynomial.map μ).map_det b.jac).symm

lemma mapCoeff_append (μ : B →+* C) (b : Block σ B) (i : σ) (q : MvPolynomial σ B) :
    (b.append i q).mapCoeff μ = (b.mapCoeff μ).append i (MvPolynomial.map μ q) := by
  unfold Block.mapCoeff Block.append
  congr 1
  funext j
  change MvPolynomial.map μ ((Sum.elim b.eqn fun _ => q) ((snocEquiv _).symm j)) =
    (Sum.elim (fun i => MvPolynomial.map μ (b.eqn i)) fun _ => MvPolynomial.map μ q)
      ((snocEquiv _).symm j)
  cases (snocEquiv b.k).symm j <;> rfl

@[simp] lemma mapCoeff_V (μ : B →+* C) (b : Block σ B) (i : σ) (q : MvPolynomial σ B) :
    (b.mapCoeff μ).V i (MvPolynomial.map μ q) = MvPolynomial.map μ (b.V i q) := by
  unfold V
  rw [← mapCoeff_append, mapCoeff_minor]

variable [Fintype σ] [IsNoetherianRing B]

lemma SettledAt.zero_near {H : Finset (MvPolynomial σ B)} {b : Block σ B}
    (μ : B →+* ℝ) (x : σ → ℝ) (hb : b.SettledAt H ((eval x).comp (MvPolynomial.map μ))) :
    ∀ᶠ z in 𝓝[{z : σ → ℝ | ∀ i, eval z ((b.mapCoeff μ).eqn i) = 0}] x,
      ∀ h ∈ H, eval z (MvPolynomial.map μ h) = 0 := by
  let c := b.cert H
  let Z (j : Fin c.m) := MvPolynomial.map μ (c.Z j)
  let A (i j l) := MvPolynomial.map μ (c.A i j l)
  have hc : ∀ i j, (b.mapCoeff μ).V i (Z j) = ∑ l, A i j l * Z l := by
    intro i j
    simp [Z,A,mapCoeff_V,c.closed]
  have hminor : eval x (b.mapCoeff μ).minor ≠ 0 := by
    simpa only [mapCoeff_minor, RingHom.comp_apply] using hb.1.2
  have hz := (b.mapCoeff μ).eventually_eval_eq_zero_of_closed Z A hc x hb.1.1 hminor hb.2
  filter_upwards [hz] with v hv h hh
  obtain ⟨j, he⟩ := c.covers h hh
  simpa only [←he] using hv j

/-- .                                                                                    
                                                                                                  -/
theorem exists_real_cover (H : Finset (MvPolynomial σ B)) :
    ∃ L : Finset (Block σ B), ∀ (μ : B →+* ℝ) (x : σ → ℝ),
      (∀ h ∈ H, eval x (MvPolynomial.map μ h) = 0) → ∃ b ∈ L,
      (b.mapCoeff μ).ValidAt (eval x) ∧
      ∀ᶠ z in 𝓝[{z : σ → ℝ | ∀ i, eval z ((b.mapCoeff μ).eqn i) = 0}] x,
          ∀ h ∈ H, eval z (MvPolynomial.map μ h) = 0 := by
  obtain ⟨L,hL⟩ := uniform_regular_cover (K := ℝ) H
  refine ⟨L,fun μ x h => ?_⟩
  obtain ⟨b,hb,hy⟩ := hL ((eval x).comp (MvPolynomial.map μ)) h
  exact ⟨b,hb,⟨hy.1.1,by simpa only [mapCoeff_minor, RingHom.comp_apply] using hy.1.2⟩,hy.zero_near μ x⟩

end Erdos1083.Strat.Block
end
