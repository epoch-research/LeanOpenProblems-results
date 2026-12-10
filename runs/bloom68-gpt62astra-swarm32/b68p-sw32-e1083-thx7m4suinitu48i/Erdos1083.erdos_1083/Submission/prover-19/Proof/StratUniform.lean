import Submission.Proof.StratSpecial

/-! .                                                                     

                                                                                 
                                                                                           
                                                                                                
                                                                                         
                                                                                         
-/
open MvPolynomial Finset Filter
open scoped Topology Classical
noncomputable section
namespace Erdos1083.Strat

variable (σ : Type*) [Fintype σ] (m D : ℕ)

abbrev Mon := σ → Fin (D+1)
abbrev URing := MvPolynomial (Fin m × Mon σ D) ℤ

def expo (u : Mon σ D) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => (u i : ℕ))

lemma expo_injective : Function.Injective (expo σ D) := by
  intro u v h
  have e := Finsupp.equivFunOnFinite.symm.injective h
  exact funext fun i => Fin.ext (congrFun e i)

/-- .                                                                               -/
def modelEqn (j : Fin m) : MvPolynomial σ (URing σ m D) :=
  ∑ u : Mon σ D, monomial (expo σ D u) (X (j,u))

variable {σ m D} {K : Type*} [CommRing K]

/-- .                                                                                     -/
def coeffParam (f : Fin m → MvPolynomial σ K) : URing σ m D →+* K :=
  eval₂Hom (Int.castRingHom K) (fun z => coeff (expo σ D z.2) (f z.1))

lemma spec_modelEqn (f : Fin m → MvPolynomial σ K) (hf : ∀ j, (f j).totalDegree ≤ D)
    (j : Fin m) : MvPolynomial.map (coeffParam f) (modelEqn σ m D j) = f j := by
  classical
  apply MvPolynomial.ext
  intro e
  simp only [modelEqn, map_sum, map_monomial, coeffParam, eval₂Hom_X', coeff_sum, coeff_monomial]
  by_cases he : e ∈ Set.range (expo σ D)
  · obtain ⟨u,rfl⟩ := he
    simp [(expo_injective σ D).eq_iff]
  · have hn (u : Mon σ D) : expo σ D u ≠ e := fun hu => he ⟨u,hu⟩
    simp only [if_neg (hn _), sum_const_zero]
    by_contra hh
    have hs := mem_support_iff.mpr (Ne.symm hh : coeff e (f j) ≠ 0)
    refine he ⟨fun i => ⟨e i, ?_⟩,?_⟩
    · exact Nat.lt_succ_of_le ((le_degreeOf_of_mem_support i hs).trans
        ((degreeOf_le_totalDegree _ _).trans (hf j)))
    · exact Finsupp.equivFunOnFinite_symm_coe e

namespace Block

variable {C C' : Type*} [CommRing C] [CommRing C']

omit [Fintype σ] in
lemma mapCoeff_comp (c : Block σ K) (μ : K →+* C) (ν : C →+* C') :
    (c.mapCoeff μ).mapCoeff ν = c.mapCoeff (ν.comp μ) := by
  unfold mapCoeff
  congr 1
  funext j
  exact MvPolynomial.map_map ..

def complexity (c : Block σ K) : ℕ := max c.k (univ.sup (fun j => (c.eqn j).totalDegree))

omit [Fintype σ] in
lemma complexity_mapCoeff_le (c : Block σ K) (μ : K →+* C) :
    (mapCoeff μ c).complexity ≤ c.complexity := by
  apply max_le_max (le_refl _)
  apply Finset.sup_le
  intro j _
  refine le_trans ?_ (Finset.le_sup (f := fun j => (c.eqn j).totalDegree) (mem_univ j))
  unfold totalDegree
  exact Finset.sup_mono (MvPolynomial.support_map_subset μ _)

/-- .                                                                                          
                                                                                         -/
theorem uniform_real_patches (σ : Type*) [Fintype σ] (m D : ℕ) :
    ∃ D' : ℕ, ∀ (K : Subfield ℝ) (f : Fin m → MvPolynomial σ K),
      (∀ j, (f j).totalDegree ≤ D) → ∃ L : Finset (Block σ K),
      L.card ≤ D' ∧ (∀ c ∈ L, c.complexity ≤ D') ∧
        ∀ x : σ → ℝ, (∀ j, eval₂ K.subtype x (f j) = 0) →
          ∃ c ∈ L, (c.mapCoeff K.subtype).ValidAt (eval x) ∧
              ∀ᶠ y in 𝓝[{y : σ → ℝ | ∀ j, eval₂ K.subtype y (c.eqn j) = 0}] x,
                ∀ j, eval₂ K.subtype y (f j) = 0 := by
  classical
  let H := univ.image (modelEqn σ m D)
  obtain ⟨S,hS⟩ := exists_real_cover H
  let D' := max S.card (S.sup Block.complexity)
  refine ⟨D',fun K f hf => ⟨S.image (mapCoeff (coeffParam (D := D) f)),
    card_image_le.trans (le_max_left ..),?_,?_⟩⟩
  · intro c hc
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hc
    exact (complexity_mapCoeff_le b _).trans ((Finset.le_sup hb).trans (le_max_right ..))
  · intro x hx
    let μ : URing σ m D →+* K := coeffParam f
    let ν := K.subtype
    have hspec (p : MvPolynomial σ (URing σ m D)) (y : σ → ℝ) :
        eval y (MvPolynomial.map (ν.comp μ) p) = eval₂ ν y (MvPolynomial.map μ p) := by
      rw [← MvPolynomial.map_map,MvPolynomial.eval_map]
    have hz : ∀ p ∈ H, eval x (MvPolynomial.map (ν.comp μ) p) = 0 := by
      intro _ h
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      simpa only [hspec, μ, spec_modelEqn f hf] using hx j
    obtain ⟨b,hb,hv,hnear⟩ := hS _ _ hz
    refine ⟨b.mapCoeff μ, mem_image.mpr ⟨b,hb,rfl⟩, ?_,?_⟩
    · rw [mapCoeff_comp]; exact hv
    · have hs : {y : σ → ℝ | ∀ j, eval₂ ν y ((b.mapCoeff μ).eqn j) = 0} =
          {y | ∀ j, eval y ((b.mapCoeff (ν.comp μ)).eqn j) = 0} := by
        ext y
        change (∀ j, eval₂ ν y (MvPolynomial.map μ (b.eqn j)) = 0) ↔
          (∀ j, eval y (MvPolynomial.map (ν.comp μ) (b.eqn j)) = 0)
        simp only [hspec]
      rw [hs]
      filter_upwards [hnear] with y hy j
      have hz := hy _ (show modelEqn σ m D j ∈ H from mem_image.mpr ⟨j,mem_univ _,rfl⟩)
      simpa only [hspec, μ, spec_modelEqn f hf] using hz

end Block
end Erdos1083.Strat
end
