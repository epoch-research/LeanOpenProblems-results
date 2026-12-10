import Submission.AlgBase

/-! A polynomial relation for a finite rational map, uniform in all field-valued points
where its denominator is nonzero. -/

namespace T571.Alg.Obstruction

open MvPolynomial

private theorem fraction_relation {k σ ι : Type} [Field k] [Fintype σ] [Fintype ι]
    (hc : Fintype.card σ < Fintype.card ι) (f : ι → FractionRing (MvPolynomial σ k)) :
    ∃ P : MvPolynomial ι k, P ≠ 0 ∧ aeval f P = 0 := by
  classical
  let R := MvPolynomial σ k
  let Q := FractionRing R
  let : Algebra.IsAlgebraic R Q := IsLocalization.isAlgebraic Q (nonZeroDivisors R)
  have hb := (IsTranscendenceBasis.mvPolynomial σ k).algebraMap_comp (A := Q)
  have hn : ¬ AlgebraicIndependent k f := by
    intro hf
    have hle := hf.cardinalMk_le_trdeg.trans_eq hb.cardinalMk_eq_trdeg.symm
    rw [Cardinal.mk_fintype, Cardinal.mk_fintype] at hle
    exact hc.not_ge (by exact_mod_cast hle)
  rw [algebraicIndependent_iff] at hn
  push Not at hn
  obtain ⟨P, hz, hP⟩ := hn
  exact ⟨P, hP, hz⟩

/-- Algebraic dependence in the fraction field is an identity in the localization at `d`,
hence holds under every specialization not killing `d`. -/
theorem rational_relation {k σ ι : Type} [Field k] [Fintype σ] [Fintype ι]
    (hc : Fintype.card σ < Fintype.card ι) (d : MvPolynomial σ k) (N : ι → MvPolynomial σ k) :
    ∃ P : MvPolynomial ι k, P ≠ 0 ∧
      ∀ (K : Type) [Field K] [Algebra k K] (φ : MvPolynomial σ k →ₐ[k] K) (y : ι → K),
        φ d ≠ 0 → (∀ i, φ d * y i = φ (N i)) → aeval y P = 0 := by
  classical
  by_cases hd : d = 0
  · subst d
    exact ⟨1, one_ne_zero, fun _ _ _ φ _ h ↦ (h (map_zero φ)).elim⟩
  let R := MvPolynomial σ k
  let Q := FractionRing R
  let S := Localization.Away d
  let η := IsScalarTower.toAlgHom k R Q
  have hη : Function.Injective η := IsFractionRing.injective R Q
  have hd' : IsUnit (η d) := isUnit_iff_ne_zero.mpr <| (map_ne_zero_iff η hη).2 hd
  let u : S →ₐ[k] Q := IsLocalization.Away.liftAlgHom d hd'
  have hu (r : R) : u (algebraMap R S r) = η r :=
    IsLocalization.Away.lift_eq (g := η.toRingHom) d hd' r
  have hi : Function.Injective u := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq (.powers d) u.toRingHom).2
    intro x y
    change _ ↔ u (algebraMap R S x) = u (algebraMap R S y)
    exact ⟨congrArg u, fun h ↦ congrArg (algebraMap R S) (hη (by simpa only [hu] using h))⟩
  let z (i : ι) : S := IsLocalization.Away.invSelf d * algebraMap R S (N i)
  have hz (i : ι) : algebraMap R S d * z i = algebraMap R S (N i) := by
    simp [z, ← mul_assoc]
  obtain ⟨P, hP, he⟩ := fraction_relation hc (fun i ↦ u (z i))
  have hloc : aeval z P = 0 := hi <| by rw [comp_aeval_apply, he, map_zero]
  refine ⟨P, hP, ?_⟩
  intro K _ _ φ y hφ hy
  let l : S →ₐ[k] K := IsLocalization.Away.liftAlgHom d (isUnit_iff_ne_zero.mpr hφ)
  have hl (r : R) : l (algebraMap R S r) = φ r :=
    IsLocalization.Away.lift_eq (g := φ.toRingHom) d (isUnit_iff_ne_zero.mpr hφ) r
  have hy' : (fun i ↦ l (z i)) = y := by
    funext i
    apply mul_left_cancel₀ hφ
    calc
      φ d * l (z i) = l (algebraMap R S d * z i) := by rw [map_mul l (algebraMap R S d) (z i), hl]
      _ = φ d * y i := by rw [hz, hl, hy]
  rw [← hy', ← comp_aeval_apply, hloc, map_zero]

end T571.Alg.Obstruction
