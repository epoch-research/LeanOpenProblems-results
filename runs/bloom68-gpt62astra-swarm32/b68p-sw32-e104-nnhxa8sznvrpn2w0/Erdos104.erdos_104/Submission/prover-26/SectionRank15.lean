import Submission.SectionSupport15

/-!
# Independent first coordinates force an independent center

For each support we clear the denominator in `Γ(X, v + (X-u)⁻¹)` over the
actual center field `k(u,v)`. We do not assume that the center is generic:
testing at `X = u` proves nonvanishing using just transcendence of `u`.
-/

open Polynomial IntermediateField Finset
open scoped Polynomial.Bivariate

namespace Erdos104.Section

variable {k E : Type*} [Field k] [Field E] [Algebra k E]

/-- A pair whose algebraic closure contains an independent pair is itself independent. -/
private theorem indepPair_of_isAlgebraic {U V z z' : E}
    (hUV : AlgebraicIndependent k ![U, V])
    (hU : IsAlgebraic k⟮z, z'⟯ U) (hV : IsAlgebraic k⟮z, z'⟯ V) :
    AlgebraicIndependent k ![z, z'] := by
  let M := AlgebraicIndependent.matroid k E
  have hI : M.Indep {U, V} := hUV.to_subtype_range' (Matrix.range_cons_cons_empty U V ![])
  -- Rank cannot increase upon passing to matroid closure.
  have hcl : ({U, V} : Set E) ⊆ M.closure {z, z'} := by
    rw [AlgebraicIndependent.matroid_closure_eq]
    simpa only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe,
      Subalgebra.mem_algebraicClosure, ← IntermediateField.isAlgebraic_adjoin_iff] using
      And.intro hU hV
  have hcard := hI.encard_le_eRk_of_subset hcl
  rw [M.eRk_closure_eq, Set.encard_pair (injective_pair_iff_ne.mp hUV.injective)] at hcard
  have hne : z ≠ z' := by
    rintro rfl
    have hc := hcard.trans (M.eRk_le_encard _)
    simp at hc
  have hJ : M.Indep {z, z'} := (Matroid.indep_iff_eRk_eq_encard_of_finite (by simp)).mpr
    ((M.eRk_le_encard _).antisymm (by rwa [Set.encard_pair hne]))
  apply AlgebraicIndependent.of_subtype_range (injective_pair_iff_ne.mpr hne)
  rw [Matrix.range_cons_cons_empty]
  exact hJ

/-- A supported first coordinate is algebraic over the center field if `u` is
transcendental. Only nonvanishing of the support polynomial is required. -/
theorem fiber_fst_isAlgebraic_of_transcendental {u v z w : E} {Γ : k[X][Y]}
    (hu : Transcendental k u) (hΓ : Γ ≠ 0) (hx : (z, w) ∈ fiber u v Γ) :
    IsAlgebraic k⟮u, v⟯ z := by
  let F := k⟮u, v⟯
  let u₀ : F := ⟨u, mem_adjoin_pair_left k u v⟩
  let v₀ : F := ⟨v, mem_adjoin_pair_right k u v⟩
  let t : F[X] := X - C u₀
  let n := Γ.natDegree
  let Q : F[X] := ∑ j ∈ range (n + 1), (Γ.coeff j).map (algebraMap k F) *
    (C v₀ * t + 1) ^ j * t ^ (n - j)
  have hQ (x : E) : aeval x Q = ∑ j ∈ range (n + 1),
      aeval x (Γ.coeff j) * (v * (x - u) + 1) ^ j * (x - u) ^ (n - j) := by
    simp [Q, t, u₀, v₀, F]
  refine ⟨Q, ?_, ?_⟩
  · -- At the pole only the top coefficient in the second variable survives.
    have htop : aeval u Q = aeval u Γ.leadingCoeff := by
      rw [hQ, sum_eq_single n]
      · simp [n]
      · intro j hj hjn
        have hpos : n - j ≠ 0 := by have := mem_range.mp hj; omega
        simp [zero_pow hpos]
      · simp
    intro hzero
    exact hu ⟨Γ.leadingCoeff, leadingCoeff_ne_zero.mpr hΓ, by simpa [hzero] using htop.symm⟩
  · -- On the circle, `1 + v(z-u) = w(z-u)`, so Q(z) = (z-u)^n Γ(z,w).
    have hc : (z - u) * (w - v) = 1 := hx.1
    have hw : v * (z - u) + 1 = w * (z - u) := by linear_combination -hc
    have hΓz : Γ.eval₂ (aeval (R := k) z).toRingHom w = 0 := hx.2
    rw [eval₂_eq_sum_range] at hΓz
    rw [hQ, hw]
    calc
      _ = (∑ j ∈ range (n + 1), aeval z (Γ.coeff j) * w ^ j) * (z - u) ^ n := by
        rw [Finset.sum_mul]
        refine sum_congr rfl fun j hj => ?_
        have hdeg : j + (n - j) = n := by have := mem_range.mp hj; omega
        simp only [mul_pow, mul_assoc, ← pow_add, hdeg]
      _ = 0 := mul_eq_zero_of_left hΓz _

/-- Two supported points with independent first coordinates force their common
center to be independent. In particular, irreducible supports qualify via
`Irreducible.ne_zero`; no hypothesis about a third point is needed. -/
theorem algebraicIndependent_center_of_supported_pair {u v z₁ w₁ z₂ w₂ : E}
    {Γ₁ Γ₂ : k[X][Y]} (hu : Transcendental k u) (hz : AlgebraicIndependent k ![z₁, z₂])
    (hΓ₁ : Γ₁ ≠ 0) (h₁ : (z₁, w₁) ∈ fiber u v Γ₁)
    (hΓ₂ : Γ₂ ≠ 0) (h₂ : (z₂, w₂) ∈ fiber u v Γ₂) : AlgebraicIndependent k ![u, v] :=
  indepPair_of_isAlgebraic hz
    (fiber_fst_isAlgebraic_of_transcendental hu hΓ₁ h₁)
    (fiber_fst_isAlgebraic_of_transcendental hu hΓ₂ h₂)

end Erdos104.Section
