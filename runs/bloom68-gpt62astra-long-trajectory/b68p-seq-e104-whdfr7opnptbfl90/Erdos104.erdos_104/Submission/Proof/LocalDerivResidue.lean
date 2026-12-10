import Submission.Proof.LocalDerivParameter

/-! # Approximating a local integer by a constant

If all `f-c` had value one, every nonzero polynomial evaluated at `f` would have
value one (factor it over the constants). The valuation would then be trivial
on `k(f)` and hence on its algebraic extension `F`, contradicting normalization.
-/

namespace Audit104.LocalDeriv
noncomputable section
open Audit104.Height Polynomial IntermediateField
variable {k F : Type*} [Field k] [Field F] [Algebra k F] (P : Place k F)
variable [IsAlgClosed k] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F]

/-- The residue of every integral function is represented by a constant. The valuation
form includes `f = c`, unlike a strict inequality on the totalized `ord`. -/
theorem exists_residue {f : F} (hf : f ∈ P.integers) :
    ∃ c : k, P.valuation (f - algebraMap k F c) < 1 := by
  by_contra! hn
  have hone (c : k) : P.valuation (f - algebraMap k F c) = 1 :=
    le_antisymm (P.mem_integers_iff.mp (P.integers.sub_mem hf (P.algebraMap_mem_integers c))) (hn c)
  have hprod (m : Multiset k) : P.valuation (aeval f ((m.map (X - C ·)).prod)) = 1 := by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a m ih => simp [hone, ih]
  have hp (p : k[X]) (h : p ≠ 0) : P.valuation (aeval f p) = 1 := by
    obtain ⟨m, hm⟩ := splits_iff_exists_multiset.mp (IsAlgClosed.splits p)
    conv_lhs => rw [hm]
    rw [map_mul, map_mul, aeval_C, hprod, P.isTrivialOn.eq_one _ (leadingCoeff_ne_zero.mpr h),
      one_mul]
  have ht : Transcendental k f := by
    rintro ⟨p, h, he⟩
    simpa [he] using hp p h
  have := FunctionField.finiteDimensional_of_adjoin_transcendental ht
  have : P.valuation.IsTrivialOn k⟮f⟯ := ⟨fun a ha ↦ by
    obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff k (a : F)).1 a.2
    have hr : r ≠ 0 := fun h ↦ ha (by simpa [h] using hrs)
    have hs : s ≠ 0 := fun h ↦ ha (by simpa [h] using hrs)
    change P.valuation (a : F) = 1
    rw [hrs, map_div₀, hp r hr, hp s hs, div_one]⟩
  obtain ⟨x, hx⟩ := P.ord_surjective 1
  have hx₀ : x ≠ 0 := fun h ↦ by simp [h] at hx
  exact P.valuation.transcendental_of_ne_one k⟮f⟯ x hx₀
    (fun h ↦ by have := (P.ord_eq_zero_iff hx₀).2 h; omega) (IsAlgebraic.of_finite _ _)

/-- The first step of the Taylor expansion in *any* uniformizer of the place. -/
theorem exists_const_add_uniformizer_mul {x : F} (hx : P.ord x = 1) {f : F} (hf : f ∈ P.integers) :
    ∃ (c : k) (g : F), g ∈ P.integers ∧ f = algebraMap k F c + x * g := by
  obtain ⟨c, hc⟩ := exists_residue P hf
  have hx₀ : x ≠ 0 := fun h ↦ by simp [h] at hx
  refine ⟨c, (f - algebraMap k F c) / x, ?_, by field_simp; ring⟩
  rcases eq_or_ne (f - algebraMap k F c) 0 with he | he
  · simp [he]
  · have := (P.valuation_lt_one_iff_ord_pos he).1 hc
    apply P.mem_integers_iff_ord_nonneg.mpr
    rw [P.ord_div he hx₀, hx]; omega

end
end Audit104.LocalDeriv
