import Submission.E101.Linear.BundleField

/-! # Further restrictions and finite gauge enlargement

Rank bookkeeping takes place in the images of the **same** spaces. It is
not a comparison with the full solution space of a smaller equation system.
-/
namespace E101.Bundle
open Module Submodule LinearMap Set Function
noncomputable section
variable {Ω I J : Type*}

/-- Zero extension from the retained slots; in particular no dummy degrees of
freedom are introduced by using one fixed countable ambient product. -/
def pad (b : I → Bool) : ({i // b i = true} → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun w i := if h : b i = true then w ⟨i,h⟩ else 0
  map_add' x y := by ext i; split <;> simp_all
  map_smul' c x := by ext i; split <;> simp_all

def retain (b : I → Bool) : (I → ℝ) →ₗ[ℝ] (I → ℝ) :=
  (pad b).comp (funLeft ℝ ℝ Subtype.val)

@[simp] theorem retain_apply (b : I → Bool) (w : I → ℝ) (i : I) :
    retain b w i = if b i then w i else 0 := by change dite _ _ _ = _; split <;> simp_all

theorem retain_comp (b c : I → Bool) : (retain c).comp (retain b) = retain (fun i => b i && c i) := by
  apply LinearMap.ext; intro w; funext i; cases hb : b i <;> cases hc : c i <;> simp [hb,hc]

variable [MeasurableSpace Ω]

/-- Restrict every generator, not just the members of one chosen basis. -/
def Generators.restrict (A : Generators Ω J I) (b : Ω → I → Bool) (hb : ∀ i, Measurable fun z => b z i) :
    Generators Ω J I where
  col z j := retain (b z) (A.col z j)
  meas j i := by simp only [retain_apply]; exact .ite ((hb i).eq_const true).setOf (A.meas j i) measurable_const

@[simp] theorem Generators.space_restrict (A : Generators Ω J I) (b : Ω → I → Bool) (hb) (z : Ω) :
    (A.restrict b hb).space z = (A.space z).map (retain (b z)) := by
  simp only [Generators.space,Submodule.map_span,← Set.range_comp]; rfl

/-- A spanning presentation remains spanning after any further measurable mask. -/
theorem Generators.restrict_spans (A : Generators Ω J I) {V : Submodule ℝ (I → ℝ)} {z : Ω}
    (spans : A.space z = V) (b : Ω → I → Bool) (hb) :
    (A.restrict b hb).space z = V.map (retain (b z)) := by rw [A.space_restrict,spans]

section Algebra
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- The dimension of `(U + G) / G`, computed as the image of `U` in the
ambient quotient. The gauge need not be contained in the tracked space. -/
def deficit (U G : Submodule ℝ E) : ℕ := finrank ℝ (U.map G.mkQ)

theorem deficit_le (U G : Submodule ℝ E) [FiniteDimensional ℝ U] :
    deficit U G ≤ finrank ℝ U := finrank_map_le ..

/-- A single inequality simultaneously allows restriction and replacement of
the restricted gauge by a larger one. -/
theorem deficit_map_le (U G : Submodule ℝ E) [FiniteDimensional ℝ U]
    (f : E →ₗ[ℝ] F) (H : Submodule ℝ F) (incl : G.map f ≤ H) :
    deficit (U.map f) H ≤ deficit U G := by
  let q := G.mapQ H f (map_le_iff_le_comap.mp incl)
  have he : (U.map G.mkQ).map q = (U.map f).map H.mkQ := by rw [← Submodule.map_comp, ← Submodule.map_comp, mapQ_mkQ]
  unfold deficit; rw [← he]; exact finrank_map_le ..

theorem deficit_eq_sub (U G : Submodule ℝ E) [FiniteDimensional ℝ U] [FiniteDimensional ℝ G] :
    deficit U G = finrank ℝ ↥(U ⊔ G) - finrank ℝ G := by
  let V := U ⊔ G
  let f := G.mkQ.domRestrict V
  have hR : LinearMap.range f = U.map G.mkQ := by
    simp only [f,LinearMap.range_domRestrict,V,Submodule.map_sup,mkQ_map_self,sup_bot_eq]
  have hK : finrank ℝ (ker f) = finrank ℝ G := by
    have he : (ker f).map V.subtype = G := by
      change (comap V.subtype (ker G.mkQ)).map V.subtype = G
      rw [ker_mkQ,map_comap_subtype,inf_eq_right.mpr (show G ≤ V from le_sup_right)]
    exact (Submodule.equivMapOfInjective _ V.subtype_injective _).finrank_eq.trans (congrArg (fun S : Submodule ℝ E => finrank ℝ S) he)
  have h := f.finrank_range_add_finrank_ker
  rw [hR,hK] at h; exact Nat.eq_sub_of_add_eq h

/-- Adding a genuinely new gauge member of the old sum pays at least one unit
of deficit *before* any subsequent restriction. -/
theorem deficit_lt_of_gauge (U G H : Submodule ℝ E) [FiniteDimensional ℝ U]
    [FiniteDimensional ℝ G] [FiniteDimensional ℝ H] (hGH : G < H) (hH : H ≤ U ⊔ G) :
    deficit U H < deficit U G := by
  rw [deficit_eq_sub, deficit_eq_sub, show U ⊔ H = U ⊔ G from
    le_antisymm (sup_le le_sup_left hH) (sup_le_sup_left hGH.le U)]
  have h := Submodule.finrank_lt_finrank_of_lt hGH
  have h' := Submodule.finrank_mono hH
  omega

end Algebra
end
end E101.Bundle
