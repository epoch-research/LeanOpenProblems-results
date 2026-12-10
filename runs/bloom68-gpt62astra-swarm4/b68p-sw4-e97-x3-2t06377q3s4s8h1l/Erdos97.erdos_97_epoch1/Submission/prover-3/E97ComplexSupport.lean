import FormalConjecturesUtil

/-! # From strict supports in complex coordinates to convex independence in the Euclidean plane -/

open EuclideanGeometry
namespace E97
noncomputable abbrev complexPlaneIso : ℂ ≃ₗᵢ[ℝ] ℝ² := Complex.orthonormalBasisOneI.repr

theorem linear_complex_support {ι : Type*} {z : ι → ℂ}
    (hs : ∀ i, ∃ L : ℂ →ₗ[ℝ] ℝ, ∀ j, i ≠ j → L (z j) < L (z i)) :
    Function.Injective z ∧ ConvexIndep (Set.range fun i => complexPlaneIso (z i)) := by
  constructor
  · intro i j he
    by_contra hij
    obtain ⟨L, hL⟩ := hs i
    have h := hL j hij
    rw [he] at h
    exact lt_irrefl _ h
  · rintro _ ⟨i, rfl⟩ hi
    obtain ⟨L, hL⟩ := hs i
    let l : ℝ² →ₗ[ℝ] ℝ := L.comp complexPlaneIso.symm.toLinearEquiv.toLinearMap
    have hl (k : ι) : l (complexPlaneIso (z k)) = L (z k) := by
      change L (complexPlaneIso.symm (complexPlaneIso (z k))) = _
      rw [complexPlaneIso.symm_apply_apply]
    have hsub : (Set.range fun j => complexPlaneIso (z j)) \ {complexPlaneIso (z i)} ⊆
        {p | l p < L (z i)} := by
      rintro _ ⟨⟨j, rfl⟩, hne⟩
      change l (complexPlaneIso (z j)) < L (z i)
      rw [hl]
      exact hL j (by rintro rfl; exact hne rfl)
    have hlt : l (complexPlaneIso (z i)) < L (z i) :=
      convexHull_min hsub (convex_halfSpace_lt l.isLinear _) hi
    rw [hl] at hlt
    exact lt_irrefl _ hlt

theorem diff_complex_support {ι : Type*} {z d : ι → ℂ} {e : ι → ℝ}
    (hs : ∀ i j, i ≠ j →
      ((z j - z i) / d i).re + e i * ((z j - z i) / d i).im < 0) :
    Function.Injective z ∧ ConvexIndep (Set.range fun i => complexPlaneIso (z i)) := by
  apply linear_complex_support
  intro i
  refine ⟨(Complex.reLm + e i • Complex.imLm).comp (LinearMap.mulRight ℝ (d i)⁻¹), ?_⟩
  intro j hij
  change (z j / d i).re + e i * (z j / d i).im < (z i / d i).re + e i * (z i / d i).im
  have hh := hs i j hij
  simp only [sub_div, Complex.sub_re, Complex.sub_im] at hh
  linarith only [hh]

noncomputable def normalizedHeight (U N : ℂ) (e : ℝ) (z : ℂ) : ℝ :=
  ((z / U - 1) / N).re + e * ((z / U - 1) / N).im

theorem normalized_complex_support {ι : Type*} {z U N : ι → ℂ} {e : ι → ℝ}
    (hs : ∀ i j, i ≠ j →
      normalizedHeight (U i) (N i) (e i) (z j) < normalizedHeight (U i) (N i) (e i) (z i)) :
    Function.Injective z ∧ ConvexIndep (Set.range fun i => complexPlaneIso (z i)) := by
  apply diff_complex_support (d := fun i => U i * N i) (e := e)
  intro i j hij
  have h := hs i j hij
  simp only [normalizedHeight, sub_div, Complex.sub_re, Complex.sub_im] at h
  simp only [← div_div, sub_div, Complex.sub_re, Complex.sub_im]
  linarith only [h]

theorem complex_support_finset {ι : Type*} [Fintype ι] {z : ι → ℂ}
    (h : Function.Injective z ∧ ConvexIndep (Set.range fun i => complexPlaneIso (z i))) :
    Function.Injective (fun i => complexPlaneIso (z i)) ∧
      ConvexIndep (Finset.univ.image fun i => complexPlaneIso (z i) : Finset ℝ²) := by
  rw [Fintype.coe_image_univ]
  exact ⟨complexPlaneIso.injective.comp h.1, h.2⟩

end E97
