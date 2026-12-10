import Submission.LowerGeometry

/-!
# Generic projection without changing the polygon problem

A horizontal shear has determinant one. Only finitely many parameters can cause a
collision of projected coordinates. Both directions of polygon transport follow from
the exact `convexHull` image formula for an affine equivalence.
-/

open EuclideanGeometry Erdos107.Lower

namespace Erdos107.Upper

/-- The converse to `Lower.turn_zero_of_collinear`, including vertical and repeated pairs. -/
theorem collinear_of_turn_zero {a b c : ℝ²} (h : turn a b c = 0) : Collinear ℝ {a,b,c} := by
  unfold turn at h
  by_cases hx : c 0 = b 0
  · by_cases hy : c 1 = b 1
    · have he : c = b := by apply PiLp.ext; intro i; fin_cases i <;> assumption
      subst c
      simpa using collinear_pair ℝ a b
    · apply collinear_insert_of_mem_affineSpan_pair
      apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
      refine ⟨(a 1 - b 1) / (c 1 - b 1), ?_⟩
      rw [AffineMap.lineMap_apply_module']
      apply PiLp.ext
      intro i
      change (a 1 - b 1) / (c 1 - b 1) * (c i - b i) + b i = a i
      have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl <;> field_simp [sub_ne_zero.mpr hy] <;> linarith only [h]
  · apply collinear_insert_of_mem_affineSpan_pair
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    refine ⟨(a 0 - b 0) / (c 0 - b 0), ?_⟩
    rw [AffineMap.lineMap_apply_module']
    apply PiLp.ext
    intro i
    change (a 0 - b 0) / (c 0 - b 0) * (c i - b i) + b i = a i
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;> field_simp [sub_ne_zero.mpr hx] <;> linarith only [h]

theorem collinear_iff_turn_zero {a b c : ℝ²} : Collinear ℝ {a,b,c} ↔ turn a b c = 0 :=
  ⟨fun h => turn_zero_of_collinear h (by simp) (by simp) (by simp), collinear_of_turn_zero⟩

/-- Horizontal shear `(x,y) ↦ (x+ty,y)`, bundled with its linear inverse. -/
noncomputable def shear (t : ℝ) : ℝ² ≃ₗ[ℝ] ℝ² where
  toFun p := !₂[p 0 + t * p 1, p 1]
  invFun q := !₂[q 0 - t * q 1, q 1]
  left_inv p := by apply PiLp.ext; intro i; fin_cases i <;> simp
  right_inv p := by apply PiLp.ext; intro i; fin_cases i <;> simp
  map_add' p q := by apply PiLp.ext; intro i; fin_cases i <;> simp; ring
  map_smul' c p := by apply PiLp.ext; intro i; fin_cases i <;> simp [smul_eq_mul]; ring

@[simp] lemma shear_x (t : ℝ) (p : ℝ²) : shear t p 0 = p 0 + t * p 1 := rfl
@[simp] lemma shear_y (t : ℝ) (p : ℝ²) : shear t p 1 = p 1 := rfl

@[simp] lemma turn_shear (t : ℝ) (a b c : ℝ²) : turn (shear t a) (shear t b) (shear t c) = turn a b c := by
  simp only [turn, shear_x, shear_y]; ring

/-- Choose a shear by avoiding the finite set of bad quotients. -/
theorem exists_injective_shear (s : Finset ℝ²) :
    ∃ t : ℝ, Set.InjOn (fun p => shear t p 0) (s : Set ℝ²) := by
  classical
  let bad := (s ×ˢ s).image (fun ab => (ab.2 0 - ab.1 0) / (ab.1 1 - ab.2 1))
  obtain ⟨t, ht⟩ := bad.exists_notMem
  refine ⟨t, ?_⟩
  intro p hp q hq he
  change p 0 + t * p 1 = q 0 + t * q 1 at he
  by_cases ey : p 1 = q 1
  · rw [ey] at he
    apply PiLp.ext
    intro i
    fin_cases i
    · exact add_right_cancel he
    · exact ey
  · exfalso
    apply ht
    apply Finset.mem_image.mpr
    refine ⟨(p,q), Finset.mem_product.mpr ⟨hp,hq⟩, ?_⟩
    apply (div_eq_iff (sub_ne_zero.mpr ey)).mpr
    linarith only [he]

/-- Reduction of an arbitrary finite configuration in general position to `Lower.Regular`. -/
theorem exists_regular_shear {s : Finset ℝ²} (h : NonTrilinear (s : Set ℝ²)) :
    ∃ t : ℝ, Regular (s.map (shear t).toEquiv.toEmbedding) := by
  obtain ⟨t, ht⟩ := exists_injective_shear s
  refine ⟨t, ?_, ?_⟩
  · intro u hu v hv huv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hv
    rw [ht ha hb huv]
  · intro u hu v hv w hw huv hvw hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hw
    change turn (shear t a) (shear t b) (shear t c) = 0 at hz
    rw [turn_shear] at hz
    apply h ha hb hc _ _ _ (collinear_of_turn_zero hz)
    · rintro rfl; exact huv.false
    · rintro rfl; exact hvw.false
    · rintro rfl; exact (huv.trans hvw).false

/-- Convex independence transports in both directions, for *any* invertible affine chart. -/
theorem convexIndep_affine_image_iff (e : ℝ² ≃ᵃ[ℝ] ℝ²) {s : Set ℝ²} :
    ConvexIndep (e '' s) ↔ ConvexIndep s := by
  have key (p : ℝ²) : e p ∈ convexHull ℝ (e '' s \ {e p}) ↔ p ∈ convexHull ℝ (s \ {p}) := by
    have he : e '' convexHull ℝ (s \ {p}) = convexHull ℝ (e '' s \ {e p}) := calc
      _ = convexHull ℝ (e '' (s \ {p})) := e.toAffineMap.image_convexHull _
      _ = _ := by rw [Set.image_sdiff e.injective, Set.image_singleton]
    rw [← he, e.injective.mem_set_image]
  constructor
  · intro h p hp hbad
    exact h _ (Set.mem_image_of_mem e hp) ((key p).mpr hbad)
  · rintro h _ ⟨p, hp, rfl⟩ hbad
    exact h _ hp ((key p).mp hbad)

/-- Transport the *witness finset* as well as its hull exclusions. -/
theorem hasConvexNGon_affine_image (e : ℝ² ≃ᵃ[ℝ] ℝ²) {s : Set ℝ²} {n : ℕ}
    (h : HasConvexNGon n s) : HasConvexNGon n (e '' s) := by
  obtain ⟨t, hcard, hsub, ht⟩ := h
  refine ⟨t.map e.toEquiv.toEmbedding, by simpa using hcard, ?_, ?_⟩
  · rw [Finset.coe_map]; exact Set.image_mono hsub
  · rw [Finset.coe_map]; exact (convexIndep_affine_image_iff e).mpr ht

theorem hasConvexNGon_affine_image_iff (e : ℝ² ≃ᵃ[ℝ] ℝ²) {s : Set ℝ²} {n : ℕ} :
    HasConvexNGon n (e '' s) ↔ HasConvexNGon n s := by
  refine ⟨fun h => ?_, hasConvexNGon_affine_image e⟩
  have g := hasConvexNGon_affine_image e.symm h
  rwa [show e.symm '' (e '' s) = s from e.toEquiv.symm_image_image s] at g

end Erdos107.Upper
