import FormalConjecturesUtil

/-! # Orthogonality of complete equal-distance rectangles

For pairs of points, the differences along the two sides of a complete
bipartite family of equal-distance incidences span orthogonal subspaces
for the nondegenerate split inner-product form.
-/

namespace Erdos1083.NullPairs

open scoped Pointwise EuclideanGeometry

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Two source/target pairs form an edge when their source and target distances agree. -/
def EqualDist (x y : V × W) : Prop := dist x.1 y.1 = dist x.2 y.2

/-- The bilinear form given by the difference of the source and target inner products. -/
noncomputable def splitForm (V W : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] : LinearMap.BilinForm ℝ (V × W) :=
  LinearMap.BilinForm.comp (innerₗ V) (LinearMap.fst ℝ V W) (LinearMap.fst ℝ V W) -
  LinearMap.BilinForm.comp (innerₗ W) (LinearMap.snd ℝ V W) (LinearMap.snd ℝ V W)

@[simp] theorem splitForm_apply (x y : V × W) :
    splitForm V W x y = inner ℝ x.1 y.1 - inner ℝ x.2 y.2 := rfl

/-- Split signature does not impair nondegeneracy on the product space. -/
theorem splitForm_nondegenerate : (splitForm V W).Nondegenerate := by
  constructor <;> rintro ⟨x,y⟩ h
  all_goals
    have hx := h (x,0)
    have hy := h (0,y)
    simp only [splitForm_apply, inner_zero_right, inner_zero_left, sub_zero, zero_sub,
      neg_eq_zero, inner_self_eq_zero] at hx hy
    simp [hx, hy]

/-- Polarization over the four corners of a rectangle gives split orthogonality. -/
theorem splitForm_sub_sub_of_four {x x' y y' : V × W}
    (h₁ : EqualDist x y) (h₂ : EqualDist x y')
    (h₃ : EqualDist x' y) (h₄ : EqualDist x' y') :
    splitForm V W (x - x') (y - y') = 0 := by
  have step {p q : V × W} (h : EqualDist p q) :
      ‖p.1‖ ^ 2 - 2 * inner ℝ p.1 q.1 + ‖q.1‖ ^ 2 =
        ‖p.2‖ ^ 2 - 2 * inner ℝ p.2 q.2 + ‖q.2‖ ^ 2 := by
    rw [← norm_sub_sq_real, ← norm_sub_sq_real, ← dist_eq_norm, ← dist_eq_norm, h]
  simp only [splitForm_apply, Prod.fst_sub, Prod.snd_sub, inner_sub_left, inner_sub_right]
  linarith only [step h₁, step h₂, step h₃, step h₄]

/-- Directions on opposite sides of a complete equal-distance biclique are split orthogonal. -/
theorem vectorSpan_le_orthogonal {A B : Set (V × W)}
    (h : ∀ x ∈ A, ∀ y ∈ B, EqualDist x y) :
    vectorSpan ℝ B ≤ (splitForm V W).orthogonal (vectorSpan ℝ A) := by
  rw [vectorSpan_def, Submodule.span_le]
  intro v hv
  obtain ⟨y, hy, y', hy', rfl⟩ := Set.mem_vsub.mp hv
  apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
  intro u hu
  let f := (splitForm V W).flip (y - y')
  have hf : vectorSpan ℝ A ≤ LinearMap.ker f := by
    rw [vectorSpan_def, Submodule.span_le]
    intro z hz
    obtain ⟨x, hx, x', hx', rfl⟩ := Set.mem_vsub.mp hz
    exact splitForm_sub_sub_of_four (h _ hx _ hy) (h _ hx _ hy') (h _ hx' _ hy) (h _ hx' _ hy')
  exact hf hu

/-- Opposite affine ranks add to at most the dimension of the ambient product. -/
theorem finrank_vectorSpan_add_le [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {A B : Set (V × W)} (h : ∀ x ∈ A, ∀ y ∈ B, EqualDist x y) :
    Module.finrank ℝ (vectorSpan ℝ A) + Module.finrank ℝ (vectorSpan ℝ B) ≤
      Module.finrank ℝ V + Module.finrank ℝ W := by
  have h₁ := Submodule.finrank_mono (vectorSpan_le_orthogonal h)
  rw [LinearMap.BilinForm.finrank_orthogonal splitForm_nondegenerate] at h₁
  have h₂ := Submodule.finrank_le (vectorSpan ℝ A)
  rw [Module.finrank_prod] at h₁ h₂
  omega

/-- In the equal-distance graph on pairs of points of `ℝ^d`, the ambient bound is `2*d`. -/
theorem euclidean_finrank_add_le {d : ℕ} {A B : Set ((ℝ^d) × (ℝ^d))}
    (h : ∀ x ∈ A, ∀ y ∈ B, dist x.1 y.1 = dist x.2 y.2) :
    Module.finrank ℝ (vectorSpan ℝ A) + Module.finrank ℝ (vectorSpan ℝ B) ≤ 2 * d := by
  simpa only [two_mul, finrank_euclideanSpace_fin] using finrank_vectorSpan_add_le h

/-- Projection dimension plus the dimension of any individual fiber is bounded by
    the affine dimension of the original set. -/
theorem finrank_fst_add_fiber_le [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (A : Set (V × W)) (a : V) :
    Module.finrank ℝ (vectorSpan ℝ (Prod.fst '' A)) +
      Module.finrank ℝ (vectorSpan ℝ {b : W | (a,b) ∈ A}) ≤ Module.finrank ℝ (vectorSpan ℝ A) := by
  let U := vectorSpan ℝ A
  let F := vectorSpan ℝ {b : W | (a,b) ∈ A}
  let f := (LinearMap.fst ℝ V W).domRestrict U
  have hr : f.range = vectorSpan ℝ (Prod.fst '' A) := by
    rw [show f.range = _ from LinearMap.range_domRestrict U _]
    exact (LinearMap.fst ℝ V W).toAffineMap.map_vectorSpan
  have hF : F ≤ U.comap (LinearMap.inr ℝ V W) := by
    change vectorSpan ℝ _ ≤ _
    rw [vectorSpan_def, Submodule.span_le]
    rintro z hz
    obtain ⟨b, hb, b', hb', rfl⟩ := Set.mem_vsub.mp hz
    change (0, b - b') ∈ vectorSpan ℝ A
    rw [show ((0,b-b') : V × W) = (a,b) - (a,b') by ext <;> simp]
    exact vsub_mem_vectorSpan ℝ hb hb'
  let g : F →ₗ[ℝ] U := LinearMap.codRestrict U (((LinearMap.inr ℝ V W).domRestrict F))
    (fun x => hF x.property)
  let i : F →ₗ[ℝ] f.ker := LinearMap.codRestrict f.ker g (fun _ => by rfl)
  have hi : Function.Injective i := by
    intro x y hxy
    exact Subtype.ext (congrArg (fun z : f.ker => z.1.1.2) hxy)
  have hs := LinearMap.finrank_le_finrank_of_injective hi
  calc
    _ = Module.finrank ℝ f.range + Module.finrank ℝ F := by rw [hr]
    _ ≤ Module.finrank ℝ f.range + Module.finrank ℝ f.ker := by omega
    _ = _ := LinearMap.finrank_range_add_finrank_ker f

omit [InnerProductSpace ℝ V] [InnerProductSpace ℝ W] in
/-- A fiber of one side of a null biclique is contained in a sphere determined by any
    vertex of the opposite side. -/
theorem fiber_subset_sphere {A B : Set (V × W)} (h : ∀ x ∈ A, ∀ y ∈ B, EqualDist x y)
    {y : V × W} (hy : y ∈ B) (a : V) :
    {b : W | (a,b) ∈ A} ⊆ Metric.sphere y.2 (dist a y.1) := by
  intro b hb
  exact (h (a,b) hb y hy).symm

end Erdos1083.NullPairs
