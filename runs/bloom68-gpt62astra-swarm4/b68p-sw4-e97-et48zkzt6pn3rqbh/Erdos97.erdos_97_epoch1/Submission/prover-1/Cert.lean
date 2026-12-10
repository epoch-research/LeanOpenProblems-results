import FormalConjecturesUtil

/-! # From separating linear forms and distinct neighbors to a convex-independent finset -/

open EuclideanGeometry
noncomputable section
namespace Erdos97.Cert
variable {n k : ℕ}
def point (x y : Fin n → ℝ) (i : Fin n) : ℝ² := !₂[x i, y i]
def points (x y : Fin n → ℝ) : Finset ℝ² := Finset.univ.image (point x y)
theorem point_mem_points (x y : Fin n → ℝ) (i : Fin n) : point x y i ∈ points x y :=
  Finset.mem_image_of_mem _ (Finset.mem_univ i)
def sqDist (x y : Fin n → ℝ) (i j : Fin n) : ℝ :=
  (x i - x j) ^ 2 + (y i - y j) ^ 2
theorem dist_sq_point (x y : Fin n → ℝ) (i j : Fin n) :
    dist (point x y i) (point x y j) ^ 2 = sqDist x y i j := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]
  rfl
def StrictSupports (x y β₀ β₁ : Fin n → ℝ) : Prop :=
  ∀ i j, j ≠ i → β₀ i * x j + β₁ i * y j < β₀ i * x i + β₁ i * y i
private def form (a b : ℝ) : ℝ² →ₗ[ℝ] ℝ :=
  a • PiLp.projₗ 2 (fun _ : Fin 2 ↦ ℝ) 0 + b • PiLp.projₗ 2 (fun _ : Fin 2 ↦ ℝ) 1
theorem convexIndependent_of_support {x y β₀ β₁ : Fin n → ℝ} (hs : StrictSupports x y β₀ β₁) :
    ConvexIndependent ℝ (point x y) := by
  intro s i hi
  by_contra hnot
  let L := form (β₀ i) (β₁ i)
  have hsub : point x y '' s ⊆ {p : ℝ² | L p < L (point x y i)} := by
    rintro _ ⟨j, hj, rfl⟩
    exact hs i j (ne_of_mem_of_not_mem hj hnot)
  exact lt_irrefl (L (point x y i)) (convexHull_min hsub (convex_halfSpace_lt L.isLinear _) hi)
theorem le_card_filter_of_neighbors {x y : Fin n → ℝ} (hp : Function.Injective (point x y))
    (i : Fin n) (nbr : Fin k → Fin n) (hnbr : Function.Injective nbr) (d : ℝ)
    (hd : ∀ t, sqDist x y i (nbr t) = d) :
    k ≤ ((points x y).filter fun q ↦ dist (point x y i) q = Real.sqrt d).card := by
  calc
    k = (Finset.univ : Finset (Fin k)).card := by simp
    _ ≤ _ := by
      refine Finset.card_le_card_of_injOn (point x y ∘ nbr) ?_ (hp.comp hnbr).injOn
      intro t _
      refine Finset.mem_filter.mpr ⟨point_mem_points x y (nbr t), ?_⟩
      change dist (point x y i) (point x y (nbr t)) = Real.sqrt d
      rw [← hd t, ← dist_sq_point, Real.sqrt_sq dist_nonneg]
theorem certify (hn : 0 < n) (x y β₀ β₁ d : Fin n → ℝ) (nbr : Fin n → Fin k → Fin n)
    (hs : StrictSupports x y β₀ β₁) (hnbr : ∀ i, Function.Injective (nbr i))
    (hpos : ∀ i, 0 < d i) (hd : ∀ i t, sqDist x y i (nbr i t) = d i) :
    (points x y).Nonempty ∧ ConvexIndep (points x y : Set ℝ²) ∧
      ∀ p ∈ points x y, ∃ r : ℝ, 0 < r ∧ k ≤ ((points x y).filter fun q ↦ dist p q = r).card := by
  have hc := convexIndependent_of_support hs
  refine ⟨⟨_, point_mem_points x y ⟨0, hn⟩⟩, ?_, ?_⟩
  · rw [points, Fintype.coe_image_univ]
    exact convexIndependent_set_iff_notMem_convexHull_sdiff.mp hc.range
  · intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨Real.sqrt (d i), Real.sqrt_pos.mpr (hpos i),
      le_card_filter_of_neighbors hc.injective i (nbr i) (hnbr i) (d i) (hd i)⟩
end Erdos97.Cert
end
