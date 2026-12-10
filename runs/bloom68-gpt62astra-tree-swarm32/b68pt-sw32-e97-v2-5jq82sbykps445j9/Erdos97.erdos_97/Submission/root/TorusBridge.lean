import FormalConjecturesUtil
/-! # From complex exposed sites to an equidistance configuration -/
open scoped EuclideanGeometry
namespace Torus97
noncomputable section
def vec (z : ℂ) : ℝ² := WithLp.toLp 2 ![z.re,z.im]
lemma vec_injective : Function.Injective vec := by
  intro x y h
  exact Complex.ext (congrArg (fun z : ℝ² => z 0) h) (congrArg (fun z : ℝ² => z 1) h)
lemma dist_vec (z w : ℂ) : dist (vec z) (vec w) = ‖z-w‖ := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  change √(‖z.re-w.re‖ ^ 2 + ‖z.im-w.im‖ ^ 2) = ‖z - w‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, ← Real.sqrt_sq (norm_nonneg (z-w)), Complex.sq_norm]
  congr 1
  simp [Complex.normSq_apply, sq]
def Exposed {ι : Type*} (p : ι → ℂ) : Prop := ∀ i, ∃ L M : ℝ, ∀ j, j ≠ i →
  L * (p j).re + M * (p j).im < L * (p i).re + M * (p i).im

theorem exposed_injective {ι : Type*} {p : ι → ℂ} (hex : Exposed p) : Function.Injective p := by
  intro i j hij
  by_contra hn
  obtain ⟨L,M,hf⟩ := hex j
  simpa [hij] using hf i hn

lemma convex_exposed {ι : Type*} [Fintype ι] (p : ι → ℂ) (hex : Exposed p) :
    EuclideanGeometry.ConvexIndep (Finset.univ.image (vec ∘ p) : Set ℝ²) := by
  classical
  intro a ha hua
  rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
  obtain ⟨L,M,hf⟩ := hex i
  let f : ℝ² →ₗ[ℝ] ℝ := L • EuclideanSpace.projₗ 0 + M • EuclideanSpace.projₗ 1
  have hs : (↑(Finset.univ.image (vec ∘ p)) : Set ℝ²) \ {(vec ∘ p) i} ⊆
      {z : ℝ² | f z < f ((vec ∘ p) i)} := by
    rintro z ⟨hz,hn⟩
    rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
    exact hf j (fun hj => hn (by simp [hj]))
  exact (lt_irrefl (f _)) ((convexHull_min hs (convex_halfSpace_lt f.isLinear _)) hua)

theorem witness_from_data {ι : Type*} [Fintype ι] [Nonempty ι] (z : ι → ℂ) (hex : Exposed z)
    (h : ∀ x, ∃ s : Fin 4 → ι, Function.Injective s ∧ (∀ i, s i ≠ x) ∧
      ∀ i, ‖z x - z (s i)‖ = ‖z x - z (s 0)‖) :
    ∃ A : Finset ℝ², A.Nonempty ∧ EuclideanGeometry.ConvexIndep A ∧
      ∀ a ∈ A, ∃ r : ℝ, r > 0 ∧ (A.filter (fun b => dist a b = r)).card ≥ 4 := by
  classical
  let p := vec ∘ z
  have hp : Function.Injective p := vec_injective.comp (exposed_injective hex)
  refine ⟨Finset.univ.image p, Finset.univ_nonempty.image _, convex_exposed z hex, ?_⟩
  intro q hq
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨s, hs, hx, hd⟩ := h x
  refine ⟨dist (p x) (p (s 0)), dist_pos.mpr (fun e => hx 0 (hp e.symm)), ?_⟩
  have sub : (Finset.univ.image (p ∘ s)) ⊆
      (Finset.univ.image p).filter (fun y => dist (p x) y = dist (p x) (p (s 0))) := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨s i, Finset.mem_univ _, rfl⟩, by
      simpa only [p, Function.comp_apply, dist_vec] using hd i⟩
  simpa only [Finset.card_image_of_injective _ (hp.comp hs), Finset.card_fin] using
    Finset.card_le_card sub
end
end Torus97
