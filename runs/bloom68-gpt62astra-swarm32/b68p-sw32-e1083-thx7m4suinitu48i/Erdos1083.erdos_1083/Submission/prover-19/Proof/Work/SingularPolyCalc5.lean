import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.LinearAlgebra.Dimension.Free

/-! # Degree certificates for vector formulas in real coordinates

`Scalar x d f` exhibits a *single* real multivariate polynomial of total degree at most
`d` valid at every point. `VectorPoly` tests a vector formula by arbitrary fixed covectors.
This allows linear changes of coordinates without any degree cost, and bilinear operations
at the sum of the two degree bounds.
-/
noncomputable section
namespace Erdos1083.SingularPolyCalc5
open MvPolynomial
open scoped RealInnerProductSpace

variable {D ι : Type*} {x : D → ι → ℝ} {d a b : ℕ}

/-- A scalar function, as a bounded-degree polynomial in the given coordinates. -/
def Scalar (x : D → ι → ℝ) (d : ℕ) (f : D → ℝ) : Prop :=
  ∃ q : MvPolynomial ι ℝ, q.totalDegree ≤ d ∧ ∀ p, eval (x p) q = f p

namespace Scalar
variable {f g : D → ℝ}

theorem mono (hf : Scalar x a f) (h : a ≤ b) : Scalar x b f := by
  obtain ⟨q,hq,he⟩ := hf
  exact ⟨q,hq.trans h,he⟩

theorem const (x : D → ι → ℝ) (d : ℕ) (c : ℝ) : Scalar x d (fun _ ↦ c) :=
  ⟨C c, by simp, fun _ ↦ eval_C ..⟩

theorem add (hf : Scalar x d f) (hg : Scalar x d g) : Scalar x d (fun p ↦ f p + g p) := by
  obtain ⟨q,hq,he⟩ := hf
  obtain ⟨r,hr,he'⟩ := hg
  exact ⟨q+r,(totalDegree_add ..).trans (max_le hq hr),fun p ↦ by rw [map_add,he,he']⟩

theorem sub (hf : Scalar x d f) (hg : Scalar x d g) : Scalar x d (fun p ↦ f p - g p) := by
  obtain ⟨q,hq,he⟩ := hf
  obtain ⟨r,hr,he'⟩ := hg
  exact ⟨q-r,(totalDegree_sub ..).trans (max_le hq hr),fun p ↦ by rw [map_sub,he,he']⟩

theorem mul (hf : Scalar x a f) (hg : Scalar x b g) : Scalar x (a+b) (fun p ↦ f p * g p) := by
  obtain ⟨q,hq,he⟩ := hf
  obtain ⟨r,hr,he'⟩ := hg
  exact ⟨q*r,(totalDegree_mul ..).trans (Nat.add_le_add hq hr),fun p ↦ by rw [map_mul,he,he']⟩

theorem sum {α : Type*} [Fintype α] {f : α → D → ℝ} (h : ∀ i, Scalar x d (f i)) :
    Scalar x d (fun p ↦ ∑ i, f i p) := by
  choose q hq he using h
  exact ⟨∑ i, q i,totalDegree_finsetSum_le (fun i _ ↦ hq i),fun p ↦ by simp only [map_sum,he]⟩

end Scalar

variable {E F G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G]

/-- All linear coordinates of a vector formula admit a global polynomial representative. -/
def VectorPoly (x : D → ι → ℝ) (d : ℕ) (f : D → E) : Prop :=
  ∀ l : E →ₗ[ℝ] ℝ, Scalar x d (fun p ↦ l (f p))

namespace VectorPoly
variable {f g : D → E} {h : D → F} {s t : D → ℝ}

theorem scalar (hs : VectorPoly x d s) : Scalar x d s := hs LinearMap.id

theorem mono (hf : VectorPoly x a f) (h : a ≤ b) : VectorPoly x b f := fun l ↦ (hf l).mono h

theorem const (x : D → ι → ℝ) (d : ℕ) (v : E) : VectorPoly x d (fun _ ↦ v) :=
  fun l ↦ Scalar.const x d (l v)

theorem id [Fintype ι] (B : Module.Basis ι ℝ E) : VectorPoly B.equivFun 1 (fun v : E ↦ v) := by
  intro l
  refine ⟨∑ i, X i * C (l (B i)),totalDegree_finsetSum_le (fun i _ ↦ ?_),fun v ↦ ?_⟩
  · exact (totalDegree_mul ..).trans (by simp)
  · simpa only [map_sum,map_mul,eval_X,eval_C,map_smul,smul_eq_mul] using
      congrArg l (B.sum_equivFun v)

theorem map (hf : VectorPoly x d f) (L : E →ₗ[ℝ] F) : VectorPoly x d (fun p ↦ L (f p)) :=
  fun l ↦ hf (l.comp L)

theorem add (hf : VectorPoly x d f) (hg : VectorPoly x d g) : VectorPoly x d (fun p ↦ f p + g p) := by
  intro l
  simpa only [map_add] using (hf l).add (hg l)

theorem sub (hf : VectorPoly x d f) (hg : VectorPoly x d g) : VectorPoly x d (fun p ↦ f p - g p) := by
  intro l
  simpa only [map_sub] using (hf l).sub (hg l)

theorem smul (hs : VectorPoly x a s) (hf : VectorPoly x b f) : VectorPoly x (a+b) (fun p ↦ s p • f p) := by
  intro l
  simpa only [map_smul,smul_eq_mul] using hs.scalar.mul (hf l)

theorem mul (hs : VectorPoly x a s) (ht : VectorPoly x b t) : VectorPoly x (a+b) (fun p ↦ s p * t p) :=
  hs.smul ht

theorem prod (hf : VectorPoly x d f) (hh : VectorPoly x d h) : VectorPoly x d (fun p ↦ (f p,h p)) := by
  simpa only [LinearMap.inl_apply,LinearMap.inr_apply,Prod.mk_add_mk,add_zero,zero_add] using
    (hf.map (LinearMap.inl ℝ E F)).add (hh.map (LinearMap.inr ℝ E F))

theorem fst {f : D → E × F} (hf : VectorPoly x d f) : VectorPoly x d (fun p ↦ (f p).1) :=
  hf.map (LinearMap.fst ..)

theorem snd {f : D → E × F} (hf : VectorPoly x d f) : VectorPoly x d (fun p ↦ (f p).2) :=
  hf.map (LinearMap.snd ..)

theorem sum {α : Type*} [Fintype α] {f : α → D → E} (h : ∀ i, VectorPoly x d (f i)) :
    VectorPoly x d (fun p ↦ ∑ i, f i p) := by
  intro l
  simpa only [map_sum] using Scalar.sum (fun i ↦ h i l)

/-- Expand just one argument of the bilinear map; all coefficients are arbitrary reals. -/
theorem bilinear [FiniteDimensional ℝ E] (hf : VectorPoly x a f) (hh : VectorPoly x b h)
    (B : E →ₗ[ℝ] F →ₗ[ℝ] G) : VectorPoly x (a+b) (fun p ↦ B (f p) (h p)) := by
  let e := Module.finBasis ℝ E
  have he (p : D) : ∑ i, e.coord i (f p) • B (e i) (h p) = B (f p) (h p) := by
    simpa only [Module.Basis.coord_apply,map_sum,map_smul,LinearMap.sum_apply,
      LinearMap.smul_apply] using congrArg (fun v ↦ B v (h p)) (e.sum_repr (f p))
  simpa only [he] using sum (fun i ↦ (hf.map (e.coord i)).smul (hh.map (B (e i))))

theorem normSq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {f : D → V} (hf : VectorPoly x a f) :
    VectorPoly x (a+a) (fun p ↦ ‖f p‖^2) := by
  simpa only [innerₗ_apply_apply,real_inner_self_eq_norm_sq] using hf.bilinear hf (innerₗ V)

end VectorPoly
end Erdos1083.SingularPolyCalc5
