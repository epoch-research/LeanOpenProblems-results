import Submission.HyperplaneInterp
import Submission.ShellChart

/-! # Interpolation on high-dimensional rich-shell directions

Sparse directions left after deleting the exceptional axes admit direct polynomial
interpolation.  A dense bisector section is chosen on each subproblem.  No bounds on
real algebraic varieties or on their degrees are needed in this marginal interpolation.
-/

namespace Erdos1083.AngularSelectors
open Finset Module MvPolynomial Classical
open scoped Finset RealInnerProductSpace

variable {X E σ : Type*} [MetricSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [Fintype σ]

/-- Coordinates of the homogeneous linear equation of a bisecting plane in an arbitrary
orthonormal basis. -/
noncomputable def equation (b : OrthonormalBasis σ ℝ E) (w : E) : MvPolynomial σ ℝ :=
  ∑ i, MvPolynomial.X i * C ⟪b i,w⟫

theorem eval_equation (b : OrthonormalBasis σ ℝ E) (w x : E) :
    eval (b.repr x).ofLp (equation b w) = ⟪x,w⟫ := by
  simp only [equation,map_sum,map_mul,eval_X,eval_C,b.repr_apply_apply]
  calc
    _ = ∑ i, ⟪x,b i⟫ * ⟪b i,w⟫ := sum_congr rfl (fun i _ => by rw [real_inner_comm (b i) x])
    _ = _ := b.sum_inner_mul_inner x w

theorem totalDegree_equation (b : OrthonormalBasis σ ℝ E) (w : E) :
    (equation b w).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul ..).trans (by simp)

/-- At least one pair of distinct rich-shell representatives cuts off a dense section
of the current query set. -/
theorem exists_heavy_bisector {P S R : Finset X} {v : X → E} (D : ShellChart.Data P v)
    (hS : S ⊆ P) (hR : R ⊆ D.Y) {s : ℕ} (hs : distinctDistances P ≤ s)
    (hsize : 2*(s+1) ≤ #R) :
    ∃ y ∈ R, ∃ z ∈ R, y≠z ∧ #S ≤ 2*(s+1)*#{x ∈ S | ⟪v x, v y-v z⟫=0} := by
  classical
  let A := insert 0 (distanceSet P)
  have hcard : #A ≤ s+1 := (card_insert_le ..).trans (Nat.add_le_add_right hs 1)
  have hpal (x) (hx : x ∈ S) (y) (hy : y ∈ R) : dist x y ∈ A := by
    by_cases he : x=y
    · simp [A,he]
    · exact mem_insert_of_mem (mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hS hx,D.sub (hR hy),he⟩,rfl⟩)
  let count (yz : X×X) := #{x ∈ S | dist x yz.1 = dist x yz.2}
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < #R by omega)
  obtain ⟨⟨y,z⟩,hyz,hm⟩ := exists_max_image R.offDiag count ⟨(a,b),mem_offDiag.mpr ⟨ha,hb,hab⟩⟩
  obtain ⟨hy,hz,hne⟩ := mem_offDiag.mp hyz
  have hd := RichShell.card_le_of_bounded_agreements (T := S) (s := R) ⟨a,ha⟩
    (by omega : 2*#A ≤ #R) hpal (fun r hr t ht ne => hm (r,t) (mem_offDiag.mpr ⟨hr,ht,ne⟩))
  have heq : S.filter (fun x => dist x y = dist x z) = S.filter (fun x => ⟪v x,v y-v z⟫=0) := by
    ext x
    simp only [mem_filter]
    exact and_congr_right (fun hx => D.test x (hS hx) y (hR hy) z (hR hz))
  refine ⟨y,hy,z,hz,hne,hd.trans ?_⟩
  dsimp only [count]
  rw [heq]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hcard)


end Erdos1083.AngularSelectors
