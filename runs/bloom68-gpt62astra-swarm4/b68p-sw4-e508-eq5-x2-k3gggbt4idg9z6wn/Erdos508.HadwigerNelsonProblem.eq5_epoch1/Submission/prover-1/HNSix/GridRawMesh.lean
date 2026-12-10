import Submission.HNSix.GridCut
import Submission.HNSix.GridRay

/-! Construction of `RawMesh` from `CoverBlocks.square_mesh`. The finite chains are
sums of mapped square perimeters; no membership in an ordinary triangle is used. -/
namespace HNSix.Degree
open Set Metric Topology Blocks
open scoped Classical
noncomputable section

namespace Grid
private theorem sum_test {X I : Type*} [Fintype I] (s : Finset X) (D : X → I → I → Bit)
    (T : I → I → Bit) : ∑ x ∈ s, ∑ i, ∑ j, D x i j * T i j =
      ∑ i, ∑ j, (∑ x ∈ s, D x i j) * T i j := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

namespace Cut
variable {I B : Type*} [Fintype I] [Fintype B] {K : I → Set Domain} {n : ℕ} {hue : I → H}
    {W : ℂ → H → H → Prop} (g : Cut n I B K hue W)

/-- Evaluation on an arbitrary ordered-pair test reduces to its symmetrization on the border. -/
theorem boundary_test (T : I → I → Bit) :
    ∑ x ∈ g.marks, ∑ i, ∑ j, g.raw x i j * T i j =
      border (hor g.label (fun a b => T a b + T b a)) (ver g.label (fun a b => T a b + T b a)) := by
  rw [sum_test]; simp_rw [g.sum_raw]
  rw [← sum_test Finset.univ (chain g.label) T]
  simp only [chain_test,sum_rim]

/-- Convert a labeled cut with frontier and exterior stencils to the degree interface. -/
def toRawMesh (p : I → ℂ) (hp : ∀ i, ∀ z ∈ liftCluster K i, dist (p i) z ≤ (0.578 : ℝ)) :
    RawMesh I (liftCluster K) hue p W where
  marks := g.marks
  inSquare := by
    intro x hx
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hx
    simpa [Core,square] using (g.owner b).property
  raw := g.raw
  symm := fun _ => part_symm fun _ => part_symm (chain_symm g.label)
  diag := fun _ => part_diag fun _ => part_diag (chain_diag g.label)
  euler := fun _ => part_row fun _ => part_row (chain_row g.label)
  incident := fun _ _ _ _ => g.raw_incident
  noWeak := fun _ _ hc _ _ => g.raw_noWeak hc
  cancel := fun _ hx hc _ _ => g.cancel p hp hx hc
  degreeOne := by
    intro q hq
    rw [g.boundary_test]
    exact border_crossings g.hn (fun u => p (g.label u))
      (fun u => hp _ _ ⟨_,g.mem_label u,rfl⟩) hq

end Cut
end Grid

variable {G : H → Set (square 0 2000)} {M : Set (square 0 2000)} {W : ℂ → H → H → Prop} {d : ℝ}

/-- The label enumeration comes from the finite quotients in `CoverBlocks` itself. -/
@[instance_reducible] def clusterFintype (c : CoverBlocks G M (fun x => {e | W x.val e.1 e.2}) d 0.001) :
    Fintype (Σ i, c.q i) := by
  letI (i : H) : Finite (c.q i) := c.finite i
  exact Fintype.ofFinite _

/-- Raw mesh on the square of side 2000 with zero lower-left corner. The input `p` is
arbitrary subject to the stated representative-radius bound. Marks are *actual points*;
all blocks sharing a center have their chains added at that same mark. -/
def rawMeshOfCoverBlocks (c : CoverBlocks G M (fun x => {e | W x.val e.1 e.2}) d 0.001)
    (cover : ∀ x, ∃ i, x ∈ G i) (p : (Σ i, c.q i) → ℂ)
    (hp : ∀ v, ∀ z ∈ Subtype.val '' hueCluster c.q v, dist (p v) z ≤ (0.578 : ℝ)) :
    @RawMesh (Σ i, c.q i) (clusterFintype c) (fun v => Subtype.val '' hueCluster c.q v) Sigma.fst p W := by
  classical
  letI := clusterFintype c
  letI : Finite c.exc.q := c.exc.finite
  letI := Fintype.ofFinite c.exc.q
  -- Choose only the grid indices, cell sets and labels. The returned structure itself
  -- is built by `toRawMesh`, so its mark set is the image of this particular center map.
  have mesh := c.square_mesh (by norm_num)
  let n := mesh.choose
  have coarse := mesh.choose_spec.2
  let t := coarse.choose
  have fit := coarse.choose_spec.1
  have fine := coarse.choose_spec.2
  let m := fine.choose
  let N := n*m
  have hN : 0 < N := Nat.mul_pos mesh.choose_spec.1 fine.choose_spec.1
  let labels (u : Grid.Vertex N) := hueCluster_covers c.q cover (Grid.point hN u)
  let g : Grid.Cut N (Σ i, c.q i) c.exc.q (hueCluster c.q) Sigma.fst W := {
    hn := hN
    label := fun u => (labels u).choose
    mem_label := fun u => (labels u).choose_spec
    A := fun b => cellUnion (gridCell 0 2000 n) (t b)
    closed := fit.closed
    separate := fit.pairwise
    owner := fun b => (c.exc.center b).val
    near := by
      intro b z hz
      have h := c.exc.near b (fit.safe b hz)
      exact (mem_ball.mp h).trans (by norm_num)
    incident := fit.incident
    two := fine.choose_spec.2.1
    front := fine.choose_spec.2.2 }
  exact g.toRawMesh p hp

end
end HNSix.Degree
