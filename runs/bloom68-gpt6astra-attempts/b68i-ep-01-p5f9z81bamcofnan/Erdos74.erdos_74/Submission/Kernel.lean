import Submission.KernelBranch

/-!
# A finite induced kernel for failure of a binary cut bound

The proof uses only shortest walks, parity, and finite branching. Deleting one
edge changes a component diameter bound `D` to at most `6D+3`. A non-bipartite
component has an odd closed walk of length at most `2D+1`. Branch on an edge of
this walk, delete it, and decrease the permitted number of monochromatic edges.
The union of the resulting finite edge certificates is still an obstruction.
Taking all endpoints produces an actual induced subgraph.
-/

open SimpleGraph
namespace E74

/-- An explicit bound, independent of the graph and of its vertex universe.
Here `edgeKernelBound 0 D = 2D+1` and
`edgeKernelBound (k+1) D = (2D+1) * (edgeKernelBound k (6D+3) + 1)`. -/
def kernelBound (k D : ℕ) : ℕ := 2 * Kernel.edgeKernelBound k D

@[simp] theorem kernelBound_zero (D : ℕ) : kernelBound 0 D = 4*D+2 := by
  simp only [kernelBound, Kernel.edgeKernelBound]
  ring

@[simp] theorem kernelBound_succ (k D : ℕ) :
    kernelBound (k+1) D = (2*D+1) * (kernelBound k (6*D+3) + 2) := by
  simp only [kernelBound, Kernel.edgeKernelBound]
  ring

namespace Kernel
universe u
variable {V : Type u} [Fintype V]

/-- The kernel theorem also holds for disconnected graphs, provided every
connected component satisfies the same diameter bound. -/
theorem exists_induced_kernel (G : SimpleGraph V) (k D : ℕ)
    (hD : ComponentDiamBound G D) (h : ¬ CutBound G k) :
    ∃ S : Finset V, S.card ≤ kernelBound k D ∧
      ¬ CutBound (G.induce (S : Set V)) k := by
  classical
  obtain ⟨E, hcard, _hsub, hhard⟩ := exists_edge_kernel k D G hD h
  let S : Finset V := E.biUnion Sym2.toFinset
  refine ⟨S, ?_, ?_⟩
  · calc
      S.card ≤ ∑ e ∈ E, e.toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ E, 2 := Finset.sum_le_sum fun e _ => by
        rw [Sym2.card_toFinset]
        split <;> omega
      _ = 2 * E.card := by simp [Nat.mul_comm]
      _ ≤ kernelBound k D := Nat.mul_le_mul_left 2 hcard
  · rintro ⟨c, hc⟩
    let d : V → Bool := fun x => if hx : x ∈ S then c ⟨x,hx⟩ else false
    have hs : E ∩ badEdges G d ⊆
        (badEdges (G.induce (S : Set V)) c).image (Sym2.map (Subtype.val : S → V)) := by
      intro e he
      induction e using Sym2.inductionOn with | _ x y =>
        obtain ⟨heE, heBad⟩ := Finset.mem_inter.mp he
        obtain ⟨hxy, hd⟩ := (mem_badEdges G d x y).mp heBad
        have hx : x ∈ S := Finset.mem_biUnion.mpr ⟨s(x,y), heE, by simp⟩
        have hy : y ∈ S := Finset.mem_biUnion.mpr ⟨s(x,y), heE, by simp⟩
        refine Finset.mem_image.mpr ⟨s((⟨x,hx⟩ : S),(⟨y,hy⟩ : S)), ?_, rfl⟩
        apply (mem_badEdges (G.induce (S : Set V)) c _ _).mpr
        refine ⟨hxy, ?_⟩
        simpa only [d, dif_pos hx, dif_pos hy] using hd
    have hle := (Finset.card_le_card hs).trans Finset.card_image_le
    exact (Nat.not_le_of_gt (hhard d)) (hle.trans hc)

end Kernel

universe u

/-- Every finite graph of diameter at most `D` that fails `CutBound k` has an
induced subgraph on at most `kernelBound k D` vertices that still fails it.
The statement is polymorphic in the vertex universe. -/
theorem bounded_diameter_kernel {V : Type u} [Fintype V] (G : SimpleGraph V)
    (k D : ℕ) (hD : DiamBound G D) (h : ¬ CutBound G k) :
    ∃ S : Finset V, S.card ≤ kernelBound k D ∧
      ¬ CutBound (G.induce (S : Set V)) k :=
  Kernel.exists_induced_kernel G k D (Kernel.componentDiamBound_of_diamBound hD) h

end E74
