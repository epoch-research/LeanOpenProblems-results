import Submission.Proof.Gibbs713
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-! One physical cut, charged to actual OLD loads. Positive-load support
reduction is separate and has zero mass cost, not a physical-edge bill. -/
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
namespace Retune713
open Finset SimpleGraph Gibbs713
open scoped Classical
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable
noncomputable section

theorem square_survives_cut {G : SimpleGraph V} (C : Finset (Sym2 V))
    {q : SquareKey V} (hq : q ∈ squares G) :
    q ∈ squares (G.deleteEdges C) ↔ ∀ e ∈ C, ¬Incident G q e := by
  constructor
  · intro h e he hi
    have hi' := (incident_subgraph_iff (G.deleteEdges_le C) h e).mpr hi
    have hm := incident_mem_edges hi'
    rw [edgeFinset_deleteEdges] at hm
    exact (mem_sdiff.mp hm).2 he
  · intro h
    obtain ⟨r,s,hs,rfl⟩ := mem_squares_iff.mp hq
    have hn (e : Sym2 V) (hi : Incident G (squareKey r s) e) : e ∉ C :=
      fun he => h e he hi
    refine mem_squares_iff.mpr ⟨r,s,?_,rfl⟩
    rcases hs with ⟨h1,h2,h3,h4,h5,h6,e1,e2,e3,e4⟩
    have hs : IsSquare G r s := ⟨h1,h2,h3,h4,h5,h6,e1,e2,e3,e4⟩
    exact ⟨h1,h2,h3,h4,h5,h6,
      (deleteEdges_adj.mpr ⟨e1,hn _ ((incident_key_iff hs _).mpr (Or.inl rfl))⟩),
      (deleteEdges_adj.mpr ⟨e2,hn _ ((incident_key_iff hs _).mpr (Or.inr (Or.inl rfl)))⟩),
      (deleteEdges_adj.mpr ⟨e3,hn _ ((incident_key_iff hs _).mpr (Or.inr (Or.inr (Or.inl rfl))))⟩),
      (deleteEdges_adj.mpr ⟨e4,hn _ ((incident_key_iff hs _).mpr (Or.inr (Or.inr (Or.inr rfl))))⟩)⟩

namespace PhysicalCut
variable {G : SimpleGraph V} (w : SquareWeight G) (C : Finset (Sym2 V))

def pack : SquareWeight G := w.restrict (squares (G.deleteEdges C))

theorem weight_le (q : SquareKey V) : (pack w C).weight q ≤ w.weight q := w.restrict_le _ q

theorem support_le : (pack w C).supportGraph ≤ G.deleteEdges C := by
  intro x y hxy
  have hp : 0 < (pack w C).load (x,y) := hxy
  obtain ⟨s,_,hs⟩ := (sum_pos_iff_of_nonneg (fun s _ => (pack w C).kernel_nonneg (x,y) s)).mp hp
  have hsq : IsSquare G (x,y) s := by
    by_contra h
    simp only [SquareWeight.kernel,if_neg h] at hs
    exact lt_irrefl 0 hs
  have hq : squareKey (x,y) s ∈ squares (G.deleteEdges C) := by
    by_contra h
    rw [SquareWeight.kernel,if_pos hsq] at hs
    change 0 < if squareKey (x,y) s ∈ squares (G.deleteEdges C) then w.weight (squareKey (x,y) s) else 0 at hs
    rw [if_neg h] at hs
    exact lt_irrefl 0 hs
  have hi := (incident_subgraph_iff (G.deleteEdges_le C) hq s(x,y)).mpr
    ((incident_key_iff hsq _).mpr (Or.inl rfl))
  exact mem_edgeFinset.mp (incident_mem_edges hi)

/-- Union bound on actually removed squares, each key counted once. -/
theorem mass_bill : w.mass - (pack w C).mass ≤ ∑ e ∈ C, w.edgeLoad e := by
  have hpoint (q : SquareKey V) (hq : q ∈ squares G) :
      w.weight q - (pack w C).weight q ≤ ∑ e ∈ C, if Incident G q e then w.weight q else 0 := by
    by_cases hq' : q ∈ squares (G.deleteEdges C)
    · simp only [pack,SquareWeight.restrict,if_pos hq',sub_self]
      exact sum_nonneg (fun e _ => by split_ifs <;> first | exact w.nonneg q | exact le_rfl)
    · have hex : ∃ e ∈ C, Incident G q e := by
        by_contra h
        push Not at h
        exact hq' ((square_survives_cut C hq).mpr h)
      obtain ⟨e,he,hi⟩ := hex
      simp only [pack,SquareWeight.restrict,if_neg hq',sub_zero]
      have hle := single_le_sum (s := C) (f := fun e => if Incident G q e then w.weight q else 0)
        (fun e _ => by split_ifs <;> first | exact w.nonneg q | exact le_rfl) he
      simpa only [if_pos hi] using hle
  calc
    _ = ∑ q ∈ squares G, (w.weight q - (pack w C).weight q) := by
      rw [sum_sub_distrib]; rfl
    _ ≤ ∑ q ∈ squares G, ∑ e ∈ C, if Incident G q e then w.weight q else 0 :=
      sum_le_sum hpoint
    _ = ∑ e ∈ C, w.edgeLoad e := by rw [sum_comm]; rfl

end PhysicalCut
end
end Retune713
