import Submission.Proof.GibbsVertices

/-! Passing to the positive physical-load graph retains ALL original vertices.
The transferred SquareWeight has exactly the same kernel, loads and mass. -/
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace Gibbs713
open Finset SimpleGraph
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable
noncomputable section

theorem IsSquare.mono {G H : SimpleGraph V} (hGH : G ≤ H) {r s : Rung V}
    (h : IsSquare G r s) : IsSquare H r s := by
  rcases h with ⟨h1,h2,h3,h4,h5,h6,e1,e2,e3,e4⟩
  exact ⟨h1,h2,h3,h4,h5,h6,hGH e1,hGH e2,hGH e3,hGH e4⟩

theorem squares_mono {G H : SimpleGraph V} (hGH : G ≤ H) : squares G ⊆ squares H := by
  intro q hq
  obtain ⟨r,s,hs,rfl⟩ := mem_squares_iff.mp hq
  exact mem_squares_iff.mpr ⟨r,s,hs.mono hGH,rfl⟩

theorem incident_subgraph_iff {J G : SimpleGraph V} (hJG : J ≤ G) {q : SquareKey V}
    (hq : q ∈ squares J) (e : Sym2 V) : Incident J q e ↔ Incident G q e := by
  obtain ⟨r,s,hs,rfl⟩ := mem_squares_iff.mp hq
  rw [incident_key_iff hs, incident_key_iff (hs.mono hJG)]

theorem squareEdges_subgraph {J G : SimpleGraph V} (hJG : J ≤ G) {q : SquareKey V}
    (hq : q ∈ squares J) : squareEdges J q = squareEdges G q := by
  ext e
  simpa only [mem_squareEdges] using incident_subgraph_iff hJG hq e

theorem onVertex_iff_incident {G : SimpleGraph V} {q : SquareKey V}
    (hq : q ∈ squares G) (v : V) : OnVertex q v ↔ ∃ e, Incident G q e ∧ v ∈ e := by
  constructor
  · obtain ⟨r,s,hs,rfl⟩ := mem_squares_iff.mp hq
    rw [onVertex_key]
    rintro (rfl | rfl | rfl | rfl)
    · exact ⟨s(r.1,r.2), (incident_key_iff hs _).mpr (Or.inl rfl), by simp⟩
    · exact ⟨s(r.1,r.2), (incident_key_iff hs _).mpr (Or.inl rfl), by simp⟩
    · exact ⟨s(s.1,s.2), (incident_key_iff hs _).mpr (Or.inr (Or.inl rfl)), by simp⟩
    · exact ⟨s(s.1,s.2), (incident_key_iff hs _).mpr (Or.inr (Or.inl rfl)), by simp⟩
  · rintro ⟨e,he,hv⟩
    exact onVertex_of_incident he hv

namespace SquareWeight
variable {G : SimpleGraph V} (w : SquareWeight G)

@[simp] theorem edgeLoad_pair (x y : V) : w.edgeLoad s(x,y) = w.load (x,y) := w.edgeLoad_mk (x,y)

def supportGraph : SimpleGraph V where
  Adj x y := 0 < w.load (x,y)
  symm.symm := by
    intro x y h
    change 0 < w.load ((x,y).swap)
    rw [w.load_swap]
    exact h
  loopless.irrefl := by
    intro x hx
    exact (w.load_pos_adj hx).ne rfl

theorem supportGraph_le : w.supportGraph ≤ G := fun _ _ h => w.load_pos_adj h

theorem positive_square_supported {r s : Rung V} (h : IsSquare G r s)
    (hp : 0 < w.weight (squareKey r s)) : IsSquare w.supportGraph r s := by
  have he (e : Sym2 V) (hi : Incident G (squareKey r s) e) : 0 < w.edgeLoad e :=
    hp.trans_le (w.incident_le_edgeLoad hi)
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,?_,?_,?_,?_⟩
  · change 0 < w.load r
    simpa only [edgeLoad_pair, Prod.eta] using he s(r.1,r.2) ((incident_key_iff h _).mpr (Or.inl rfl))
  · change 0 < w.load s
    simpa only [edgeLoad_pair, Prod.eta] using he s(s.1,s.2) ((incident_key_iff h _).mpr (Or.inr (Or.inl rfl)))
  · change 0 < w.load (r.1,s.1)
    simpa only [edgeLoad_pair] using he s(r.1,s.1) ((incident_key_iff h _).mpr (Or.inr (Or.inr (Or.inl rfl))))
  · change 0 < w.load (r.2,s.2)
    simpa only [edgeLoad_pair] using he s(r.2,s.2) ((incident_key_iff h _).mpr (Or.inr (Or.inr (Or.inr rfl))))

theorem positive_mem_squares_support {q : SquareKey V} (hq : q ∈ squares G) (hp : 0 < w.weight q) :
    q ∈ squares w.supportGraph := by
  obtain ⟨r,s,hs,rfl⟩ := mem_squares_iff.mp hq
  exact mem_squares_iff.mpr ⟨r,s,w.positive_square_supported hs hp,rfl⟩

def onSupport : SquareWeight w.supportGraph where
  weight := w.weight
  nonneg := w.nonneg

@[simp] theorem onSupport_weight (q : SquareKey V) : w.onSupport.weight q = w.weight q := rfl

@[simp] theorem onSupport_kernel (r s : Rung V) : w.onSupport.kernel r s = w.kernel r s := by
  by_cases hJ : IsSquare w.supportGraph r s
  · simp [kernel,hJ,hJ.mono w.supportGraph_le]
  · by_cases hG : IsSquare G r s
    · have hz : w.weight (squareKey r s) = 0 := by
        by_contra hn
        exact hJ (w.positive_square_supported hG (lt_of_le_of_ne (w.nonneg _) (Ne.symm hn)))
      simp [kernel,hJ,hG,hz]
    · simp [kernel,hJ,hG]

@[simp] theorem onSupport_load (r : Rung V) : w.onSupport.load r = w.load r := by
  simp [load]

@[simp] theorem onSupport_edgeLoad (e : Sym2 V) : w.onSupport.edgeLoad e = w.edgeLoad e := by
  induction e using Sym2.inductionOn with
  | _ x y => simpa only [edgeLoad_pair] using w.onSupport_load (x,y)

@[simp] theorem onSupport_mass : w.onSupport.mass = w.mass := by
  have h := w.onSupport.total_load
  simp only [onSupport_load, w.total_load] at h
  linarith

@[simp] theorem onSupport_vertexLoad (v : V) : w.onSupport.vertexLoad v = w.vertexLoad v := by
  simp [vertexLoad]

theorem incident_support_pos {q : SquareKey V} {e : Sym2 V} (h : Incident w.supportGraph q e) :
    0 < w.edgeLoad e := by
  obtain ⟨r,rfl,s,hs,_⟩ := h
  rw [w.edgeLoad_mk]
  exact hs.2.2.2.2.2.2.1

theorem vertex_support_pos {q : SquareKey V} (hq : q ∈ squares w.supportGraph) {v : V}
    (hv : OnVertex q v) : 0 < w.vertexMass v := by
  obtain ⟨e,he,hve⟩ := (onVertex_iff_incident hq v).mp hv
  exact (w.incident_support_pos he).trans_le (w.edgeLoad_le_vertexMass hve)

theorem restrict_edgeLoad (U : Finset (SquareKey V)) (hU : U ⊆ squares G) (e : Sym2 V) :
    (w.restrict U).edgeLoad e = ∑ q ∈ U, if Incident G q e then w.weight q else 0 := by
  induction e using Sym2.inductionOn with
  | _ x y => simpa only [edgeLoad_pair] using w.restrict_load U hU (x,y)

theorem restrict_vertexMass (U : Finset (SquareKey V)) (hU : U ⊆ squares G) (x : V) :
    (w.restrict U).vertexMass x = ∑ q ∈ U, if OnVertex q x then w.weight q else 0 := by
  unfold vertexMass
  calc
    _ = ∑ q ∈ squares G, if q ∈ U then (if OnVertex q x then w.weight q else 0) else 0 := by
      apply sum_congr rfl
      intro q _
      by_cases hq : q ∈ U <;> by_cases hx : OnVertex q x <;> simp [restrict,hq,hx]
    _ = _ := sum_mask_subset _ _ hU _

end SquareWeight
end
end Gibbs713
