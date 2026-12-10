import Submission.Proof.BalancePhysical

/-! Adapted from pinned R133 GibbsVertices to the identical Balance713 physical-square schema.
Physical vertex incidences. Each square has TWO incident physical edges at
a vertex, so a vertex cut costs L/2, not L. All original vertices are kept. -/
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace Balance713
open Finset SimpleGraph
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable
noncomputable section

def OnVertex (q : SquareKey V) (v : V) : Prop := ∃ p ∈ q, v ∈ p

@[simp] theorem onVertex_key (r s : Rung V) (v : V) :
    OnVertex (squareKey r s) v ↔ v = r.1 ∨ v = r.2 ∨ v = s.1 ∨ v = s.2 := by
  simp only [OnVertex, squareKey, Sym2.mem_iff, exists_eq_or_imp, exists_eq_left]
  tauto

theorem onVertex_of_incident {G : SimpleGraph V} {q : SquareKey V} {e : Sym2 V} {v : V}
    (h : Incident G q e) (hv : v ∈ e) : OnVertex q v := by
  obtain ⟨r,rfl,s,_,rfl⟩ := h
  rw [onVertex_key]
  rcases Sym2.mem_iff.mp hv with hv | hv
  · exact Or.inl hv
  · exact Or.inr (Or.inl hv)

theorem incident_vertex_key {G : SimpleGraph V} {r s : Rung V} (h : IsSquare G r s) (v y : V) :
    Incident G (squareKey r s) s(v,y) ↔
      (v = r.1 ∧ (y = r.2 ∨ y = s.1)) ∨
      (v = r.2 ∧ (y = r.1 ∨ y = s.2)) ∨
      (v = s.1 ∧ (y = r.1 ∨ y = s.2)) ∨
      (v = s.2 ∧ (y = r.2 ∨ y = s.1)) := by
  rw [incident_key_iff h]
  simp only [Sym2.eq_iff]
  tauto

theorem sum_two_eq {a b : V} (hab : a ≠ b) (c : ℝ) :
    (∑ y : V, if y = a ∨ y = b then c else 0) = 2 * c := by
  classical
  calc
    _ = ∑ y : V, ((if y = a then c else 0) + (if y = b then c else 0)) := by
      apply sum_congr rfl
      intro y _
      by_cases h1 : y = a <;> by_cases h2 : y = b <;> simp_all
    _ = _ := by rw [sum_add_distrib]; simp; ring

/-- The actual two-edge vertex incidence, checked from the six square inequalities. -/
theorem square_vertex_recount {G : SimpleGraph V} {q : SquareKey V} (hq : q ∈ squares G)
    (v : V) (c : ℝ) :
    (∑ y : V, if Incident G q s(v,y) then c else 0) = if OnVertex q v then 2 * c else 0 := by
  obtain ⟨⟨⟨a,b⟩,⟨x,y⟩⟩,h,rfl⟩ := mem_image.mp hq
  have hs : IsSquare G (a,b) (x,y) := by simpa [orientations] using h
  have hh := hs
  rcases hh with ⟨h1,h2,h3,h4,h5,h6,_⟩
  simp only [incident_vertex_key hs, onVertex_key ]
  by_cases ha : v = a
  · subst v
    simpa [h1,h2,h3] using sum_two_eq h4 c
  · by_cases hb : v = b
    · subst v
      simpa [h1.symm,h4,h5] using sum_two_eq h3 c
    · by_cases hx : v = x
      · subst v
        simpa [h2.symm,h4.symm,h6] using sum_two_eq h3 c
      · by_cases hy : v = y
        · subst v
          simpa [h3.symm,h5.symm,h6.symm] using sum_two_eq h4 c
        · simp [ha,hb,hx,hy]

namespace SquareWeight
variable {G : SimpleGraph V} (w : SquareWeight G)

def vertexLoad (v : V) : ℝ := ∑ y, w.load (v,y)

def vertexMass (v : V) : ℝ := ∑ q ∈ squares G, if OnVertex q v then w.weight q else 0

theorem vertexMass_nonneg (v : V) : 0 ≤ w.vertexMass v := by
  apply sum_nonneg
  intro q _
  split_ifs <;> first | exact w.nonneg q | exact le_rfl

theorem vertexLoad_eq_twice (v : V) : w.vertexLoad v = 2 * w.vertexMass v := by
  unfold vertexLoad vertexMass
  simp_rw [w.load_eq_incident]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro q hq
  rw [square_vertex_recount hq v]
  split_ifs <;> simp

theorem vertexLoad_nonneg (v : V) : 0 ≤ w.vertexLoad v := by
  rw [w.vertexLoad_eq_twice]
  exact mul_nonneg (by norm_num) (w.vertexMass_nonneg v)

theorem vertexMass_mono {v : SquareWeight G} (h : ∀ q, v.weight q ≤ w.weight q) (x : V) :
    v.vertexMass x ≤ w.vertexMass x := by
  apply sum_le_sum
  intro q _
  split_ifs <;> first | exact h q | exact le_rfl

theorem vertexLoad_mono {v : SquareWeight G} (h : ∀ q, v.weight q ≤ w.weight q) (x : V) :
    v.vertexLoad x ≤ w.vertexLoad x := by
  rw [w.vertexLoad_eq_twice, v.vertexLoad_eq_twice]
  exact mul_le_mul_of_nonneg_left (w.vertexMass_mono h x) (by norm_num)

theorem incident_le_vertexMass {q : SquareKey V} (hq : q ∈ squares G) {x : V} (hx : OnVertex q x) :
    w.weight q ≤ w.vertexMass x := by
  unfold vertexMass
  have h0 (q : SquareKey V) (_ : q ∈ squares G) :
      0 ≤ if OnVertex q x then w.weight q else 0 := by
    split_ifs <;> first | exact w.nonneg q | exact le_rfl
  simpa only [if_pos hx] using single_le_sum h0 hq

theorem edgeLoad_le_vertexMass {e : Sym2 V} {x : V} (hx : x ∈ e) :
    w.edgeLoad e ≤ w.vertexMass x := by
  apply sum_le_sum
  intro q _
  by_cases he : Incident G q e
  · simp only [if_pos he, if_pos (onVertex_of_incident he hx)]
    exact le_rfl
  · rw [if_neg he]
    split_ifs <;> first | exact w.nonneg q | exact le_rfl

end SquareWeight
end
end Balance713
