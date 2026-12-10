import Submission.Proof.BalanceIncidence

/-! Checked physical rank four, not a rank hypothesis about an abstract family. -/
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace Balance713
open Finset SimpleGraph
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable
noncomputable section

def squareEdges (G : SimpleGraph V) (q : SquareKey V) : Finset (Sym2 V) :=
  univ.filter (Incident G q)

@[simp] theorem mem_squareEdges (G : SimpleGraph V) (q : SquareKey V) (e : Sym2 V) :
    e ∈ squareEdges G q ↔ Incident G q e := by simp [squareEdges]

theorem incident_key_iff {G : SimpleGraph V} {r s : Rung V} (h : IsSquare G r s) (e : Sym2 V) :
    Incident G (squareKey r s) e ↔ e = s(r.1,r.2) ∨ e = s(s.1,s.2) ∨
      e = s(r.1,s.1) ∨ e = s(r.2,s.2) := by
  constructor
  · rintro ⟨a,rfl,b,_,hk⟩
    have hm := (key_eq_iff_mem_orbit r s a b).mp hk
    simp only [orbit, mem_insert, mem_singleton] at hm
    rcases hm with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
      cases h1 <;> simp [Prod.swap, Sym2.eq_swap]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨r,rfl,s,h,rfl⟩
    · exact ⟨s,rfl,r,h.symm,squareKey_symm r s⟩
    · exact ⟨(r.1,s.1),rfl,(r.2,s.2),h.transpose,squareKey_transpose r s⟩
    · exact ⟨(r.2,s.2),rfl,(r.1,s.1),h.transpose.symm,
        (squareKey_symm _ _).trans (squareKey_transpose r s)⟩

theorem squareEdges_key {G : SimpleGraph V} {r s : Rung V} (h : IsSquare G r s) :
    squareEdges G (squareKey r s) = {s(r.1,r.2), s(s.1,s.2), s(r.1,s.1), s(r.2,s.2)} := by
  classical
  ext e
  simp only [mem_squareEdges, incident_key_iff h, mem_insert, mem_singleton]

theorem squareEdges_card {G : SimpleGraph V} {q : SquareKey V} (hq : q ∈ squares G) :
    (squareEdges G q).card = 4 := by
  classical
  obtain ⟨⟨r,s⟩,h,rfl⟩ := mem_image.mp hq
  have hs : IsSquare G r s := by simpa [orientations] using h
  rw [squareEdges_key hs]
  rcases r with ⟨a,b⟩; rcases s with ⟨c,d⟩
  rcases hs with ⟨h1,h2,h3,h4,h5,h6,_⟩
  simp [h1,h2,h3,h4,h5,h6,Ne.symm h1,Ne.symm h2,Ne.symm h3,
    Ne.symm h4,Ne.symm h5,Ne.symm h6]

theorem mem_squares_iff {G : SimpleGraph V} {q : SquareKey V} :
    q ∈ squares G ↔ ∃ r s, IsSquare G r s ∧ squareKey r s = q := by
  simp only [squares, mem_image, Prod.exists, orientations, mem_filter, mem_univ, true_and]

namespace SquareWeight
variable {G : SimpleGraph V} (w : SquareWeight G)

/-- Unordered physical load, linked to R111's actual rung-kernel load below. -/
def edgeLoad (e : Sym2 V) : ℝ :=
  ∑ q ∈ squares G, if Incident G q e then w.weight q else 0

@[simp] theorem edgeLoad_mk (r : Rung V) : w.edgeLoad s(r.1,r.2) = w.load r :=
  (w.load_eq_incident r).symm

theorem edgeLoad_nonneg (e : Sym2 V) : 0 ≤ w.edgeLoad e := by
  apply sum_nonneg
  intro q _
  split_ifs <;> first | exact w.nonneg q | exact le_rfl

theorem edgeLoad_mono {v : SquareWeight G} (h : ∀ q, v.weight q ≤ w.weight q) (e : Sym2 V) :
    v.edgeLoad e ≤ w.edgeLoad e := by
  apply sum_le_sum
  intro q _
  split_ifs <;> first | exact h q | exact le_rfl

theorem incident_le_edgeLoad {q : SquareKey V} {e : Sym2 V} (h : Incident G q e) :
    w.weight q ≤ w.edgeLoad e := by
  have hq := atEdge_mem_square h.choose_spec.2
  have h0 (q : SquareKey V) (_h : q ∈ squares G) :
      0 ≤ if Incident G q e then w.weight q else 0 := by
    split_ifs <;> first | exact w.nonneg q | exact le_rfl
  unfold edgeLoad
  simpa only [if_pos h] using single_le_sum h0 hq

end SquareWeight
end
end Balance713
