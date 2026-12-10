import Submission.Proof.CoreVertices

/-! Actual physical square coordinates; no directed-channel completion. -/
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace SquareCore
open Finset SimpleGraph Balance713
open scoped Classical
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable
noncomputable section

/-- The four genuine root triples of an ordinary square. -/
def AtTriple (r : WedgeKey V) (Q : SquareKey V) : Prop :=
  ∃ z : V, s(r.1,s(r.2,z)) = Q

namespace Actual
variable {G : SimpleGraph V} (w : SquareWeight G)

theorem q_eq_atTriple (p : Sym2 V) (u : V) :
    w.q p u = ∑ Q ∈ squares G, if AtTriple (p,u) Q then w.weight Q else 0 := by
  let A := univ.filter (fun z : V => s(p,s(u,z)) ∈ squares G)
  have hi : Function.Injective (fun z : V => s(p,s(u,z))) := by
    intro x y h
    exact Sym2.congr_right.mp (Sym2.congr_right.mp h)
  have he : A.image (fun z => s(p,s(u,z))) = (squares G).filter (AtTriple (p,u)) := by
    ext Q
    simp only [mem_image, mem_filter, A, mem_univ, true_and, AtTriple]
    constructor
    · rintro ⟨z,hz,rfl⟩; exact ⟨hz,z,rfl⟩
    · rintro ⟨hQ,z,rfl⟩; exact ⟨z,hQ,rfl⟩
  calc
    _ = ∑ z ∈ A, w.weight s(p,s(u,z)) := by
      simp [SquareWeight.q, SquareWeight.matrix, A, sum_filter]
    _ = ∑ Q ∈ A.image (fun z => s(p,s(u,z))), w.weight Q :=
      (sum_image (fun _ _ _ _ h => hi h)).symm
    _ = _ := by rw [he, sum_filter]

theorem total_vertexLoad : (∑ x, w.vertexLoad x) = 8 * w.mass := by
  simpa only [SquareWeight.vertexLoad, ← Fintype.sum_prod_type] using w.total_load

theorem total_vertexMass : (∑ x, w.vertexMass x) = 4 * w.mass := by
  have h := total_vertexLoad w
  simp_rw [w.vertexLoad_eq_twice] at h
  rw [← mul_sum] at h
  linarith

theorem total_triple : (∑ r : WedgeKey V, w.q r.1 r.2) = 4 * w.mass := by
  simp only [Fintype.sum_prod_type, w.total_q, ← mul_sum, w.total_demand]
  ring

theorem total_edgeLoad_ambient : (∑ e : Sym2 V, w.edgeLoad e) = 4 * w.mass := by
  rw [← w.total_edgeLoad]
  exact (sum_subset (subset_univ _) (fun e _ he => w.edgeLoad_zero_off he)).symm

theorem pair_vertex_incidence (a : V) :
    (∑ p : Sym2 V, if a ∈ p then 2 * w.demand p else 0) = w.vertexLoad a := by
  rw [sum_sym2_at]
  simp_rw [← w.total_q]
  rw [sum_comm]
  simp_rw [w.one_incidence, w.edgeLoad_mk (a,_)]
  rfl

theorem root_vertex_incidence (u : V) : (∑ p : Sym2 V, w.q p u) = w.vertexLoad u / 2 := by
  have hz (a : V) : w.q s(a,a) u = 0 := w.q_off (by simp only [isWedge_mk, ne_eq, not_true_eq_false, false_and, not_false_eq_true])
  have h := sum_sym2_twice (fun p => w.q p u) hz
  simp_rw [w.one_incidence] at h
  have he : (∑ x, w.edgeLoad s(x,u)) = w.vertexLoad u := by
    simp only [show ∀ x, s(x,u) = s(u,x) from fun _ => Sym2.eq_swap, w.edgeLoad_mk (u,_)]
    rfl
  rw [he] at h
  linarith

theorem matrix_pos_q_left {p : Sym2 V} {u z : V}
    (h : 0 < w.matrix p s(u,z)) : 0 < w.q p u :=
  h.trans_le (single_le_sum (fun x _ => w.matrix_nonneg p s(u,x)) (mem_univ z))

theorem matrix_pos_q_right {p : Sym2 V} {u z : V}
    (h : 0 < w.matrix p s(u,z)) : 0 < w.q p z := by
  apply matrix_pos_q_left w (z := u)
  simpa only [Sym2.eq_swap] using h

/-- Closure holds for EVERY actual nonnegative pack, in particular every whole-square mask. -/
theorem all_four_triples {a c u z : V}
    (h : 0 < w.matrix s(a,c) s(u,z)) :
    0 < w.q s(a,c) u ∧ 0 < w.q s(a,c) z ∧
    0 < w.q s(u,z) a ∧ 0 < w.q s(u,z) c := by
  have h' : 0 < w.matrix s(u,z) s(a,c) := by simpa only [w.matrix_symm] using h
  exact ⟨matrix_pos_q_left w h, matrix_pos_q_right w h,
    matrix_pos_q_left w h', matrix_pos_q_right w h'⟩

theorem positive_q_actual {p : Sym2 V} {u : V} (h : 0 < w.q p u) : IsWedge G (p,u) := by
  by_contra hn
  rw [w.q_off hn] at h
  exact (lt_irrefl 0 h)

/-- The same supported physical edge is active in BOTH ordered incidence roles. -/
theorem both_roles {a u : V} (h : 0 < w.edgeLoad s(a,u)) :
    (∃ c, 0 < w.q s(a,c) u) ∧ (∃ z, 0 < w.q s(u,z) a) := by
  constructor
  · rw [← w.one_incidence a u] at h
    obtain ⟨c,_,hc⟩ := (sum_pos_iff_of_nonneg (fun c _ => w.q_nonneg s(a,c) u)).mp h
    exact ⟨c,hc⟩
  · rw [← w.other_incidence a u] at h
    obtain ⟨z,_,hz⟩ := (sum_pos_iff_of_nonneg (fun z _ => w.q_nonneg s(u,z) a)).mp h
    exact ⟨z,hz⟩

end Actual

/-- Physical test nodes. The vertex node's deletion mass is L/2, not L. -/
abbrev Node (V : Type u) := Sym2 V ⊕ (Sym2 V ⊕ (V ⊕ WedgeKey V))
namespace Node
def pair (p : Sym2 V) : Node V := Sum.inl p
def edge (e : Sym2 V) : Node V := Sum.inr (Sum.inl e)
def vertex (x : V) : Node V := Sum.inr (Sum.inr (Sum.inl x))
def triple (r : WedgeKey V) : Node V := Sum.inr (Sum.inr (Sum.inr r))
def touches (G : SimpleGraph V) : Node V → SquareKey V → Prop
  | .inl p, Q => p ∈ Q
  | .inr (.inl e), Q => Incident G Q e
  | .inr (.inr (.inl x)), Q => OnVertex Q x
  | .inr (.inr (.inr r)), Q => AtTriple r Q
end Node

def nodeMass {G : SimpleGraph V} (w : SquareWeight G) (i : Node V) : ℝ :=
  ∑ Q ∈ squares G, if Node.touches G i Q then w.weight Q else 0

@[simp] theorem nodeMass_pair {G : SimpleGraph V} (w : SquareWeight G) (p : Sym2 V) :
    nodeMass w (Node.pair p) = w.demand p := by
  unfold nodeMass Node.pair Node.touches SquareWeight.demand
  apply sum_congr rfl
  intro Q _
  split_ifs <;> rfl
@[simp] theorem nodeMass_edge {G : SimpleGraph V} (w : SquareWeight G) (e : Sym2 V) :
    nodeMass w (Node.edge e) = w.edgeLoad e := rfl
@[simp] theorem nodeMass_vertex {G : SimpleGraph V} (w : SquareWeight G) (x : V) :
    nodeMass w (Node.vertex x) = w.vertexLoad x / 2 := by
  change w.vertexMass x = _
  rw [w.vertexLoad_eq_twice]; ring
@[simp] theorem nodeMass_triple {G : SimpleGraph V} (w : SquareWeight G) (r : WedgeKey V) :
    nodeMass w (Node.triple r) = w.q r.1 r.2 := (Actual.q_eq_atTriple w _ _).symm

theorem nodeMass_nonneg {G : SimpleGraph V} (w : SquareWeight G) (i : Node V) :
    0 ≤ nodeMass w i := by
  apply sum_nonneg
  intro Q _
  split_ifs <;> first | exact w.nonneg Q | exact le_rfl

theorem nodeMass_mono {G : SimpleGraph V} {w v : SquareWeight G}
    (h : ∀ Q, v.weight Q ≤ w.weight Q) (i : Node V) : nodeMass v i ≤ nodeMass w i := by
  apply sum_le_sum
  intro Q _
  split_ifs <;> first | exact h Q | exact le_rfl

/-- The exact single-ledger coefficient: 2+4+4+4=14. -/
theorem total_nodeMass {G : SimpleGraph V} (w : SquareWeight G) :
    (∑ i : Node V, nodeMass w i) = 14 * w.mass := by
  simp only [Fintype.sum_sum_type]
  change (∑ p, nodeMass w (Node.pair p)) + ((∑ e, nodeMass w (Node.edge e)) +
    ((∑ x, nodeMass w (Node.vertex x)) + ∑ r : WedgeKey V, nodeMass w (Node.triple r))) = _
  simp_rw [nodeMass_pair, nodeMass_edge, nodeMass_vertex, nodeMass_triple]
  rw [w.total_demand, Actual.total_edgeLoad_ambient, Actual.total_triple, ← sum_div, Actual.total_vertexLoad]
  ring

end
end SquareCore
