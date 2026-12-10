import FormalConjecturesUtil

open SimpleGraph Finset
namespace Erdos184.Highmin
open scoped Classical

/-- A nonempty simple path with its ordered endpoints. -/
structure Stroke {V : Type*} (G : SimpleGraph V) where
  s : V
  t : V
  walk : G.Walk s t
  path : walk.IsPath
  ne : s ≠ t

namespace Stroke
variable {V : Type*} {G H : SimpleGraph V}

noncomputable def vert (p : Stroke G) : Finset V := p.walk.support.toFinset
noncomputable def edges (p : Stroke G) : Finset (Sym2 V) := p.walk.edges.toFinset
noncomputable def ends (p : Stroke G) : Finset V := {p.s, p.t}

def rev (p : Stroke G) : Stroke G := ⟨p.t,p.s,p.walk.reverse,p.path.reverse,p.ne.symm⟩

def lift (p : Stroke G) (h : G ≤ H) : Stroke H :=
  ⟨p.s,p.t,p.walk.mapLe h,(Walk.isPath_mapLe h).2 p.path,p.ne⟩

@[simp] theorem rev_s (p : Stroke G) : p.rev.s = p.t := rfl
@[simp] theorem rev_t (p : Stroke G) : p.rev.t = p.s := rfl
@[simp] theorem rev_edges (p : Stroke G) : p.rev.edges = p.edges := by
  simp [edges,rev]
@[simp] theorem rev_vert (p : Stroke G) : p.rev.vert = p.vert := by simp [vert,rev]
@[simp] theorem rev_ends (p : Stroke G) : p.rev.ends = p.ends := by ext; simp [ends,or_comm]
@[simp] theorem lift_s (p : Stroke G) (h : G ≤ H) : (p.lift h).s = p.s := rfl
@[simp] theorem lift_t (p : Stroke G) (h : G ≤ H) : (p.lift h).t = p.t := rfl
@[simp] theorem lift_edges (p : Stroke G) (h : G ≤ H) : (p.lift h).edges = p.edges := by
  simp [edges,lift,Walk.edges_mapLe_eq_edges]
@[simp] theorem lift_vert (p : Stroke G) (h : G ≤ H) : (p.lift h).vert = p.vert := by
  simp [vert,lift,Walk.support_mapLe_eq_support]
@[simp] theorem lift_ends (p : Stroke G) (h : G ≤ H) : (p.lift h).ends = p.ends := rfl
@[simp] theorem s_mem_ends (p : Stroke G) : p.s ∈ p.ends := by simp [ends]
@[simp] theorem t_mem_ends (p : Stroke G) : p.t ∈ p.ends := by simp [ends]
@[simp] theorem s_mem_vert (p : Stroke G) : p.s ∈ p.vert := by simp [vert]
@[simp] theorem t_mem_vert (p : Stroke G) : p.t ∈ p.vert := by simp [vert]
theorem ends_subset (p : Stroke G) : p.ends ⊆ p.vert := by
  intro v hv
  simp only [ends, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl <;> simp
theorem edges_nonempty (p : Stroke G) : p.edges.Nonempty := by
  obtain ⟨s,t,w,hw,hne⟩ := p
  cases w with
  | nil => exact (hne rfl).elim
  | cons ha w => simp [edges]
theorem vert_card (p : Stroke G) : p.vert.card = p.walk.length + 1 := by
  rw [vert, List.toFinset_card_of_nodup p.path.support_nodup, Walk.length_support]
theorem edges_card (p : Stroke G) : p.edges.card = p.walk.length := by
  rw [edges, List.toFinset_card_of_nodup p.path.isTrail.edges_nodup, Walk.length_edges]

theorem edges_subset [Fintype V] (p : Stroke G) : p.edges ⊆ G.edgeFinset := by
  intro e he
  exact mem_edgeFinset.mpr (p.walk.edges_subset_edgeSet ((List.mem_toFinset).mp he))

end Stroke

/-- A path partition, with a uniform upper bound on the number of paths ending at each vertex. -/
structure PathFamily {V : Type*} [Fintype V] (G : SimpleGraph V) (load : ℕ) where
  paths : Finset (Stroke G)
  disj : ∀ p ∈ paths, ∀ q ∈ paths, p ≠ q → Disjoint p.edges q.edges
  cover : paths.biUnion Stroke.edges = G.edgeFinset
  endLoad : ∀ x, (paths.filter (fun p => x ∈ p.ends)).card ≤ load

inductive Req {V : Type*} (G : SimpleGraph V) where
  | single (p : Stroke G)
  | double (p q : Stroke G)

namespace Req
variable {V I : Type*} {G : SimpleGraph V}
noncomputable def ends : Req G → Finset V
  | .single p => p.ends
  | .double p q => p.ends ∪ q.ends
noncomputable def edges : Req G → Finset (Sym2 V)
  | .single p => p.edges
  | .double p q => p.edges ∪ q.edges
noncomputable def verts : Req G → Finset V
  | .single p => p.vert
  | .double p q => p.vert ∪ q.vert
def ok (c : V → I) : Req G → Prop
  | .single p => c p.s = c p.t
  | .double p q => c p.s = c q.s ∧ c p.t = c q.t ∧ Disjoint p.vert q.vert
 theorem edges_nonempty (r : Req G) : r.edges.Nonempty := by
  cases r with
  | single p => exact p.edges_nonempty
  | double p q => exact p.edges_nonempty.mono subset_union_left
end Req

end Erdos184.Highmin
