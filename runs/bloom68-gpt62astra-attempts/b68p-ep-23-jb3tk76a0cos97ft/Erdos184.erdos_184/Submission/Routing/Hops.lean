import Submission.Layout

/-! Oriented one- and two-edge transitions. The orientation is used for binning;
reversing a transition changes neither its vertex set nor its edge set. -/

noncomputable section
open SimpleGraph Finset
namespace EG.Routing
variable {V : Type*}

structure Hop (V : Type*) where
  src : V
  dst : V
  mid : Option V
  deriving Fintype

namespace Hop

open Classical in
def edges (t : Hop V) : ES V := match t.mid with
  | none => {s(t.src,t.dst)}
  | some z => {s(t.src,z), s(z,t.dst)}

open Classical in
def verts (t : Hop V) : Finset V := match t.mid with
  | none => {t.src, t.dst}
  | some z => {t.src, z, t.dst}

def Legal (t : Hop V) (G : SimpleGraph V) (D : Finset V) : Prop := match t.mid with
  | none => G.Adj t.src t.dst
  | some z => z ∉ D ∧ G.Adj t.src z ∧ G.Adj z t.dst

def rev (t : Hop V) : Hop V := ⟨t.dst, t.src, t.mid⟩

@[simp] lemma edges_rev (t : Hop V) : t.rev.edges = t.edges := by
  classical
  rcases t with ⟨a,b,_ | z⟩
  · simp [rev, edges, Sym2.eq_swap]
  · simp only [rev, edges]; rw [Sym2.eq_swap (a := b), Sym2.eq_swap (a := z) (b := a)]
    exact Finset.pair_comm ..

@[simp] lemma verts_rev (t : Hop V) : t.rev.verts = t.verts := by
  rcases t with ⟨a,b,_ | z⟩ <;> ext x <;> simp [rev, verts, or_comm, or_left_comm]

lemma Legal.rev {t : Hop V} {G : SimpleGraph V} {D : Finset V} (h : t.Legal G D) :
    t.rev.Legal G D := by
  rcases t with ⟨a,b,_ | z⟩
  · exact Adj.symm h
  · exact ⟨h.1, h.2.2.symm, h.2.1.symm⟩

lemma card_edges (t : Hop V) : t.edges.card ≤ 2 := by
  classical
  rcases t with ⟨a,b,_ | z⟩
  · simp [edges]
  · exact card_le_two

lemma src_mem (t : Hop V) : t.src ∈ t.verts := by
  rcases t with ⟨a,b,_ | z⟩ <;> simp [verts]
lemma dst_mem (t : Hop V) : t.dst ∈ t.verts := by
  rcases t with ⟨a,b,_ | z⟩ <;> simp [verts]

lemma incident {t : Hop V} {x : V} (hx : x ∈ t.verts) : ∃ e ∈ t.edges, x ∈ e := by
  classical
  rcases t with ⟨a,b,_ | z⟩
  · refine ⟨s(a,b), by simp [edges], ?_⟩
    simpa [verts, Sym2.mem_iff] using hx
  · simp only [verts, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨_, mem_insert_self .., Sym2.mem_mk_left ..⟩
    · exact ⟨_, mem_insert_self .., Sym2.mem_mk_right ..⟩
    · exact ⟨s(z,x), by simp [edges], Sym2.mem_mk_right ..⟩

lemma edges_nonempty (t : Hop V) : t.edges.Nonempty := by
  obtain ⟨e,he,_⟩ := incident t.src_mem
  exact ⟨e,he⟩

/-- The walk realizing a legal transition. -/
def walk {G : SimpleGraph V} {D : Finset V} : (t : Hop V) → t.Legal G D → G.Walk t.src t.dst
  | ⟨_,_,none⟩, h => .cons h .nil
  | ⟨_,_,some _⟩, h => .cons h.2.1 (.cons h.2.2 .nil)

open Classical in
lemma walk_edges {G : SimpleGraph V} {D : Finset V} (t : Hop V) (h : t.Legal G D) :
    (t.walk h).edges.toFinset = t.edges := by
  rcases t with ⟨a,b,_ | z⟩
  · rfl
  · change [s(a,z),s(z,b)].toFinset = {_,_}
    simp

open Classical in
lemma walk_verts {G : SimpleGraph V} {D : Finset V} (t : Hop V) (h : t.Legal G D) :
    (t.walk h).support.toFinset = t.verts := by
  rcases t with ⟨a,b,_ | z⟩
  · change [a,b].toFinset = {a,b}; simp
  · change [a,z,b].toFinset = {a,z,b}; simp

lemma walk_length {G : SimpleGraph V} {D : Finset V} (t : Hop V) (h : t.Legal G D) :
    (t.walk h).length ≤ 2 := by
  rcases t with ⟨a,b,_ | z⟩
  · exact (by decide : 1 ≤ 2)
  · exact le_rfl

end Hop

variable [Fintype V] {G : SimpleGraph V} {A : Finset V} {m : ℕ} (T : Classes G A m)

def Port (i : Fin T.r) (x : V) := x ∈ T.D ∧ T.col x = i.val

def color (x : V) (hx : x ∈ T.D) : Fin T.r := ⟨T.col x, T.lt_col x hx⟩

lemma port_color (x : V) (hx : x ∈ T.D) : Port T (color T x hx) x := ⟨hx,rfl⟩

def Valid (i j : Fin T.r) (t : Hop V) := Port T i t.src ∧ Port T j t.dst ∧ t.Legal G T.D

lemma Valid.rev {i j : Fin T.r} {t : Hop V} (h : Valid T i j t) : Valid T j i t.rev :=
  ⟨h.2.1, h.1, h.2.2.rev⟩

end EG.Routing
