import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Multiset.Bind

/-! # Moving a path end across one new edge

`add_edge` is the no-passing-neighbour case of Fan's edge-addition lemma.
Paths are allowed to be trivial; such a path contributes two copies of its vertex
as ends. All edges and ends are counted with multiplicity.
-/

namespace Lovasz
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

/-- An oriented vertex-simple path. The orientation does not affect its bags. -/
structure Piece (G : SimpleGraph V) where
  a : V
  b : V
  walk : G.Walk a b
  simple : walk.IsPath

def Piece.edges (p : Piece G) : Multiset (Sym2 V) := p.walk.edges
def Piece.ends (p : Piece G) : Multiset V := {p.a} + {p.b}

abbrev Family (G : SimpleGraph V) := Multiset (Piece G)
abbrev edges (D : Family G) := D.bind Piece.edges
abbrev ends (D : Family G) := D.bind Piece.ends

namespace Pivot

/-- The neighbour used by the first edge of a half-path based at `u`. -/
def root {u v : V} : G.Walk u v → Multiset V
  | .nil => 0
  | .cons (v := w) _ _ => {w}

private theorem roots_le {u v : V} (p : G.Walk u v) :
    (root p).map (fun z => s(u,z)) ≤ (p.edges : Multiset _) := by
  cases p with
  | nil => simp [root]
  | cons h p =>
    simp only [root, Multiset.map_singleton, Walk.edges_cons, ← Multiset.cons_coe,
      ← Multiset.singleton_add]
    exact Multiset.le_add_right _ _

/-- Reverse the part after the first edge. This exchanges the spoke and the tip
without changing the multiset of vertices off the base. -/
private theorem turn {u v : V} (p : G.Walk u v) (h : G.Adj u v) :
    ∃ (w : V) (q : G.Walk u w), G.Adj u w ∧ root p = {w} ∧
      (q.support.tail : Multiset V) = p.support.tail ∧
      (q.edges : Multiset (Sym2 V)) + {s(u,w)} = (p.edges : Multiset (Sym2 V)) + {s(u,v)} := by
  cases p with
  | nil => exact (h.ne rfl).elim
  | cons hw p =>
    refine ⟨_, .cons h p.reverse, hw, rfl, ?_, ?_⟩
    · simp
    · simp only [Walk.edges_cons, Walk.edges_reverse, ← Multiset.cons_coe, Multiset.coe_reverse,
        ← Multiset.singleton_add]; ac_rfl

private theorem join_verts {a u b : V} (l : G.Walk u a) (r : G.Walk u b) :
    ((l.reverse.append r).support : Multiset V) =
      {u} + (l.support.tail : Multiset V) + r.support.tail := by
  rw [Walk.support_append, ← Multiset.coe_add, Walk.support_reverse, Multiset.coe_reverse,
    Walk.coe_support]

/-- A path outside the pivot, or the two halves of a path through it.
A Boolean flag is cleared when its half has been reversed in this insertion. -/
inductive Block (G : SimpleGraph V) (u : V)
  | away (p : Piece G) (avoids : u ∉ p.walk.support)
  | hub {a b : V} (l : G.Walk u a) (r : G.Walk u b) (left right : Bool)
      (ok : (({u} : Multiset V) + l.support.tail + r.support.tail).Nodup)

namespace Block
variable {u : V}

def piece : Block G u → Piece G
  | .away p _ => p
  | .hub l r _ _ h => ⟨_, _, l.reverse.append r,
      Walk.IsPath.mk' (Multiset.coe_nodup.mp ((join_verts l r).symm ▸ h))⟩

def active : Block G u → Multiset V
  | .away p _ => p.ends
  | @hub _ _ _ a b _ _ fl fr _ =>
    (if fl then {a} else 0) + (if fr then {b} else 0)

def spokes : Block G u → Multiset V
  | .away _ _ => 0
  | .hub l r fl fr _ => (if fl then root l else 0) + (if fr then root r else 0)

@[simp] private theorem edges_hub {a b} (l : G.Walk u a) (r : G.Walk u b) (fl fr h) :
    (piece (.hub l r fl fr h)).edges =
      (l.edges : Multiset (Sym2 V)) + (r.edges : Multiset (Sym2 V)) := by
  simp only [piece, Piece.edges, Walk.edges_append, Walk.edges_reverse, ← Multiset.coe_add,
    Multiset.coe_reverse]

@[simp] private theorem ends_hub {a b} (l : G.Walk u a) (r : G.Walk u b) (fl fr h) :
    (piece (.hub l r fl fr h)).ends = {a} + {b} := rfl

private theorem spokes_le (b : Block G u) : b.spokes.map (fun z => s(u,z)) ≤ b.piece.edges := by
  cases b with
  | away => simp only [spokes, Multiset.map_zero]; exact Multiset.zero_le _
  | hub l r fl fr h =>
    cases fl <;> cases fr <;> simp only [spokes, Bool.false_eq_true, if_false, if_true,
      Multiset.map_add, Multiset.map_zero, edges_hub] <;>
      apply add_le_add <;> first | exact roots_le _ | exact Multiset.zero_le _

private theorem prepare (u : V) (p : Piece G) : ∃ b : Block G u,
    b.piece.edges = p.edges ∧ b.piece.ends = p.ends ∧ b.active = p.ends := by
  classical
  by_cases h : u ∈ p.walk.support
  · let l := (p.walk.takeUntil u h).reverse
    let r := p.walk.dropUntil u h
    have e : l.reverse.append r = p.walk := by simp [l, r]
    have ok : (({u} : Multiset V) + l.support.tail + r.support.tail).Nodup := by
      rw [← join_verts, e, Multiset.coe_nodup]; exact p.simple.support_nodup
    exact ⟨.hub l r true true ok, congrArg (fun q : G.Walk p.a p.b => (q.edges : Multiset (Sym2 V))) e,
      rfl, by simp [active, Piece.ends]⟩
  · exact ⟨.away p h, rfl, rfl, rfl⟩

private theorem advance (b : Block G u) {v : V} (h : G.Adj u v) (hv : v ∈ b.active) :
    (∃ p : Piece G, p.edges = b.piece.edges + {s(u,v)} ∧ p.ends + {v} = b.piece.ends + {u}) ∨
    ∃ (w : V) (c : Block G u), G.Adj u w ∧
      b.spokes = w ::ₘ c.spokes ∧ b.active = v ::ₘ c.active ∧
      c.piece.edges + {s(u,w)} = b.piece.edges + {s(u,v)} ∧
      c.piece.ends + {v} = b.piece.ends + {w} := by
  cases b with
  | away p ha =>
    left
    rcases (show v = p.a ∨ v = p.b by simpa [active, Piece.ends] using hv) with rfl | rfl
    · exact ⟨⟨_, _, .cons h p.walk, p.simple.cons ha⟩,
        by simp only [Piece.edges, piece, Walk.edges_cons, ← Multiset.cons_coe,
          ← Multiset.singleton_add]; ac_rfl,
        by simp only [Piece.ends, piece]; ac_rfl⟩
    · exact ⟨⟨_, _, .cons h p.walk.reverse, p.simple.reverse.cons (by simpa using ha)⟩,
        by simp only [Piece.edges, piece, Walk.edges_cons, Walk.edges_reverse, ← Multiset.cons_coe,
          Multiset.coe_reverse, ← Multiset.singleton_add]; ac_rfl,
        by simp only [Piece.ends, piece]; ac_rfl⟩
  | @hub a b l r fl fr ok =>
    right
    rcases Multiset.mem_add.mp hv with hv | hv
    · cases fl <;> simp at hv
      subst a
      obtain ⟨w, q, hw, hr, hq, he⟩ := turn l h
      refine ⟨w, .hub q r false fr (by simpa [hq] using ok), hw, ?_, ?_, ?_, ?_⟩
      · simp only [spokes, hr, if_true, Bool.false_eq_true, if_false, zero_add, ← Multiset.singleton_add]
      · simp only [active, if_true, Bool.false_eq_true, if_false, zero_add, ← Multiset.singleton_add]
      · simp only [edges_hub]; simpa only [add_right_comm _ (r.edges : Multiset (Sym2 V))] using
          congrArg (· + (r.edges : Multiset (Sym2 V))) he
      · simp only [ends_hub]; ac_rfl
    · cases fr <;> simp at hv
      subst b
      obtain ⟨w, q, hw, hr, hq, he⟩ := turn r h
      refine ⟨w, .hub l q fl false (by simpa [hq] using ok), hw, ?_, ?_, ?_, ?_⟩
      · simp only [spokes, hr, if_true, Bool.false_eq_true, if_false, add_zero, ← Multiset.singleton_add]; ac_rfl
      · simp only [active, if_true, Bool.false_eq_true, if_false, add_zero, ← Multiset.singleton_add]; ac_rfl
      · simp only [edges_hub, add_assoc, he]
      · simp only [ends_hub]; ac_rfl

end Block
variable {u : V}
private abbrev out (S : Multiset (Block G u)) := S.map Block.piece
private abbrev live (S : Multiset (Block G u)) := S.bind Block.active
private abbrev roots (S : Multiset (Block G u)) := S.bind Block.spokes

private theorem frame {M : Type*} [AddCommMonoid M] {a b x y : M} (h : a+x = b+y) (c : M) :
    a+c+x = b+c+y := by simpa only [add_right_comm _ c] using congrArg (· + c) h

private theorem advanceAll (S : Multiset (Block G u)) {v : V} (h : G.Adj u v) (hv : v ∈ live S) :
    (∃ D : Family G, edges D = edges (out S) + {s(u,v)} ∧ ends D + {v} = ends (out S) + {u}) ∨
    ∃ (w : V) (T : Multiset (Block G u)), G.Adj u w ∧
      roots S = w ::ₘ roots T ∧ live S = v ::ₘ live T ∧
      edges (out T) + {s(u,w)} = edges (out S) + {s(u,v)} ∧
      ends (out T) + {v} = ends (out S) + {w} := by
  obtain ⟨b, hb, hvb⟩ := Multiset.mem_bind.mp hv
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hb
  rcases b.advance h hvb with ⟨p, he, ht⟩ | ⟨w, c, hw, hr, ha, he, ht⟩
  · left
    refine ⟨p ::ₘ out R, ?_, ?_⟩
    · simp only [out, edges, Multiset.map_cons, Multiset.cons_bind, he]; ac_rfl
    · simpa only [out, ends, Multiset.map_cons, Multiset.cons_bind] using frame ht (ends (out R))
  · right
    refine ⟨w, c ::ₘ R, hw, ?_, ?_, ?_, ?_⟩
    · simp [roots, hr]
    · simp [live, ha]
    · simpa only [out, edges, Multiset.map_cons, Multiset.cons_bind] using frame he (edges (out R))
    · simpa only [out, ends, Multiset.map_cons, Multiset.cons_bind] using frame ht (ends (out R))

/-- The hole walks from spoke to spoke. Each rotation freezes one active half;
its other half (possibly on the very same path) remains available. -/
private theorem run (S : Multiset (Block G u)) {v : V} (h : G.Adj u v)
    (hn : (roots S).Nodup) (hf : v ∉ roots S) (hv : v ∈ live S)
    (hc : ∀ z ∈ roots S, z ∈ live S) :
    ∃ D : Family G, edges D = edges (out S) + {s(u,v)} ∧ ends D + {v} = ends (out S) + {u} := by
  rcases advanceAll S h hv with done | ⟨w, T, hw, hr, ha, he, ht⟩
  · exact done
  rw [hr, Multiset.nodup_cons] at hn
  rw [hr, Multiset.mem_cons] at hf
  have hcov : ∀ z ∈ (w ::ₘ roots T), z ∈ (v ::ₘ live T) := by simpa only [← hr, ← ha] using hc
  have get (z) (hz : z ∈ w ::ₘ roots T) : z ∈ live T := by
    exact (Multiset.mem_cons.mp (hcov z hz)).resolve_left (fun e => hf (e ▸ Multiset.mem_cons.mp hz))
  obtain ⟨D, hE, hB⟩ := run T hw hn.2 hn.1 (get w (Multiset.mem_cons_self ..))
    (fun z hz => get z (Multiset.mem_cons_of_mem hz))
  refine ⟨D, hE.trans he, add_right_cancel (b := ({w} : Multiset V)) ?_⟩
  calc ends D + {v} + {w} = ends D + {w} + {v} := add_right_comm ..
    _ = ends (out T) + {u} + {v} := by rw [hB]
    _ = ends (out T) + {v} + {u} := add_right_comm ..
    _ = _ := by rw [ht]; ac_rfl
termination_by (roots S).card
decreasing_by rw [hr, Multiset.card_cons]; omega

private theorem prepareAll (u : V) (D : Family G) : ∃ S : Multiset (Block G u),
    edges (out S) = edges D ∧ ends (out S) = ends D ∧ live S = ends D := by
  induction D using Multiset.induction_on with
  | empty => exact ⟨0, rfl, rfl, rfl⟩
  | cons p D ih =>
    obtain ⟨S, hE, hB, hA⟩ := ih
    obtain ⟨b, he, hb, ha⟩ := Block.prepare u p
    refine ⟨b ::ₘ S, ?_, ?_, ?_⟩
    · simpa only [out, Multiset.map_cons, edges, Multiset.cons_bind, he] using congrArg (p.edges + ·) hE
    · simpa only [out, Multiset.map_cons, ends, Multiset.cons_bind, hb] using congrArg (p.ends + ·) hB
    · simpa only [live, ends, Multiset.cons_bind, ha] using congrArg (p.ends + ·) hA

private theorem allSpokes_le (S : Multiset (Block G u)) :
    (roots S).map (fun z => s(u,z)) ≤ edges (out S) := by
  induction S using Multiset.induction_on with
  | empty => simp [roots, edges, out]
  | cons b S ih =>
    simpa only [roots, edges, out, Multiset.cons_bind, Multiset.map_add, Multiset.map_cons] using
      add_le_add b.spokes_le ih

end Pivot

open Pivot in
/-- Move one occurrence of the end `v` to `u`, adding the unused edge `uv`.
Every old neighbour of `u` must already occur as a path end. -/
theorem add_edge (D : Family G) {u v : V} (h : G.Adj u v)
    (hd : (edges D).Nodup) (hf : s(u,v) ∉ edges D) (hv : v ∈ ends D)
    (hc : ∀ w, s(u,w) ∈ edges D → w ∈ ends D) :
    ∃ D' : Family G, edges D' = edges D + {s(u,v)} ∧ ends D' + {v} = ends D + {u} := by
  obtain ⟨S, hE, hB, hA⟩ := prepareAll u D
  have hle := allSpokes_le S
  rw [hE] at hle
  have sub {w} (hw : w ∈ roots S) : s(u,w) ∈ edges D :=
    Multiset.subset_of_le hle (Multiset.mem_map_of_mem _ hw)
  obtain ⟨D', he, hb⟩ := run S h (Multiset.Nodup.of_map _ (Multiset.nodup_of_le hle hd))
    (fun hw => hf (sub hw)) (hA.symm ▸ hv) (fun w hw => hA.symm ▸ hc w (sub hw))
  exact ⟨D', hE ▸ he, hB ▸ hb⟩

end Lovasz
