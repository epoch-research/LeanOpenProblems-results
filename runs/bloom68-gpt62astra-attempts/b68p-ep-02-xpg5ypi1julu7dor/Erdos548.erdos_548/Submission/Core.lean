import FormalConjecturesUtil

/-! Tree growth and the records used in the leaf-extension count. A tree starts
with the edge `0,1`; at step `i`, vertex `i+2` is attached to `P i`. -/
namespace Erdos548.Counting

abbrev Shape (s : ℕ) := (i : Fin s) → Fin (i.val + 2)

def par {s : ℕ} (P : Shape s) (i : Fin s) : Fin (s + 2) := ⟨(P i).val, by have := (P i).isLt; omega⟩
def kid {s : ℕ} (i : Fin s) : Fin (s + 2) := ⟨i.val + 2, by omega⟩
def prev {s : ℕ} (P : Shape (s+1)) : Shape s := fun i => P i.castSucc
def lastPar {s : ℕ} (P : Shape (s+1)) : Fin (s+2) := P (Fin.last s)

/-- Unoriented adjacency of the tree described by a growth schedule. -/
def Link {s : ℕ} (P : Shape s) (u v : Fin (s+2)) : Prop :=
  (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ ∃ i : Fin s,
    (u = par P i ∧ v = kid i) ∨ (v = par P i ∧ u = kid i)

/-- A parent-first schedule for reading the tree rooted at `q`, with a bijection
of its reading steps to the avoidance lists. The extra list at slot `last s`
is tested at `q`. -/
structure Reading {s : ℕ} (P : Shape s) (q : Fin (s+2)) where
  node : Equiv.Perm (Fin (s+2))
  slot : Equiv.Perm (Fin (s+1))
  first : node 0 = q
  before (i : Fin (s+1)) :
    (node.symm (Fin.snoc (α := fun _ => Fin (s+2)) (par P) q (slot i))).val < i.succ.val
  link (i : Fin (s+1)) : Link P (Fin.snoc (α := fun _ => Fin (s+2)) (par P) q (slot i)) (node i.succ)

/-- Two free lists `a,b`, and one avoidance list per leaf added to the initial
edge, partition all host labels other than the marks. Each gap avoids the
neighbours of its own parent. -/
structure Record {s n : ℕ} (P : Shape s) (G : SimpleGraph (Fin n)) where
  mark : Fin (s+2) → Fin n
  gap : Fin s → List (Fin n)
  a : List (Fin n)
  b : List (Fin n)
  initEdge : G.Adj (mark 0) (mark 1)
  childEdge (i : Fin s) : G.Adj (mark (par P i)) (mark (kid i))
  avoid (i : Fin s) (w : Fin n) : w ∈ gap i → ¬G.Adj (mark (par P i)) w
  covers : (List.ofFn mark ++ (List.ofFn gap).flatten ++ a ++ b).Perm (List.finRange n)

@[ext] theorem Record.ext {s n : ℕ} {P : Shape s} {G : SimpleGraph (Fin n)}
    {r r' : Record P G} (hm : r.mark = r'.mark) (hg : r.gap = r'.gap)
    (ha : r.a = r'.a) (hb : r.b = r'.b) : r = r' := by
  cases r; cases r'; congr

theorem Record.map_link {s n : ℕ} {P : Shape s} {G : SimpleGraph (Fin n)}
    (r : Record P G) {u v : Fin (s+2)} (h : Link P u v) : G.Adj (r.mark u) (r.mark v) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact r.initEdge
  · exact r.initEdge.symm
  · exact r.childEdge i
  · exact (r.childEdge i).symm

abbrev Failed {s n : ℕ} (P : Shape s) (G : SimpleGraph (Fin n)) (q : Fin (s+2)) :=
  {r : Record P G // ∀ w ∈ r.a, ¬G.Adj (r.mark q) w}

abbrev Word (n : ℕ) := {w : List (Fin n) // w.Perm (List.finRange n)}

end Erdos548.Counting
