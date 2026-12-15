import Submission.TreeCountGraphExtremal
import Submission.TreeCountCanonical

/-!
# Canonical tree: ordinary graph-copy families

Specialising the distinct-subgraph family to the explicit balanced canonical
`(a,b)`-tree gives the Bukh–Conlon finite-family upper exponent `2 - a/b`.
Distinctness refers to actual graph copies, not merely differently labelled
maps of the same subgraph.
-/

open Finset Filter Asymptotics
open scoped Classical
open E571CanonicalGraph E571CanonicalTree

namespace E571TreeCount

/-- The explicit integer bound for canonical-tree unions of genuinely
distinct graph copies. -/
theorem canonical_graphDistinctExtremalNumber_le_nthRoot (a b : ℕ)
    (ha : 0 < a) (hab : a < b) (p n : ℕ) :
    graphDistinctExtremalNumber (tree a b ha hab) (roots a (b-a)) (p+1) n ≤
      (b+1 + (Nat.nthRoot b ((p * (b+1)^(b+1)) * n^(b-a)) + 1)) * n := by
  have hb : (tree a b ha hab).edgeFinset.card ≠ 0 := by
    rw [tree_edge_count a b ha hab]
    omega
  have h := graphDistinctExtremalNumber_le_nthRoot
    (tree a b ha hab) (tree_isTree a b ha hab) hb (roots a (b-a)) p n
  simpa only [tree_vertex_count a b ha hab, tree_edge_count a b ha hab,
    tree_roots_count a b, Nat.add_sub_cancel] using h

/-- For the actual standard finite family of `p+1` distinct-copy overlap
unions of the canonical balanced tree, the extremal number is
`O(n^(2-a/b))`. -/
theorem canonical_graphDistinctExtremalNumber_isBigO (a b : ℕ)
    (ha : 0 < a) (hab : a < b) (p : ℕ) :
    (fun n : ℕ => (graphDistinctExtremalNumber (tree a b ha hab)
      (roots a (b-a)) (p+1) n : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (2 - (a : ℝ)/b)) := by
  have hb : (tree a b ha hab).edgeFinset.card ≠ 0 := by
    rw [tree_edge_count a b ha hab]
    omega
  have h := graphDistinctExtremalNumber_isBigO
    (tree a b ha hab) (tree_isTree a b ha hab) hb (roots a (b-a)) p
  have hexp : (((tree a b ha hab).edgeFinset.card + ((roots a (b-a)).card-1) : ℕ) : ℝ) /
      (tree a b ha hab).edgeFinset.card = 2 - (a : ℝ)/b := by
    rw [tree_edge_count a b ha hab, tree_roots_count a b]
    have hn : b + (b-a+1-1) = (b+b)-a := by omega
    rw [hn, Nat.cast_sub (by omega : a ≤ b+b), Nat.cast_add]
    have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
    field_simp
    ring
  simpa only [hexp] using h

/-- The same theorem indexed by any positive number of distinct copies. -/
theorem canonical_graphDistinctExtremalNumber_isBigO_of_pos (a b : ℕ)
    (ha : 0 < a) (hab : a < b) (p : ℕ) (hp : 0 < p) :
    (fun n : ℕ => (graphDistinctExtremalNumber (tree a b ha hab)
      (roots a (b-a)) p n : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (2 - (a : ℝ)/b)) := by
  have hh := canonical_graphDistinctExtremalNumber_isBigO a b ha hab (p-1)
  simpa only [Nat.sub_add_cancel (show 1 ≤ p by omega)] using hh

end E571TreeCount

#print axioms E571TreeCount.canonical_graphDistinctExtremalNumber_le_nthRoot
#print axioms E571TreeCount.canonical_graphDistinctExtremalNumber_isBigO
#print axioms E571TreeCount.canonical_graphDistinctExtremalNumber_isBigO_of_pos
