import Submission.TreeCountAsymptotic
import Submission.CanonicalTree

/-!
# Canonical balanced-tree specialisation

The general tree-counting and finite-family results apply to the actual
balanced trees in `Submission.CanonicalTree`.  If the canonical tree has
`a` nonroots and `b` edges, the finite-family extremal exponent becomes
`2 - a/b`.
-/

open Finset Filter Asymptotics
open scoped Classical
open E571CanonicalGraph E571CanonicalTree

namespace E571TreeCount

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The requested root-fibre count for the explicit canonical balanced tree,
using the existing `rootedCopies` definition and its actual nonroot set. -/
theorem canonical_min_degree_root_fibre_bound (a b : ℕ) (ha : 0 < a) (hab : a < b)
    (G : SimpleGraph V) (d p : ℕ) (hmin : ∀ v, d ≤ G.degree v)
    (hbound : ∀ root : Vertex a (b-a) → V,
      (E571Rooted.rootedCopies (tree a b ha hab) G (nonroots a (b-a)) root).card ≤ p) :
    Fintype.card V * (d-(b+1))^b ≤ p * (Fintype.card V)^(b-a+1) := by
  have hbound' : ∀ root : Vertex a (b-a) → V,
      (E571Rooted.rootedCopies (tree a b ha hab) G (roots a (b-a))ᶜ root).card ≤ p := by
    simpa only [roots_compl_nonroots] using hbound
  have h := min_degree_root_fibre_bound (tree a b ha hab) (tree_isTree a b ha hab)
    G d hmin (roots a (b-a)) p hbound'
  simpa only [tree_vertex_count a b ha hab, tree_edge_count a b ha hab,
    tree_roots_count a b] using h

/-- Explicit all-`n` upper bound on the extremal number of the finite family
of canonical-tree overlap unions. -/
theorem canonical_overlapExtremalNumber_le_nthRoot (a b : ℕ)
    (ha : 0 < a) (hab : a < b) (p n : ℕ) :
    overlapExtremalNumber (tree a b ha hab) (roots a (b-a)) (p+1) n ≤
      (b+1 + (Nat.nthRoot b (p * n^(b-a)) + 1)) * n := by
  have hb : (tree a b ha hab).edgeFinset.card ≠ 0 := by
    rw [tree_edge_count a b ha hab]
    omega
  have h := overlapExtremalNumber_le_nthRoot (tree a b ha hab) (tree_isTree a b ha hab)
    hb (roots a (b-a)) p n
  simpa only [tree_vertex_count a b ha hab, tree_edge_count a b ha hab,
    tree_roots_count a b, Nat.add_sub_cancel] using h

/-- The canonical Bukh–Conlon finite-family extremal upper bound, with the
usual exponent `2 - a/b`. -/
theorem canonical_overlapExtremalNumber_isBigO (a b : ℕ)
    (ha : 0 < a) (hab : a < b) (p : ℕ) :
    (fun n : ℕ => (overlapExtremalNumber (tree a b ha hab)
      (roots a (b-a)) (p+1) n : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (2 - (a : ℝ)/b)) := by
  have hb : (tree a b ha hab).edgeFinset.card ≠ 0 := by
    rw [tree_edge_count a b ha hab]
    omega
  have h := overlapExtremalNumber_isBigO (tree a b ha hab) (tree_isTree a b ha hab)
    hb (roots a (b-a)) p
  have hexp : (((tree a b ha hab).edgeFinset.card + ((roots a (b-a)).card-1) : ℕ) : ℝ) /
      (tree a b ha hab).edgeFinset.card = 2 - (a : ℝ)/b := by
    rw [tree_edge_count a b ha hab, tree_roots_count a b]
    have hn : b + (b-a+1-1) = (b+b)-a := by omega
    rw [hn, Nat.cast_sub (by omega : a ≤ b+b), Nat.cast_add]
    have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
    field_simp
    ring
  simpa only [hexp] using h

end E571TreeCount

#print axioms E571TreeCount.canonical_min_degree_root_fibre_bound
#print axioms E571TreeCount.canonical_overlapExtremalNumber_le_nthRoot
#print axioms E571TreeCount.canonical_overlapExtremalNumber_isBigO
