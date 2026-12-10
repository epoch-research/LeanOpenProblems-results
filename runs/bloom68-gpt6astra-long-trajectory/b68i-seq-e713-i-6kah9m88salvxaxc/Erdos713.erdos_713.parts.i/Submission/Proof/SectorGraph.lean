import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.CongrExclamation

/-!
# Actual induced edge counts and exact partition accounting

`edgesOn` is the edge count of the actual induced graph. `cross` counts ordered
adjacencies from one specified set to another; for disjoint sets these are
exactly their undirected crossing edges, counted once. No original edge count
is silently substituted for an induced edge count.
-/
namespace Sector713
open SimpleGraph Finset
universe u
variable {V : Type u}
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Actual edges of the induced graph on the chosen original vertices. -/
def edgesOn (S : Finset V) : ℕ := (G.induce (S : Set V)).edgeFinset.card

/-- Number of neighbors in a specified set, measured in the original G. -/
def degreeInto (S : Finset V) (v : V) : ℕ := (S.filter (G.Adj v)).card

/-- Actual adjacency count from A to B; no disjointness is implicit. -/
def cross (A B : Finset V) : ℕ := ∑ v ∈ A, degreeInto G B v

theorem degreeInto_sum (S : Finset V) (v : V) :
    degreeInto G S v = ∑ w ∈ S, if G.Adj v w then 1 else 0 := by
  simp [degreeInto]

theorem degreeInto_induce (S : Finset V) (v : S) :
    (G.induce (S : Set V)).degree v = degreeInto G S v := by
  have hm : ((G.induce (S : Set V)).neighborFinset v).map
      (Function.Embedding.subtype (· ∈ (S : Set V))) = S.filter (G.Adj v.1) := by
    ext w
    simp [and_comm]
  have hc := congrArg Finset.card hm
  simpa only [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree, degreeInto] using hc

@[simp] theorem degreeInto_univ [Fintype V] (v : V) : degreeInto G univ v = G.degree v := by
  rw [degreeInto, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp

@[simp] theorem degreeInto_empty (v : V) : degreeInto G ∅ v = 0 := by simp [degreeInto]

@[simp] theorem cross_empty_left (B : Finset V) : cross G ∅ B = 0 := by simp [cross]
@[simp] theorem cross_empty_right (A : Finset V) : cross G A ∅ = 0 := by simp [cross]

theorem degreeInto_mono {A B : Finset V} (h : A ⊆ B) (v : V) :
    degreeInto G A v ≤ degreeInto G B v := Finset.card_le_card (Finset.filter_subset_filter _ h)

theorem cross_mono_left {A B : Finset V} (h : A ⊆ B) (C : Finset V) :
    cross G A C ≤ cross G B C := Finset.sum_le_sum_of_subset h

theorem cross_mono_right (A : Finset V) {B C : Finset V} (h : B ⊆ C) :
    cross G A B ≤ cross G A C := Finset.sum_le_sum fun v _ => degreeInto_mono G h v

theorem cross_comm (A B : Finset V) : cross G A B = cross G B A := by
  simp only [cross, degreeInto_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro w _
  simp only [G.adj_comm w v]

theorem degreeInto_union [DecidableEq V] {A B : Finset V} (h : Disjoint A B) (v : V) :
    degreeInto G (A ∪ B) v = degreeInto G A v + degreeInto G B v := by
  simp only [degreeInto_sum, Finset.sum_union h]

theorem cross_union_left [DecidableEq V] {A B : Finset V} (h : Disjoint A B) (C : Finset V) :
    cross G (A ∪ B) C = cross G A C + cross G B C := Finset.sum_union h

theorem cross_union_right [DecidableEq V] (A : Finset V) {B C : Finset V} (h : Disjoint B C) :
    cross G A (B ∪ C) = cross G A B + cross G A C := by
  simp only [cross, degreeInto_union G h, Finset.sum_add_distrib]

/-- Handshaking on the actual subtype graph, not on a proxy carrier. -/
theorem cross_self (S : Finset V) : cross G S S = 2 * edgesOn G S := by
  rw [edgesOn, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  simp_rw [degreeInto_induce G S]
  exact (Finset.sum_coe_sort S (degreeInto G S)).symm

@[simp] theorem edgesOn_empty : edgesOn G ∅ = 0 := by
  have h := cross_self G ∅
  simp only [cross_empty_left] at h
  omega

@[simp] theorem edgesOn_univ [Fintype V] : edgesOn G univ = G.edgeFinset.card := by
  have h := cross_self G univ
  simp only [cross, degreeInto_univ, SimpleGraph.sum_degrees_eq_twice_card_edges] at h
  omega

/-- Exact bill for all edges removed when A is deleted from A∪B. -/
theorem edgesOn_union [DecidableEq V] {A B : Finset V} (h : Disjoint A B) :
    edgesOn G (A ∪ B) = edgesOn G A + cross G A B + edgesOn G B := by
  have hu := cross_self G (A ∪ B)
  rw [cross_union_left G h, cross_union_right G A h, cross_union_right G B h,
    cross_comm G B A, cross_self G A, cross_self G B] at hu
  omega

theorem cross_le_edgesOn_union [DecidableEq V] {A B : Finset V} (h : Disjoint A B) :
    cross G A B ≤ edgesOn G (A ∪ B) := by
  rw [edgesOn_union G h]
  omega

theorem edgesOn_pos_card_pos {S : Finset V} (h : 0 < edgesOn G S) : 0 < S.card := by
  by_contra hn
  have hz : S = ∅ := Finset.card_eq_zero.mp (by omega)
  simp [hz] at h

/-- Actual inclusion, later composed with the finite-source copy. -/
def inducedCopy (S : Finset V) : Copy (G.induce (S : Set V)) G := Copy.induce G S

end Sector713
