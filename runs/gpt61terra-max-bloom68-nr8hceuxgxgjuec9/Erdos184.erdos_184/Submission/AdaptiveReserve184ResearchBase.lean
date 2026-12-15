import Mathlib

/-!
# Kernel-checked finite data for the twelve-vertex reservoir obstruction

The general graph-theoretic endpoint/link and girth reduction is also
formalized in `AdaptiveReserve184ResearchGraph.lean`; this file independently
checks the finite base graph, its two colored edge sets, their degree parities
and triangle freeness, and the two listed cycle edge partitions.  Reachability
below uses an explicit finite graph relation.  This file does not prove
Erdős 184.
-/

open scoped BigOperators

namespace AdaptiveReserve184ResearchBase

abbrev V := Fin 12
abbrev Edge := V × V

def sourceEdges : Finset Edge :=
  {(0, 1), (0, 5), (0, 6), (1, 2), (1, 7), (2, 3),
   (2, 8), (3, 4), (3, 9), (4, 5), (4, 10), (5, 11)}

def treeEdges : Finset Edge :=
  {(0, 8), (1, 10), (2, 6), (3, 7), (4, 6), (5, 9),
   (6, 7), (7, 8), (8, 9), (9, 10), (10, 11)}

def graphEdges : Finset Edge := sourceEdges ∪ treeEdges

def Adj (E : Finset Edge) (u v : V) : Prop := (u, v) ∈ E ∨ (v, u) ∈ E

instance (E : Finset Edge) : DecidableRel (Adj E) := by
  intro u v
  unfold Adj
  infer_instance

def degree (E : Finset Edge) (v : V) : ℕ :=
  (Finset.univ.filter (Adj E v)).card

def TriangleFree (E : Finset Edge) : Prop :=
  ∀ u v w : V, ¬ (Adj E u v ∧ Adj E v w ∧ Adj E w u)

theorem graph_card : graphEdges.card = 23 := by decide

theorem source_tree_partition :
    Disjoint sourceEdges treeEdges ∧ sourceEdges.card = 12 ∧ treeEdges.card = 11 := by
  decide

theorem graph_degrees : ∀ v : V, degree graphEdges v = if v = 11 then 2 else 4 := by
  decide

theorem graph_no_loops : ∀ v : V, ¬ Adj graphEdges v v := by decide

theorem source_odd : ∀ v : V, degree sourceEdges v % 2 = 1 := by decide

theorem tree_odd : ∀ v : V, degree treeEdges v % 2 = 1 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem graph_triangle_free : TriangleFree graphEdges := by
  unfold TriangleFree
  decide

/-- One breadth-first expansion from a finite set of reached vertices. -/
def expand (E : Finset Edge) (S : Finset V) : Finset V :=
  S ∪ Finset.univ.filter (fun v ↦ ∃ u ∈ S, Adj E u v)

def reached (E : Finset Edge) : ℕ → Finset V
  | 0 => {0}
  | n + 1 => expand E (reached E n)

theorem reached_sound (E : Finset Edge) (n : ℕ) {v : V} (hv : v ∈ reached E n) :
    Relation.ReflTransGen (Adj E) 0 v := by
  induction n generalizing v with
  | zero =>
      have h : v = 0 := by simpa [reached] using hv
      subst v
      exact Relation.ReflTransGen.refl
  | succ n ih =>
      simp only [reached, expand, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and] at hv
      rcases hv with hv | ⟨u, hu, huv⟩
      · exact ih hv
      · exact (ih hu).tail huv

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem tree_reaches_all_check : reached treeEdges 11 = Finset.univ := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem source_reaches_all_check : reached sourceEdges 11 = Finset.univ := by decide

theorem tree_reaches_all (v : V) : Relation.ReflTransGen (Adj treeEdges) 0 v := by
  apply reached_sound treeEdges 11
  rw [tree_reaches_all_check]
  simp

theorem source_reaches_all (v : V) : Relation.ReflTransGen (Adj sourceEdges) 0 v := by
  apply reached_sound sourceEdges 11
  rw [source_reaches_all_check]
  simp

/-- Remove all edges incident to a deleted vertex. -/
def eraseVertex (E : Finset Edge) (d : V) : Finset Edge :=
  E.filter fun e => e.1 ≠ d ∧ e.2 ≠ d

def punctureRoot (d : V) : V := if d = 0 then 1 else 0

def reachedFrom (E : Finset Edge) (r : V) : ℕ → Finset V
  | 0 => {r}
  | n + 1 => expand E (reachedFrom E r n)

theorem reachedFrom_sound (E : Finset Edge) (r : V) (n : ℕ) {v : V}
    (hv : v ∈ reachedFrom E r n) : Relation.ReflTransGen (Adj E) r v := by
  induction n generalizing v with
  | zero =>
      have h : v = r := by simpa [reachedFrom] using hv
      subst v
      exact Relation.ReflTransGen.refl
  | succ n ih =>
      simp only [reachedFrom, expand, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and] at hv
      rcases hv with hv | ⟨u, hu, huv⟩
      · exact ih hv
      · exact (ih hu).tail huv

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem punctured_reach_check : ∀ d : V,
    reachedFrom (eraseVertex graphEdges d) (punctureRoot d) 3 = Finset.univ.erase d := by
  decide

theorem punctureRoot_ne : ∀ d : V, punctureRoot d ≠ d := by decide

/-- After deletion of any vertex, every remaining vertex is reachable from
one fixed remaining root using no edges incident with the deleted vertex. -/
theorem punctured_root_reachable (d v : V) (hv : v ≠ d) :
    Relation.ReflTransGen (Adj (eraseVertex graphEdges d)) (punctureRoot d) v := by
  apply reachedFrom_sound _ _ 3
  rw [punctured_reach_check]
  simp [hv]

/-- Canonical orientation of an unordered edge. -/
def canon (u v : V) : Edge := if u ≤ v then (u, v) else (v, u)

def cycleEdges (xs : List V) : Finset Edge :=
  ((xs.zip (xs.drop 1 ++ [xs.head!])).map (fun e ↦ canon e.1 e.2)).toFinset

def cycleOne : List V := [0, 6, 4, 10, 11, 5, 9, 3, 7, 1, 2, 8]
def cycleTwo : List V := [0, 1, 10, 9, 8, 7, 6, 2, 3, 4, 5]

theorem listed_cycles_simple :
    cycleOne.Nodup ∧ cycleOne.length = 12 ∧ cycleTwo.Nodup ∧ cycleTwo.length = 11 := by
  decide

theorem listed_cycles_partition :
    Disjoint (cycleEdges cycleOne) (cycleEdges cycleTwo) ∧
      cycleEdges cycleOne ∪ cycleEdges cycleTwo = graphEdges := by
  decide

/-- The base graph's checked degree and edge counts contradict the abstract
endpoint and girth-charge conditions.  This does *not* derive those conditions
from graph paths: that missing graph-to-arithmetic implication is a paper proof. -/
theorem base_endpoint_charge_incompatible
    (r h e : V → ℕ) (p : ℕ)
    (hdegree : ∀ v, r v + h v = degree graphEdges v)
    (heodd : ∀ v, e v % 2 = 1)
    (her : ∀ v, e v ≤ r v) (heh : ∀ v, e v ≤ h v)
    (hsum : ∑ v, e v = 2 * p)
    (hcharge : 4 * p ≤ graphEdges.card) : False := by
  have hone (v : V) : e v = 1 := by
    have hd : degree graphEdges v ≤ 4 := by
      rw [graph_degrees v]
      split <;> omega
    have := hdegree v
    have := heodd v
    have := her v
    have := heh v
    omega
  have hf : e = fun _ ↦ 1 := by
    funext v
    exact hone v
  rw [hf] at hsum
  have hp : 12 = 2 * p := by simpa using hsum
  rw [graph_card] at hcharge
  omega

#print axioms graph_card
#print axioms source_tree_partition
#print axioms graph_degrees
#print axioms graph_no_loops
#print axioms source_odd
#print axioms tree_odd
#print axioms graph_triangle_free
#print axioms tree_reaches_all
#print axioms source_reaches_all
#print axioms punctureRoot_ne
#print axioms punctured_root_reachable
#print axioms listed_cycles_simple
#print axioms listed_cycles_partition
#print axioms base_endpoint_charge_incompatible

end AdaptiveReserve184ResearchBase
