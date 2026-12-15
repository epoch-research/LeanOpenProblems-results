import Submission.ConflictTreeExtremal
import Submission.ThetaFamilyPath

/-!
# Every one-branch theta is jointly conflict-robust with a linear bound

For every `k ≥ 2`, the one-branch rooted-path power is explicitly
isomorphic to the original `k`-edge path.  The general finite-tree
theorem therefore yields an `O(n)` bound under arbitrary symmetric locally
bounded vertex and physical-edge conflicts, stronger than `O(n^(1+1/k))`.
-/

open Finset SimpleGraph Filter Asymptotics
open scoped Classical

namespace E571ThetaOneConflict

open E571EdgeConflict E571VertexEdgeConflict E571DiameterTwoConflict
open E571ConflictTree E571ThetaFamily

/-- For one branch the canonical thread is a graph isomorphism, not just
an injective map into the theta power. -/
noncomputable def threadOneIso (k : ℕ) (hk : 2 ≤ k) :
    pathGraph (k+1) ≃g theta k hk 1 where
  toEquiv := Equiv.ofBijective (thread k hk 1 (0 : Fin 1)) ⟨
    (thread k hk 1 (0 : Fin 1)).injective, by
      intro x
      obtain ⟨i, u, hu⟩ := theta_vertices_covered k hk 1 (by omega) x
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact ⟨u, hu⟩⟩
  map_rel_iff' := by
    intro a b
    change (theta k hk 1).Adj (thread k hk 1 0 a) (thread k hk 1 0 b) ↔
      (pathGraph (k+1)).Adj a b
    constructor
    · intro hadj
      obtain ⟨i, u, v, huv, hu, hv⟩ := (theta_adj_iff k hk 1 _ _).mp hadj
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      have hu' : u = a := (thread k hk 1 (0 : Fin 1)).injective hu
      have hv' : v = b := (thread k hk 1 (0 : Fin 1)).injective hv
      simpa [hu', hv'] using huv
    · intro hadj
      exact (theta_adj_iff k hk 1 _ _).mpr ⟨0, a, b, hadj, rfl, rfl⟩

/-- The original rooted path and its one-branch power are isomorphic. -/
noncomputable def thetaOneIso (k : ℕ) (hk : 2 ≤ k) :
    path k hk ≃g theta k hk 1 := (pathIso k hk).trans (threadOneIso k hk)

theorem thetaOne_isTree (k : ℕ) (hk : 2 ≤ k) : (theta k hk 1).IsTree :=
  (SimpleGraph.Iso.isTree_iff (thetaOneIso k hk)).mp (path_isTree k hk)

theorem thetaOneFin_isTree (k : ℕ) (hk : 2 ≤ k) : (thetaFin k hk 1).IsTree :=
  (SimpleGraph.Iso.isTree_iff ((thetaOneIso k hk).trans (thetaFinIso k hk 1))).mp
    (path_isTree k hk)

theorem thetaOne_card (k : ℕ) (hk : 2 ≤ k) : Fintype.card (ThetaVertex k 1) = k+1 := by
  have h := Fintype.card_congr (threadOneIso k hk).toEquiv
  simpa only [Fintype.card_fin] using h.symm

theorem thetaOneFin_card (k : ℕ) (hk : 2 ≤ k) :
    Fintype.card (Fin (2 + 1*(k-1))) = k+1 := by
  simp only [Fintype.card_fin, one_mul]
  omega

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (RV : V → V → Prop) (RE : Sym2 V → Sym2 V → Prop)

/-- For every path length, no jointly clean one-branch theta implies an
explicit linear edge bound. -/
theorem edges_le_linear (k : ℕ) (hk : 2 ≤ k) (qV qE : ℕ)
    (hsymV : Std.Symm RV) (hsymE : Std.Symm RE)
    (hV : LocallyVertexBounded G RV qV) (hE : LocallyBounded G RE qE)
    (hfree : ¬ JointCleanCopy G RV RE (theta k hk 1)) :
    G.edgeFinset.card ≤ ((k+1)*(1+qV+qE)) * Fintype.card V := by
  have h := edges_le_of_joint_tree_free G RV RE qV qE hsymV hsymE hV hE
    (ThetaVertex k 1) (theta k hk 1) (thetaOne_isTree k hk) hfree
  simpa only [thetaOne_card k hk] using h

/-- Density form for an actual jointly clean path-theta embedding. -/
theorem theta_one_of_edges_gt (k : ℕ) (hk : 2 ≤ k) (qV qE : ℕ)
    (hsymV : Std.Symm RV) (hsymE : Std.Symm RE)
    (hV : LocallyVertexBounded G RV qV) (hE : LocallyBounded G RE qE)
    (hdense : ((k+1)*(1+qV+qE)) * Fintype.card V < G.edgeFinset.card) :
    JointCleanCopy G RV RE (theta k hk 1) := by
  by_contra hfree
  exact (not_lt_of_ge (edges_le_linear G RV RE k hk qV qE hsymV hsymE hV hE hfree)) hdense

/-- The simultaneous robust extremal maximum for `theta_{k,1}` is linear. -/
theorem jointExtremal_le_linear (k : ℕ) (hk : 2 ≤ k) (qV qE n : ℕ) :
    jointExtremal (thetaFin k hk 1) qV qE n ≤ ((k+1)*(1+qV+qE))*n := by
  have h := E571ConflictTree.jointExtremal_le_linear
    (thetaFin k hk 1) (thetaOneFin_isTree k hk) qV qE n
  simpa only [thetaOneFin_card k hk] using h

/-- The edge-only robust extremal maximum for `theta_{k,1}` is linear. -/
theorem edgeExtremal_le_linear (k : ℕ) (hk : 2 ≤ k) (qE n : ℕ) :
    edgeExtremal (thetaFin k hk 1) qE n ≤ ((k+1)*(1+qE))*n := by
  have h := E571ConflictTree.edgeExtremal_le_linear
    (thetaFin k hk 1) (thetaOneFin_isTree k hk) qE n
  simpa only [thetaOneFin_card k hk] using h

/-- All-length, one-branch simultaneous conflict robustness. -/
theorem jointExtremal_isBigO_linear (k : ℕ) (hk : 2 ≤ k) (qV qE : ℕ) :
    (fun n : ℕ => (jointExtremal (thetaFin k hk 1) qV qE n : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)) :=
  E571ConflictTree.jointExtremal_isBigO_linear
    (thetaFin k hk 1) (thetaOneFin_isTree k hk) qV qE

/-- In particular, the desired `1+1/k` upper bound holds for one branch
at every length, even with simultaneous vertex and edge conflicts. -/
theorem jointExtremal_isBigO_theta_exponent (k : ℕ) (hk : 2 ≤ k) (qV qE : ℕ) :
    (fun n : ℕ => (jointExtremal (thetaFin k hk 1) qV qE n : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^(1+1/(k : ℝ))) := by
  have ha : (1 : ℝ) ≤ 1+1/(k : ℝ) := by
    have hk0 : (0 : ℝ) ≤ 1/(k : ℝ) := by positivity
    linarith
  exact (jointExtremal_isBigO_linear k hk qV qE).trans (linear_isBigO_rpow _ ha)

/-- Edge-only all-length `1+1/k` upper bound for one branch. -/
theorem edgeExtremal_isBigO_theta_exponent (k : ℕ) (hk : 2 ≤ k) (qE : ℕ) :
    (fun n : ℕ => (edgeExtremal (thetaFin k hk 1) qE n : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^(1+1/(k : ℝ))) := by
  have ha : (1 : ℝ) ≤ 1+1/(k : ℝ) := by
    have hk0 : (0 : ℝ) ≤ 1/(k : ℝ) := by positivity
    linarith
  exact (E571ConflictTree.edgeExtremal_isBigO_linear
    (thetaFin k hk 1) (thetaOneFin_isTree k hk) qE).trans (linear_isBigO_rpow _ ha)

/-- The three-vertex path is a subgraph of every one-branch theta of
length at least two. -/
theorem threePath_contained_thetaOneFin (k : ℕ) (hk : 2 ≤ k) :
    LinearWitness.H.IsContained (thetaFin k hk 1) := by
  let v₀ : Fin (k+1) := ⟨0, by omega⟩
  let v₁ : Fin (k+1) := ⟨1, by omega⟩
  let v₂ : Fin (k+1) := ⟨2, by omega⟩
  have h10 : (pathGraph (k+1)).Adj v₁ v₀ := by
    apply SimpleGraph.pathGraph_adj.mpr
    right
    simp [v₀, v₁]
  have h12 : (pathGraph (k+1)).Adj v₁ v₂ := by
    apply SimpleGraph.pathGraph_adj.mpr
    left
    simp [v₁, v₂]
  have h02 : v₀ ≠ v₂ := by
    intro h
    have hh := congrArg Fin.val h
    simp [v₀, v₂] at hh
  have hpath := LinearWitness.H_contained_of_two_neighbors (pathGraph (k+1)) h10 h12 h02
  exact (hpath.trans ⟨(threadOneIso k hk).toCopy⟩).trans ⟨(thetaFinIso k hk 1).toCopy⟩

/-- Explicit lower and upper bounds for the edge-conflict robust maximum. -/
theorem edgeExtremal_bounds (k : ℕ) (hk : 2 ≤ k) (qE n : ℕ) :
    n/2 ≤ edgeExtremal (thetaFin k hk 1) qE n ∧
      edgeExtremal (thetaFin k hk 1) qE n ≤ ((k+1)*(1+qE))*n :=
  ⟨E571ConflictTree.div_two_le_edgeExtremal (thetaFin k hk 1)
      (threePath_contained_thetaOneFin k hk) qE n,
    edgeExtremal_le_linear k hk qE n⟩

/-- Explicit lower and upper bounds for the jointly robust maximum. -/
theorem jointExtremal_bounds (k : ℕ) (hk : 2 ≤ k) (qV qE n : ℕ) :
    n/2 ≤ jointExtremal (thetaFin k hk 1) qV qE n ∧
      jointExtremal (thetaFin k hk 1) qV qE n ≤ ((k+1)*(1+qV+qE))*n :=
  ⟨E571ConflictTree.div_two_le_jointExtremal (thetaFin k hk 1)
      (threePath_contained_thetaOneFin k hk) qV qE n,
    jointExtremal_le_linear k hk qV qE n⟩

/-- For every length at least two, the edge-robust extremal number of the
one-branch theta has sharp linear growth. -/
theorem edgeExtremal_isTheta_linear (k : ℕ) (hk : 2 ≤ k) (qE : ℕ) :
    (fun n : ℕ => (edgeExtremal (thetaFin k hk 1) qE n : ℝ)) =Θ[atTop]
      (fun n : ℕ => (n : ℝ)) :=
  E571ConflictTree.edgeExtremal_isTheta_linear (thetaFin k hk 1)
    (thetaOneFin_isTree k hk) (threePath_contained_thetaOneFin k hk) qE

/-- The same sharp linear growth holds simultaneously for local vertex
and edge conflicts. -/
theorem jointExtremal_isTheta_linear (k : ℕ) (hk : 2 ≤ k) (qV qE : ℕ) :
    (fun n : ℕ => (jointExtremal (thetaFin k hk 1) qV qE n : ℝ)) =Θ[atTop]
      (fun n : ℕ => (n : ℝ)) :=
  E571ConflictTree.jointExtremal_isTheta_linear (thetaFin k hk 1)
    (thetaOneFin_isTree k hk) (threePath_contained_thetaOneFin k hk) qV qE

end E571ThetaOneConflict
