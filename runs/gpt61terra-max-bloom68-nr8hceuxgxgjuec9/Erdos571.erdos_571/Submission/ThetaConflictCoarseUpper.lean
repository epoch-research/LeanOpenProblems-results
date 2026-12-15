import Submission.ConflictBipartiteUpper
import Submission.ThetaFamilyPath

/-!
# All-length, all-branch locally conflict-robust coarse theta bound

For `theta_{k,p}` with `k ≥ 2`, a sufficiently large ordinary biclique
contains a jointly vertex/edge-conflict-free copy.  Kővári–Sós–Turán gives
an explicit exponent strictly less than two for every fixed `k,p,qV,qE`.
This is a genuine local-conflict bound, but it is not asserted to be the
sharp `1+1/k` bound when `k ≥ 3` and `p ≥ 2`.
-/

open Finset SimpleGraph Filter Asymptotics
open scoped Classical

namespace E571ThetaConflictCoarse

open E571EdgeConflict E571VertexEdgeConflict E571DiameterTwoConflict
open E571ConflictBiclique E571ConflictBipartite E571ThetaFamily

/-- Size of the finite-labelled theta pattern. -/
def thetaOrder (k p : ℕ) : ℕ := 2 + p*(k-1)

/-- Explicit biclique size used by the local-conflict selection proof. -/
def thetaBicliqueSize (k p qV qE : ℕ) : ℕ :=
  bicliqueSize (thetaOrder k p) qV qE

@[simp] theorem thetaOrder_pos (k p : ℕ) : 0 < thetaOrder k p := by
  simp [thetaOrder]

@[simp] theorem thetaBicliqueSize_pos (k p qV qE : ℕ) :
    0 < thetaBicliqueSize k p qV qE := bicliqueSize_pos _ _ _

/-- The all-length coarse exponent is strictly subquadratic. -/
theorem theta_exponent_lt_two (k p qV qE : ℕ) :
    (2 : ℝ) - 1/(thetaBicliqueSize k p qV qE : ℝ) < 2 :=
  coarse_exponent_lt_two (thetaOrder k p) qV qE

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (RV : V → V → Prop) (RE : Sym2 V → Sym2 V → Prop)

/-- A joint-clean-free theta host is free of the explicit large ordinary
biclique.  Relations need only satisfy the local bounds, not symmetry. -/
theorem biclique_free_of_theta_joint_free (k : ℕ) (hk : 2 ≤ k) (p qV qE : ℕ)
    (hV : LocallyVertexBounded G RV qV) (hE : LocallyBounded G RE qE)
    (hfree : ¬ JointCleanCopy G RV RE (theta k hk p)) :
    (E571CompleteBipartiteUpper.K (thetaBicliqueSize k p qV qE)
      (thetaBicliqueSize k p qV qE)).Free G := by
  have hfreeFin : ¬ JointCleanCopy G RV RE (thetaFin k hk p) := by
    intro hc
    exact hfree (jointCleanCopy_of_copy G RV RE (thetaFinIso k hk p).toCopy hc)
  exact biclique_free_of_joint_free G RV RE (thetaFin k hk p) (thetaOrder_pos k p)
    (thetaFin_bipartite k hk p) qV qE hV hE hfreeFin

/-- Explicit polynomial bound for every theta length and branch count. -/
theorem edges_pow_le (k : ℕ) (hk : 2 ≤ k) (p qV qE : ℕ)
    (hV : LocallyVertexBounded G RV qV) (hE : LocallyBounded G RE qE)
    (hfree : ¬ JointCleanCopy G RV RE (theta k hk p)) :
    G.edgeFinset.card^(thetaBicliqueSize k p qV qE) ≤
      (thetaBicliqueSize k p qV qE + (thetaBicliqueSize k p qV qE)^2) *
        (Fintype.card V)^(2*thetaBicliqueSize k p qV qE-1) := by
  have hK := biclique_free_of_theta_joint_free G RV RE k hk p qV qE hV hE hfree
  exact E571CompleteBipartiteUpper.edges_pow_le G _ _ (thetaBicliqueSize_pos k p qV qE) hK

/-- All-orders, simultaneously robust subquadratic theta upper bound. -/
theorem edges_le_rpow (k : ℕ) (hk : 2 ≤ k) (p qV qE : ℕ)
    (hV : LocallyVertexBounded G RV qV) (hE : LocallyBounded G RE qE)
    (hfree : ¬ JointCleanCopy G RV RE (theta k hk p)) :
    (G.edgeFinset.card : ℝ) ≤
      (thetaBicliqueSize k p qV qE + (thetaBicliqueSize k p qV qE)^2 : ℕ) *
        (Fintype.card V : ℝ)^(2 - 1/(thetaBicliqueSize k p qV qE : ℝ)) := by
  have hK := biclique_free_of_theta_joint_free G RV RE k hk p qV qE hV hE hfree
  exact E571CompleteBipartiteUpper.edges_le_rpow G _ _ (thetaBicliqueSize_pos k p qV qE) hK

/-- Above the explicit coarse threshold there is an actual jointly clean
non-induced theta copy, for every `k ≥ 2` and every `p`. -/
theorem theta_joint_of_edges_gt (k : ℕ) (hk : 2 ≤ k) (p qV qE : ℕ)
    (hV : LocallyVertexBounded G RV qV) (hE : LocallyBounded G RE qE)
    (hdense : (thetaBicliqueSize k p qV qE + (thetaBicliqueSize k p qV qE)^2 : ℕ) *
      (Fintype.card V : ℝ)^(2 - 1/(thetaBicliqueSize k p qV qE : ℝ)) <
        (G.edgeFinset.card : ℝ)) : JointCleanCopy G RV RE (theta k hk p) := by
  by_contra hfree
  exact (not_lt_of_ge (edges_le_rpow G RV RE k hk p qV qE hV hE hfree)) hdense

/-- Edge-only version of the same all-length locally robust bound. -/
theorem edge_only_edges_le_rpow (k : ℕ) (hk : 2 ≤ k) (p qE : ℕ)
    (hE : LocallyBounded G RE qE) (hfree : ¬ CleanCopy (theta k hk p) G RE) :
    (G.edgeFinset.card : ℝ) ≤
      (thetaBicliqueSize k p 0 qE + (thetaBicliqueSize k p 0 qE)^2 : ℕ) *
        (Fintype.card V : ℝ)^(2 - 1/(thetaBicliqueSize k p 0 qE : ℝ)) := by
  let RV : V → V → Prop := fun _ _ => False
  have hV : LocallyVertexBounded G RV 0 := by
    intro z v
    simp [RV]
  have hfreeJoint : ¬ JointCleanCopy G RV RE (theta k hk p) := by
    rintro ⟨f, _, he⟩
    exact hfree ⟨f, he⟩
  exact edges_le_rpow G RV RE k hk p 0 qE hV hE hfreeJoint

/-- Simultaneous robust extremal-number bound for every fixed theta. -/
theorem jointExtremal_isBigO (k : ℕ) (hk : 2 ≤ k) (p qV qE : ℕ) :
    (fun n : ℕ => (jointExtremal (thetaFin k hk p) qV qE n : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^(2 - 1/(thetaBicliqueSize k p qV qE : ℝ))) :=
  E571ConflictBipartite.jointExtremal_isBigO (thetaOrder k p) (thetaFin k hk p)
    (thetaOrder_pos k p) (thetaFin_bipartite k hk p) qV qE

/-- Edge-only robust extremal-number bound for every fixed theta. -/
theorem edgeExtremal_isBigO (k : ℕ) (hk : 2 ≤ k) (p qE : ℕ) :
    (fun n : ℕ => (edgeExtremal (thetaFin k hk p) qE n : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^(2 - 1/(thetaBicliqueSize k p 0 qE : ℝ))) := by
  have hdom : (fun n : ℕ => (edgeExtremal (thetaFin k hk p) qE n : ℝ)) =O[atTop]
      (fun n : ℕ => (jointExtremal (thetaFin k hk p) 0 qE n : ℝ)) := by
    apply Asymptotics.isBigO_of_le
    intro n
    have h : (edgeExtremal (thetaFin k hk p) qE n : ℝ) ≤
        (jointExtremal (thetaFin k hk p) 0 qE n : ℝ) := by
      exact_mod_cast edgeExtremal_le_jointExtremal (thetaFin k hk p) 0 qE n
    simpa [Real.norm_eq_abs] using h
  exact hdom.trans (jointExtremal_isBigO k hk p 0 qE)

end E571ThetaConflictCoarse
