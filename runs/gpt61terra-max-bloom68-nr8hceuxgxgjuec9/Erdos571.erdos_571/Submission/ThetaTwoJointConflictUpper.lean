import Submission.VertexEdgeConflict
import Submission.ThetaTwoConflictUpper

/-!
# Simultaneous vertex- and edge-conflict robust two-edge theta bound

The diameter-two reduction turns vertex conflicts into a locally bounded
edge relation after deleting only `O(qV*n)` host edges.  The edge-only
`theta_{2,p}` theorem then gives the same sharp `3/2` exponent with both
kinds of conflicts present.
-/

open Finset SimpleGraph
open scoped Classical

namespace E571ThetaTwoJointConflict

open E571EdgeConflict E571VertexEdgeConflict E571ThetaTwoConflict
open E571CompleteBipartiteUpper E571ThetaFamily

/-- Every two distinct vertices of `K_{2,p}`, `p > 0`, are adjacent or have
a common neighbor. -/
theorem diameterTwo_K (p : ℕ) (hp : 0 < p) : DiameterTwo (K 2 p) := by
  intro a b hab
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      right
      refine ⟨Sum.inr ⟨0,hp⟩, ?_, ?_⟩ <;> simp [K]
    | inr j => left; simp [K]
  | inr i =>
    cases b with
    | inl j => left; simp [K]
    | inr j =>
      right
      refine ⟨Sum.inl (0 : Fin 2), ?_, ?_⟩ <;> simp [K]

/-- The local bound of the edge relation encoding both conflict types. -/
def combinedBound (qV qE : ℕ) : ℕ := qE+2*qV+2

/-- Explicit integral coefficient for the simultaneous robust upper bound. -/
def jointConstant (p qV qE : ℕ) : ℕ :=
  2 * (edgeConstant p (combinedBound qV qE) + qV^2)

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (RV : V → V → Prop) (RE : Sym2 V → Sym2 V → Prop)

/-- Absence of a jointly clean theta makes the vertex-cleaned host free of
edge-clean theta copies for the derived locally bounded edge relation. -/
theorem derived_free (p : ℕ) (hp : 0 < p) (hsymV : Std.Symm RV)
    (hfree : ¬ JointCleanCopy G RV RE (theta 2 (by decide) p)) :
    ¬ CleanCopy (theta 2 (by decide) p) (vertexCleanGraph G RV hsymV) (combined RV RE) := by
  intro hc
  have hcK : CleanCopy (K 2 p) (vertexCleanGraph G RV hsymV) (combined RV RE) :=
    cleanCopy_of_copy (thetaTwoIso p).symm.toCopy hc
  have hK : JointCleanCopy G RV RE (K 2 p) :=
    joint_of_clean_diameterTwo G RV RE (K 2 p) (diameterTwo_K p hp) hsymV hcK
  exact hfree (jointCleanCopy_of_copy G RV RE (thetaTwoIso p).toCopy hK)

/-- Simultaneous vertex/edge conflict robustness, in integral form. -/
theorem edges_sq_le (p qV qE : ℕ) (hp : 0 < p)
    (hsymV : Std.Symm RV) (hsymE : Std.Symm RE)
    (hV : LocallyVertexBounded G RV qV) (hE : LocallyBounded G RE qE)
    (hfree : ¬ JointCleanCopy G RV RE (theta 2 (by decide) p)) :
    G.edgeFinset.card^2 ≤ jointConstant p qV qE * (Fintype.card V)^3 := by
  classical
  let H := vertexCleanGraph G RV hsymV
  let Q := combinedBound qV qE
  have hlocalG : LocallyBounded G (combined RV RE) Q := by
    exact combined_locally_bounded G RV RE qV qE hV hE
  have hlocalH : LocallyBounded H (combined RV RE) Q :=
    locally_bounded_of_le G (combined RV RE) H (vertexCleanGraph_le G RV hsymV) Q hlocalG
  have hsym : Std.Symm (combined RV RE) := combined_symm RV RE hsymV hsymE
  have hfreeH : ¬ CleanCopy (theta 2 (by decide) p) H (combined RV RE) :=
    derived_free G RV RE p hp hsymV hfree
  have hHfour := E571ThetaTwoConflict.four_edges_sq_le H (combined RV RE) p Q hp hsym hlocalH hfreeH
  have hHsq : H.edgeFinset.card^2 ≤ edgeConstant p Q * (Fintype.card V)^3 := by nlinarith
  have hsize : G.edgeFinset.card ≤ H.edgeFinset.card + qV*Fintype.card V :=
    edges_le_vertexClean_add G RV qV hsymV hV
  have hn : (Fintype.card V)^2 ≤ (Fintype.card V)^3 := by
    by_cases hzero : Fintype.card V = 0
    · simp [hzero]
    · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hzero) (by decide)
  have hbad : (qV*Fintype.card V)^2 ≤ qV^2*(Fintype.card V)^3 := by
    rw [Nat.mul_pow]
    exact Nat.mul_le_mul_left _ hn
  have hquadratic : (H.edgeFinset.card + qV*Fintype.card V)^2 ≤
      2*(H.edgeFinset.card^2 + (qV*Fintype.card V)^2) := by
    have h := two_mul_le_add_sq H.edgeFinset.card (qV*Fintype.card V)
    nlinarith
  calc
    G.edgeFinset.card^2 ≤ (H.edgeFinset.card + qV*Fintype.card V)^2 :=
      Nat.pow_le_pow_left hsize 2
    _ ≤ 2*(H.edgeFinset.card^2 + (qV*Fintype.card V)^2) := hquadratic
    _ ≤ 2*(edgeConstant p Q * (Fintype.card V)^3 + qV^2*(Fintype.card V)^3) :=
      Nat.mul_le_mul_left 2 (Nat.add_le_add hHsq hbad)
    _ = jointConstant p qV qE * (Fintype.card V)^3 := by
      simp only [jointConstant, Q]
      ring

/-- In every finite host, forbidding a theta with both types of conflicts
absent forces `O_{p,qV,qE}(n^(3/2))` edges. -/
theorem edges_le_rpow (p qV qE : ℕ) (hp : 0 < p)
    (hsymV : Std.Symm RV) (hsymE : Std.Symm RE)
    (hV : LocallyVertexBounded G RV qV) (hE : LocallyBounded G RE qE)
    (hfree : ¬ JointCleanCopy G RV RE (theta 2 (by decide) p)) :
    (G.edgeFinset.card : ℝ) ≤ (jointConstant p qV qE : ℝ) *
      (Fintype.card V : ℝ)^(1 + 1/(2 : ℝ)) := by
  have h := E571CompleteBipartiteUpper.le_rpow_of_integral_power_bound
    G.edgeFinset.card (Fintype.card V) 2 3 (jointConstant p qV qE) (by omega)
    (edges_sq_le G RV RE p qV qE hp hsymV hsymE hV hE hfree)
  norm_num at h ⊢
  exact h

/-- Density form producing an actual theta with both kinds of conflicts
absent. -/
theorem exists_joint_theta_of_edges_gt (p qV qE : ℕ) (hp : 0 < p)
    (hsymV : Std.Symm RV) (hsymE : Std.Symm RE)
    (hV : LocallyVertexBounded G RV qV) (hE : LocallyBounded G RE qE)
    (hdense : (jointConstant p qV qE : ℝ) * (Fintype.card V : ℝ)^(1 + 1/(2 : ℝ)) <
      (G.edgeFinset.card : ℝ)) :
    JointCleanCopy G RV RE (theta 2 (by decide) p) := by
  by_contra hfree
  exact (not_lt_of_ge (edges_le_rpow G RV RE p qV qE hp hsymV hsymE hV hE hfree)) hdense

end E571ThetaTwoJointConflict
