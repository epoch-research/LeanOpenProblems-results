import Submission.ThetaConflictMomentUpper
import Submission.ConflictCopyPullback
import Submission.ConflictRegularization
import Submission.ThetaFamilyPath

/-!
# Sharp locally conflict-robust theta upper bound

For every `k ≥ 2` and branch count `p`, every finite graph with symmetric
locally bounded vertex and physical-edge conflict relations and no jointly
clean `theta_{k,p}` has `O(n^(1+1/k))` edges.  The all-host theorem follows
from the local bad-cycle moment estimate, walk log-convexity, and the
proved density-preserving almost-regularization.  In particular, no global
bound on conflict classes is assumed.
-/

open Finset SimpleGraph
open scoped Classical

namespace E571ThetaConflictSharp

open E571ThetaFamily E571EdgeConflict E571VertexEdgeConflict
open E571ThetaConflictMoment E571ConflictCopyPullback E571ConflictRegularization

/-- Explicit natural constant in the sharp integral bound. -/
def edgePowerConstant (k p qV qE : ℕ) : ℕ :=
  4^k * almostRegularEdgeConstant k p qV qE (almostRegularFactor k)

/-- The exact `k`th root of the integral constant. -/
def edgeConstant (k p qV qE : ℕ) : ℕ :=
  4 * (almostRegularFactor k * (momentFactor k p qV qE * almostRegularFactor k))

theorem edgePowerConstant_eq_pow (k p qV qE : ℕ) :
    edgePowerConstant k p qV qE = (edgeConstant k p qV qE)^k := by
  simp only [edgePowerConstant, edgeConstant, almostRegularEdgeConstant, mul_pow]

/-- Extract a real-power bound without inflating a perfect-power
coefficient. -/
theorem le_rpow_of_perfect_power_bound (E n k e A : ℕ) (hk : 0 < k)
    (hbound : E^k ≤ A^k * n^e) :
    (E : ℝ) ≤ (A : ℝ) * (n : ℝ)^((e : ℝ)/k) := by
  have hkne : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hexp : ((e : ℝ)/k) * k = e := by field_simp
  have hpow : ((n : ℝ)^((e : ℝ)/k))^k = (n : ℝ)^e := by
    rw [← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ n), hexp, Real.rpow_natCast]
  have hboundR : (E : ℝ)^k ≤ (A : ℝ)^k * (n : ℝ)^e := by exact_mod_cast hbound
  apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg E)
    (mul_nonneg (Nat.cast_nonneg A) (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    (show k ≠ 0 by omega)).mp
  rw [mul_pow, hpow]
  exact hboundR

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (RV : V → V → Prop) (RE : Sym2 V → Sym2 V → Prop)

set_option maxHeartbeats 2000000 in
/-- Sharp integral all-host bound for a jointly conflict-free theta with
at least two branches. -/
theorem edges_power_le (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 2 ≤ p)
    (qV qE : ℕ) (hsymV : Std.Symm RV) (hsymE : Std.Symm RE)
    (hV : LocallyVertexBounded G RV qV) (hE : LocallyBounded G RE qE)
    (hfree : ¬ JointCleanCopy G RV RE (theta k hk p)) :
    G.edgeFinset.card^k ≤ edgePowerConstant k p qV qE * (Fintype.card V)^(k+1) := by
  classical
  let C := almostRegularEdgeConstant k p qV qE (almostRegularFactor k)
  have hn : supportCount G ≤ Fintype.card V := by
    rw [supportCount_eq_card]
    exact Fintype.card_subtype_le _
  by_cases he0 : edgeCount G = 0
  · have he : G.edgeFinset.card = 0 := by simpa only [edgeCount_eq_card] using he0
    simp [he, show k ≠ 0 by omega]
  · have heG : 0 < edgeCount G := Nat.pos_of_ne_zero he0
    obtain ⟨J,d,hJG,heJ,hd,hmin,hmax,hcompare⟩ :=
      exists_almost_regular_subgraph G k (by omega) heG
    let H := J.induce J.support
    let i : H.Copy G := (SimpleGraph.Copy.ofLE J G hJG).comp (SimpleGraph.Copy.induce J J.support)
    let RV' := vertexRel H G i RV
    let RE' := edgeRel H G i RE
    have hV' : LocallyVertexBounded H RV' qV := vertexRel_locally_bounded H G i RV qV hV
    have hE' : LocallyBounded H RE' qE := edgeRel_locally_bounded H G i RE qE hE
    have hsV' : Std.Symm RV' := vertexRel_symm H G i RV hsymV
    have hsE' : Std.Symm RE' := edgeRel_symm H G i RE hsymE
    have hfree' : ¬ JointCleanCopy H RV' RE' (theta k hk p) := by
      intro hcopy
      exact hfree (jointCleanCopy_push H G i (theta k hk p) RV RE hcopy)
    have hmin' : ∀ x : J.support, d ≤ H.degree x := by
      intro x
      change d ≤ (J.induce J.support).degree x
      rw [J.degree_induce_support]
      rw [← vertexDegree_eq_degree]
      exact hmin x.val x.property
    have hmax' : ∀ x : J.support, H.degree x ≤ almostRegularFactor k*d := by
      intro x
      change (J.induce J.support).degree x ≤ almostRegularFactor k*d
      rw [J.degree_induce_support]
      rw [← vertexDegree_eq_degree]
      exact hmax x.val x.property
    have hHedge : H.edgeFinset.card = edgeCount J := by
      change (J.induce J.support).edgeFinset.card = edgeCount J
      rw [J.card_edgeFinset_induce_support, edgeCount_eq_card]
    have hHverts : Fintype.card J.support = supportCount J := (supportCount_eq_card J).symm
    have hJpow : edgeCount J^k ≤ C * supportCount J^(k+1) := by
      have h := almostRegular_edges_power_le H RV' RE' hsV' hsE' qV qE
        (almostRegularFactor k) d k hk hV' hE' hmax' hmin' p hp hfree'
      rw [hHedge, hHverts] at h
      exact h
    have hmJ : 0 < supportCount J^(k+1) := Nat.pow_pos (supportCount_pos J heJ)
    have hmul : edgeCount G^k * supportCount J^(k+1) ≤
        (4^k*C*supportCount G^(k+1)) * supportCount J^(k+1) := by
      calc
        _ ≤ (4*edgeCount J)^k * supportCount G^(k+1) := hcompare
        _ = 4^k*edgeCount J^k * supportCount G^(k+1) := by rw [mul_pow]
        _ ≤ 4^k*(C*supportCount J^(k+1)) * supportCount G^(k+1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hJpow)
        _ = (4^k*C*supportCount G^(k+1)) * supportCount J^(k+1) := by ring
    have hcanonical : edgeCount G^k ≤ 4^k*C*supportCount G^(k+1) :=
      Nat.le_of_mul_le_mul_right hmul hmJ
    have hfinal : edgeCount G^k ≤ edgePowerConstant k p qV qE * (Fintype.card V)^(k+1) := by
      calc
        _ ≤ 4^k*C*supportCount G^(k+1) := hcanonical
        _ ≤ 4^k*C*(Fintype.card V)^(k+1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _)
        _ = _ := rfl
    simpa only [edgeCount_eq_card] using hfinal

/-- The same sharp bound for all branch counts, including zero and one,
by containment in a theta with `p+2` branches. -/
theorem edges_power_le_all_p (k : ℕ) (hk : 2 ≤ k) (p qV qE : ℕ)
    (hsymV : Std.Symm RV) (hsymE : Std.Symm RE)
    (hV : LocallyVertexBounded G RV qV) (hE : LocallyBounded G RE qE)
    (hfree : ¬ JointCleanCopy G RV RE (theta k hk p)) :
    G.edgeFinset.card^k ≤ edgePowerConstant k (p+2) qV qE * (Fintype.card V)^(k+1) := by
  have hfree' : ¬ JointCleanCopy G RV RE (theta k hk (p+2)) := by
    intro hcopy
    obtain ⟨i⟩ := theta_contained k hk (show p ≤ p+2 by omega)
    exact hfree (jointCleanCopy_of_copy G RV RE i hcopy)
  exact edges_power_le G RV RE k hk (p+2) (by omega) qV qE hsymV hsymE hV hE hfree'

/-- Sharp real-power all-host bound for at least two branches, with
exact root of the integral coefficient. -/
theorem edges_le_rpow_two_branches (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 2 ≤ p)
    (qV qE : ℕ) (hsymV : Std.Symm RV) (hsymE : Std.Symm RE)
    (hV : LocallyVertexBounded G RV qV) (hE : LocallyBounded G RE qE)
    (hfree : ¬ JointCleanCopy G RV RE (theta k hk p)) :
    (G.edgeFinset.card : ℝ) ≤ (edgeConstant k p qV qE : ℕ) *
      (Fintype.card V : ℝ)^(1+1/(k : ℝ)) := by
  have hpow := edges_power_le G RV RE k hk p hp qV qE hsymV hsymE hV hE hfree
  rw [edgePowerConstant_eq_pow] at hpow
  have h := le_rpow_of_perfect_power_bound G.edgeFinset.card (Fintype.card V) k (k+1)
    (edgeConstant k p qV qE) (by omega) hpow
  simpa only [E571ThetaFamily.integral_exponent k hk] using h

/-- Sharp real-power all-host bound for every branch count. -/
theorem edges_le_rpow (k : ℕ) (hk : 2 ≤ k) (p qV qE : ℕ)
    (hsymV : Std.Symm RV) (hsymE : Std.Symm RE)
    (hV : LocallyVertexBounded G RV qV) (hE : LocallyBounded G RE qE)
    (hfree : ¬ JointCleanCopy G RV RE (theta k hk p)) :
    (G.edgeFinset.card : ℝ) ≤ (edgeConstant k (p+2) qV qE : ℕ) *
      (Fintype.card V : ℝ)^(1+1/(k : ℝ)) := by
  have hpow := edges_power_le_all_p G RV RE k hk p qV qE hsymV hsymE hV hE hfree
  rw [edgePowerConstant_eq_pow] at hpow
  have h := le_rpow_of_perfect_power_bound G.edgeFinset.card (Fintype.card V) k (k+1)
    (edgeConstant k (p+2) qV qE) (by omega) hpow
  simpa only [E571ThetaFamily.integral_exponent k hk] using h

/-- A density above the explicit sharp threshold forces a theta whose
vertices and physical edges avoid both local conflict relations. -/
theorem joint_theta_of_edges_gt (k : ℕ) (hk : 2 ≤ k) (p qV qE : ℕ)
    (hsymV : Std.Symm RV) (hsymE : Std.Symm RE)
    (hV : LocallyVertexBounded G RV qV) (hE : LocallyBounded G RE qE)
    (hdense : (edgeConstant k (p+2) qV qE : ℕ) *
      (Fintype.card V : ℝ)^(1+1/(k : ℝ)) < (G.edgeFinset.card : ℝ)) :
    JointCleanCopy G RV RE (theta k hk p) := by
  by_contra hfree
  exact (not_lt_of_ge (edges_le_rpow G RV RE k hk p qV qE hsymV hsymE hV hE hfree)) hdense

/-- Sharp integral edge-only form with the direct `p`-branch coefficient. -/
theorem edge_only_edges_power_le_two_branches (k : ℕ) (hk : 2 ≤ k)
    (p : ℕ) (hp : 2 ≤ p) (qE : ℕ) (hsymE : Std.Symm RE)
    (hE : LocallyBounded G RE qE) (hfree : ¬ CleanCopy (theta k hk p) G RE) :
    G.edgeFinset.card^k ≤ edgePowerConstant k p 0 qE * (Fintype.card V)^(k+1) := by
  let R0 : V → V → Prop := fun _ _ => False
  have hs0 : Std.Symm R0 := ⟨fun _ _ h => h.elim⟩
  have h0 : LocallyVertexBounded G R0 0 := by
    intro z v
    simp [R0]
  have hfree0 : ¬ JointCleanCopy G R0 RE (theta k hk p) := by
    rintro ⟨f,_,he⟩
    exact hfree ⟨f,he⟩
  exact edges_power_le G R0 RE k hk p hp 0 qE hs0 hsymE h0 hE hfree0

/-- Exact-root real-power edge-only bound, without the `p+2` convenience
inflation when the branch count is at least two. -/
theorem edge_only_edges_le_rpow_two_branches (k : ℕ) (hk : 2 ≤ k)
    (p : ℕ) (hp : 2 ≤ p) (qE : ℕ) (hsymE : Std.Symm RE)
    (hE : LocallyBounded G RE qE) (hfree : ¬ CleanCopy (theta k hk p) G RE) :
    (G.edgeFinset.card : ℝ) ≤ (edgeConstant k p 0 qE : ℕ) *
      (Fintype.card V : ℝ)^(1+1/(k : ℝ)) := by
  have hpow := edge_only_edges_power_le_two_branches G RE k hk p hp qE hsymE hE hfree
  rw [edgePowerConstant_eq_pow] at hpow
  have h := le_rpow_of_perfect_power_bound G.edgeFinset.card (Fintype.card V) k (k+1)
    (edgeConstant k p 0 qE) (by omega) hpow
  simpa only [E571ThetaFamily.integral_exponent k hk] using h

/-- Sharp integral edge-only form for a genuinely local physical-edge
relation, with every branch count included. -/
theorem edge_only_edges_power_le (k : ℕ) (hk : 2 ≤ k) (p qE : ℕ)
    (hsymE : Std.Symm RE) (hE : LocallyBounded G RE qE)
    (hfree : ¬ CleanCopy (theta k hk p) G RE) :
    G.edgeFinset.card^k ≤ edgePowerConstant k (p+2) 0 qE * (Fintype.card V)^(k+1) := by
  let R0 : V → V → Prop := fun _ _ => False
  have hs0 : Std.Symm R0 := ⟨fun _ _ h => h.elim⟩
  have h0 : LocallyVertexBounded G R0 0 := by
    intro z v
    simp [R0]
  have hfree0 : ¬ JointCleanCopy G R0 RE (theta k hk p) := by
    rintro ⟨f,_,he⟩
    exact hfree ⟨f,he⟩
  exact edges_power_le_all_p G R0 RE k hk p 0 qE hs0 hsymE h0 hE hfree0

/-- Sharp edge-only form with a genuinely local physical-edge relation. -/
theorem edge_only_edges_le_rpow (k : ℕ) (hk : 2 ≤ k) (p qE : ℕ)
    (hsymE : Std.Symm RE) (hE : LocallyBounded G RE qE)
    (hfree : ¬ CleanCopy (theta k hk p) G RE) :
    (G.edgeFinset.card : ℝ) ≤ (edgeConstant k (p+2) 0 qE : ℕ) *
      (Fintype.card V : ℝ)^(1+1/(k : ℝ)) := by
  let R0 : V → V → Prop := fun _ _ => False
  have hs0 : Std.Symm R0 := ⟨fun _ _ h => h.elim⟩
  have h0 : LocallyVertexBounded G R0 0 := by
    intro z v
    simp [R0]
  have hfree0 : ¬ JointCleanCopy G R0 RE (theta k hk p) := by
    rintro ⟨f,_,he⟩
    exact hfree ⟨f,he⟩
  exact edges_le_rpow G R0 RE k hk p 0 qE hs0 hsymE h0 hE hfree0

end E571ThetaConflictSharp
