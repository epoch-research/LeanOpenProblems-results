import Submission.ThetaConflictMomentUpper
import Submission.ConflictCopyPullback
import Submission.ThetaFamilyPeeling
import Submission.LocalConflictExtension
import Submission.DiameterTwoConflictExtremal

/-!
# An all-length locally robust subquadratic theta bound

The local bad-cycle moment estimate and elementary log-convexity imply
that a theta-free graph has a low-degree support vertex in every
subgraph.  Peeling gives the unconditional bound

`ex_VE(theta_{k,p}, n; qV,qE) = O(n^(3/2 + 1/(2k)))`

for every fixed `k ≥ 2` and `p ≥ 2`.  The vertex and physical-edge
conflicts are only locally bounded.  This improves the elementary
biclique-based exponent uniformly, but it is not the sharp `1+1/k`
exponent for `k ≥ 3`.  Almost-regular hosts have the sharp exponent by
`ThetaConflictMomentUpper`.
-/

open Finset SimpleGraph Filter Asymptotics
open scoped Classical

namespace E571ThetaConflictImproved

open E571ConflictWalkAverage E571EdgeConflict E571VertexEdgeConflict
open E571ThetaFamily E571ThetaConflictMoment E571ConflictCopyPullback
open E571LocalConflictExtension E571DiameterTwoConflict

/-- A positive threshold coefficient; intentionally not optimized. -/
def degreeCoefficient (k p qV qE : ℕ) : ℕ := (momentFactor k p qV qE)^k + 1

/-- Low-degree peeling threshold based on a `2k`th root. -/
def degreeThreshold (k p qV qE n : ℕ) : ℕ :=
  degreeCoefficient k p qV qE * (Nat.nthRoot (2*k) (n^(k+1)) + 1)

/-- Integral edge-power constant. -/
def edgePowerConstant (k p qV qE : ℕ) : ℕ := (2*degreeCoefficient k p qV qE)^(2*k)

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (RV : V → V → Prop) (RE : Sym2 V → Sym2 V → Prop)

set_option maxHeartbeats 2000000 in
/-- A jointly theta-free host with nonempty support has a support vertex
below the explicit threshold. -/
theorem exists_low_degree_in_support (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 2 ≤ p)
    (qV qE : ℕ) (hsymV : Std.Symm RV) (hsymE : Std.Symm RE)
    (hV : LocallyVertexBounded G RV qV) (hE : LocallyBounded G RE qE)
    (hfree : ¬ JointCleanCopy G RV RE (theta k hk p)) (hs : G.support.Nonempty) :
    ∃ v ∈ G.support, G.degree v ≤ degreeThreshold k p qV qE (Fintype.card V) := by
  classical
  obtain ⟨v,hv⟩ := hs
  by_contra hnone
  let H := G.induce G.support
  let i : H.Copy G := SimpleGraph.Copy.induce G G.support
  let RV' := vertexRel H G i RV
  let RE' := edgeRel H G i RE
  let n := Fintype.card V
  let C := momentFactor k p qV qE
  let B := degreeCoefficient k p qV qE
  let r := Nat.nthRoot (2*k) (n^(k+1))
  let d := degreeThreshold k p qV qE n + 1
  letI : Nonempty G.support := ⟨⟨v,hv⟩⟩
  have hmin : ∀ x : G.support, d ≤ H.degree x := by
    intro x
    have hnot : ¬ G.degree x.val ≤ degreeThreshold k p qV qE n :=
      fun hd => hnone ⟨x.val,x.property,hd⟩
    change d ≤ (G.induce G.support).degree x
    rw [G.degree_induce_support]
    dsimp [d]
    omega
  have hmax : ∀ x : G.support, H.degree x ≤ n := by
    intro x
    change (G.induce G.support).degree x ≤ n
    rw [G.degree_induce_support]
    exact (G.degree_lt_card_verts x.val).le
  have hV' : LocallyVertexBounded H RV' qV := vertexRel_locally_bounded H G i RV qV hV
  have hE' : LocallyBounded H RE' qE := edgeRel_locally_bounded H G i RE qE hE
  have hsV' : Std.Symm RV' := vertexRel_symm H G i RV hsymV
  have hsE' : Std.Symm RE' := edgeRel_symm H G i RE hsymE
  have hfree' : ¬ JointCleanCopy H RV' RE' (theta k hk p) := by
    intro hcopy
    exact hfree (jointCleanCopy_push H G i (theta k hk p) RV RE hcopy)
  have hbound := minDegree_power_le H RV' RE' hsV' hsE' qV qE n d k hk hV' hE'
    hmax hmin p hp hfree'
  have hcard : Fintype.card G.support ≤ n := Fintype.card_subtype_le _
  have hupper : d^(2*k) ≤ C^k * n^(k+1) := by
    calc
      _ ≤ Fintype.card G.support * (C*n)^k := hbound
      _ ≤ n*(C*n)^k := Nat.mul_le_mul_right _ hcard
      _ = C^k * n^(k+1) := by rw [mul_pow, pow_succ]; ring
  have hB : C^k < B := by dsimp [B, degreeCoefficient, C]; omega
  have hBpos : 0 < B := by omega
  have hBpow : C^k ≤ B^(2*k) :=
    (Nat.le_of_lt hB).trans (Nat.le_self_pow (by omega : 2*k ≠ 0) B)
  have hBpowpos : 0 < B^(2*k) := Nat.pow_pos hBpos
  have hroot : n^(k+1) < (r+1)^(2*k) :=
    Nat.lt_pow_nthRoot_add_one (by omega : 2*k ≠ 0) (n^(k+1))
  have hstrict : C^k * n^(k+1) < B^(2*k) * (r+1)^(2*k) := by
    calc
      _ ≤ B^(2*k) * n^(k+1) := Nat.mul_le_mul_right _ hBpow
      _ < B^(2*k) * (r+1)^(2*k) := Nat.mul_lt_mul_of_pos_left hroot hBpowpos
  have hd : B*(r+1) ≤ d := by dsimp [d, degreeThreshold, B, r, n]; omega
  have hdPow : B^(2*k) * (r+1)^(2*k) ≤ d^(2*k) := by
    simpa only [mul_pow] using Nat.pow_le_pow_left hd (2*k)
  exact (not_lt_of_ge hupper) (hstrict.trans_le hdPow)

/-- Hereditary peeling gives an all-orders edge bound. -/
theorem edges_le_threshold (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 2 ≤ p)
    (qV qE : ℕ) (hsymV : Std.Symm RV) (hsymE : Std.Symm RE)
    (hV : LocallyVertexBounded G RV qV) (hE : LocallyBounded G RE qE)
    (hfree : ¬ JointCleanCopy G RV RE (theta k hk p)) :
    G.edgeFinset.card ≤ degreeThreshold k p qV qE (Fintype.card V) * Fintype.card V := by
  classical
  have hlow : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], H ≤ G → H.support.Nonempty →
      ∃ v ∈ H.support, H.degree v ≤ degreeThreshold k p qV qE (Fintype.card V) := by
    intro H inst hle hs
    have hVH := locallyVertexBounded_of_le G RV H hle qV hV
    have hEH := locally_bounded_of_le G RE H hle qE hE
    have hfreeH : ¬ JointCleanCopy H RV RE (theta k hk p) := by
      intro hcopy
      exact hfree (jointCleanCopy_of_le G RV RE (theta k hk p) H hle hcopy)
    exact exists_low_degree_in_support H RV RE k hk p hp qV qE hsymV hsymE hVH hEH hfreeH hs
  have h := E571ThetaFamilyPeeling.edges_le_support_of_hereditary_low_degree
    G (degreeThreshold k p qV qE (Fintype.card V)) hlow
  exact h.trans (Nat.mul_le_mul_left _ (Fintype.card_subtype_le _))

/-- Polynomial form of the improved all-length conflict-robust bound. -/
theorem edges_power_le (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 2 ≤ p)
    (qV qE : ℕ) (hsymV : Std.Symm RV) (hsymE : Std.Symm RE)
    (hV : LocallyVertexBounded G RV qV) (hE : LocallyBounded G RE qE)
    (hfree : ¬ JointCleanCopy G RV RE (theta k hk p)) :
    G.edgeFinset.card^(2*k) ≤ edgePowerConstant k p qV qE * (Fintype.card V)^(3*k+1) := by
  let n := Fintype.card V
  let B := degreeCoefficient k p qV qE
  let r := Nat.nthRoot (2*k) (n^(k+1))
  have hbound : G.edgeFinset.card ≤ B*(r+1)*n := by
    simpa only [degreeThreshold, B, r, n] using
      edges_le_threshold G RV RE k hk p hp qV qE hsymV hsymE hV hE hfree
  by_cases hn : n = 0
  · have he : G.edgeFinset.card = 0 := by simpa [hn] using hbound
    simp [he, hn, show 2*k ≠ 0 by omega]
  · have hnpos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hMpos : 1 ≤ n^(k+1) := Nat.pow_pos (by omega : 0 < n)
    have hr : 1 ≤ r := by
      apply (Nat.le_nthRoot_iff (show 2*k ≠ 0 by omega)).mpr
      simpa [r] using hMpos
    have he : G.edgeFinset.card ≤ (2*B)*r*n := by
      calc
        _ ≤ B*(r+1)*n := hbound
        _ ≤ B*(2*r)*n := Nat.mul_le_mul_right n (Nat.mul_le_mul_left B (by omega))
        _ = (2*B)*r*n := by ring
    have hroot : r^(2*k) ≤ n^(k+1) := Nat.pow_nthRoot_le (.inl (by omega))
    calc
      G.edgeFinset.card^(2*k) ≤ ((2*B)*r*n)^(2*k) := Nat.pow_le_pow_left he (2*k)
      _ = (2*B)^(2*k) * n^(2*k) * r^(2*k) := by simp only [mul_pow]; ring
      _ ≤ (2*B)^(2*k) * n^(2*k) * n^(k+1) := Nat.mul_le_mul_left _ hroot
      _ = edgePowerConstant k p qV qE * n^(3*k+1) := by
        dsimp only [edgePowerConstant, B]
        rw [mul_assoc, ← pow_add]
        congr 2 <;> omega

/-- Conversion of the integral exponent to its simple real form. -/
theorem improved_exponent (k : ℕ) (hk : 2 ≤ k) :
    (((3*k+1 : ℕ) : ℝ) / (2*k : ℕ)) = (3 : ℝ)/2 + 1/(2*(k : ℝ)) := by
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  push_cast
  field_simp
  <;> ring

/-- Explicit real-power bound for all finite hosts and locally bounded
symmetric vertex/edge conflict relations. -/
theorem edges_le_rpow (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 2 ≤ p)
    (qV qE : ℕ) (hsymV : Std.Symm RV) (hsymE : Std.Symm RE)
    (hV : LocallyVertexBounded G RV qV) (hE : LocallyBounded G RE qE)
    (hfree : ¬ JointCleanCopy G RV RE (theta k hk p)) :
    (G.edgeFinset.card : ℝ) ≤ (edgePowerConstant k p qV qE : ℕ) *
      (Fintype.card V : ℝ)^((3 : ℝ)/2 + 1/(2*(k : ℝ))) := by
  have h := E571CompleteBipartiteUpper.le_rpow_of_integral_power_bound
    G.edgeFinset.card (Fintype.card V) (2*k) (3*k+1) (edgePowerConstant k p qV qE)
    (by omega) (edges_power_le G RV RE k hk p hp qV qE hsymV hsymE hV hE hfree)
  simpa only [improved_exponent k hk] using h

end E571ThetaConflictImproved
