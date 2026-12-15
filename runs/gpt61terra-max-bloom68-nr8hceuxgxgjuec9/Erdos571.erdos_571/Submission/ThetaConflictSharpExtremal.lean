import Submission.ThetaConflictSharpUpper
import Submission.DiameterTwoConflictExtremal

/-!
# Actual locally robust theta extremal numbers

The sharp all-host bound is packaged for the genuine finite extremal
maxima over all symmetric locally bounded vertex/edge conflict relations.
In particular it proves the edge-conflict input required for rooted-path
theta constructions, without globally bounded color classes.
-/

open Finset SimpleGraph Filter Asymptotics
open scoped Classical

namespace E571ThetaConflictSharp

open E571EdgeConflict E571VertexEdgeConflict E571ThetaFamily E571DiameterTwoConflict

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (RE : Sym2 V → Sym2 V → Prop)

/-- Edge-clean embedding with the direct `p`-branch coefficient when
`p ≥ 2`. -/
theorem edge_theta_of_edges_gt_two_branches (k : ℕ) (hk : 2 ≤ k)
    (p : ℕ) (hp : 2 ≤ p) (qE : ℕ) (hsymE : Std.Symm RE)
    (hE : LocallyBounded G RE qE)
    (hdense : (edgeConstant k p 0 qE : ℕ) *
      (Fintype.card V : ℝ)^(1+1/(k : ℝ)) < (G.edgeFinset.card : ℝ)) :
    CleanCopy (theta k hk p) G RE := by
  by_contra hfree
  exact (not_lt_of_ge (edge_only_edges_le_rpow_two_branches G RE k hk p hp qE
    hsymE hE hfree)) hdense

/-- Finite-labelled direct-coefficient embedding for edge conflicts. -/
theorem edge_thetaFin_of_edges_gt_two_branches (k : ℕ) (hk : 2 ≤ k)
    (p : ℕ) (hp : 2 ≤ p) (qE : ℕ) (hsymE : Std.Symm RE)
    (hE : LocallyBounded G RE qE)
    (hdense : (edgeConstant k p 0 qE : ℕ) *
      (Fintype.card V : ℝ)^(1+1/(k : ℝ)) < (G.edgeFinset.card : ℝ)) :
    CleanCopy (thetaFin k hk p) G RE := by
  exact cleanCopy_of_copy (thetaFinIso k hk p).symm.toCopy
    (edge_theta_of_edges_gt_two_branches G RE k hk p hp qE hsymE hE hdense)

/-- Explicit sharp edge-only density-to-embedding theorem. -/
theorem edge_theta_of_edges_gt (k : ℕ) (hk : 2 ≤ k) (p qE : ℕ)
    (hsymE : Std.Symm RE) (hE : LocallyBounded G RE qE)
    (hdense : (edgeConstant k (p+2) 0 qE : ℕ) *
      (Fintype.card V : ℝ)^(1+1/(k : ℝ)) < (G.edgeFinset.card : ℝ)) :
    CleanCopy (theta k hk p) G RE := by
  by_contra hfree
  exact (not_lt_of_ge (edge_only_edges_le_rpow G RE k hk p qE hsymE hE hfree)) hdense

/-- Integral-power density-to-embedding theorem for edge conflicts. -/
theorem edge_theta_of_edges_power_gt (k : ℕ) (hk : 2 ≤ k) (p qE : ℕ)
    (hsymE : Std.Symm RE) (hE : LocallyBounded G RE qE)
    (hdense : edgePowerConstant k (p+2) 0 qE * (Fintype.card V)^(k+1) <
      G.edgeFinset.card^k) : CleanCopy (theta k hk p) G RE := by
  by_contra hfree
  exact (not_lt_of_ge (edge_only_edges_power_le G RE k hk p qE hsymE hE hfree)) hdense

/-- The same edge-clean density conclusion for the finite-labelled theta
used by the extremal-number definitions. -/
theorem edge_thetaFin_of_edges_gt (k : ℕ) (hk : 2 ≤ k) (p qE : ℕ)
    (hsymE : Std.Symm RE) (hE : LocallyBounded G RE qE)
    (hdense : (edgeConstant k (p+2) 0 qE : ℕ) *
      (Fintype.card V : ℝ)^(1+1/(k : ℝ)) < (G.edgeFinset.card : ℝ)) :
    CleanCopy (thetaFin k hk p) G RE := by
  exact cleanCopy_of_copy (thetaFinIso k hk p).symm.toCopy
    (edge_theta_of_edges_gt G RE k hk p qE hsymE hE hdense)

/-- The finite-labelled form for simultaneous local vertex/edge conflicts. -/
theorem joint_thetaFin_of_edges_gt (RV : V → V → Prop) (k : ℕ) (hk : 2 ≤ k)
    (p qV qE : ℕ) (hsymV : Std.Symm RV) (hsymE : Std.Symm RE)
    (hV : LocallyVertexBounded G RV qV) (hE : LocallyBounded G RE qE)
    (hdense : (edgeConstant k (p+2) qV qE : ℕ) *
      (Fintype.card V : ℝ)^(1+1/(k : ℝ)) < (G.edgeFinset.card : ℝ)) :
    JointCleanCopy G RV RE (thetaFin k hk p) := by
  exact jointCleanCopy_of_copy G RV RE (thetaFinIso k hk p).symm.toCopy
    (joint_theta_of_edges_gt G RV RE k hk p qV qE hsymV hsymE hV hE hdense)

/-- Integral bound on the actual simultaneous conflict-robust extremal
maximum, with no almost-regularity hypothesis on the host. -/
theorem jointExtremal_power_le (k : ℕ) (hk : 2 ≤ k) (p qV qE n : ℕ) :
    (jointExtremal (thetaFin k hk p) qV qE n)^k ≤
      edgePowerConstant k (p+2) qV qE * n^(k+1) := by
  classical
  let S := jointAdmissible (thetaFin k hk p) qV qE n
  by_cases hs : S.Nonempty
  · obtain ⟨G,hG,hmax⟩ := Finset.exists_mem_eq_sup S hs (fun G => G.edgeFinset.card)
    obtain ⟨RV,RE,hsymV,hsymE,hV,hE,hfree⟩ := (Finset.mem_filter.mp hG).2
    have hfree' : ¬ JointCleanCopy G RV RE (theta k hk p) := by
      intro hcopy
      exact hfree (jointCleanCopy_of_copy G RV RE (thetaFinIso k hk p).symm.toCopy hcopy)
    have h := edges_power_le_all_p G RV RE k hk p qV qE hsymV hsymE hV hE hfree'
    change (S.sup (fun H => H.edgeFinset.card))^k ≤ _
    rw [hmax]
    simpa only [Fintype.card_fin] using h
  · have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    change (S.sup (fun H => H.edgeFinset.card))^k ≤ _
    simp [hempty, show k ≠ 0 by omega]

/-- Pointwise real-power upper bound on the actual joint robust maximum. -/
theorem jointExtremal_le_rpow (k : ℕ) (hk : 2 ≤ k) (p qV qE n : ℕ) :
    (jointExtremal (thetaFin k hk p) qV qE n : ℝ) ≤
      (edgeConstant k (p+2) qV qE : ℕ) * (n : ℝ)^(1+1/(k : ℝ)) := by
  have hpow := jointExtremal_power_le k hk p qV qE n
  rw [edgePowerConstant_eq_pow] at hpow
  have h := le_rpow_of_perfect_power_bound (jointExtremal (thetaFin k hk p) qV qE n)
    n k (k+1) (edgeConstant k (p+2) qV qE) (by omega) hpow
  simpa only [E571ThetaFamily.integral_exponent k hk] using h

/-- Integral bound on the actual edge-only robust maximum. -/
theorem edgeExtremal_power_le (k : ℕ) (hk : 2 ≤ k) (p qE n : ℕ) :
    (edgeExtremal (thetaFin k hk p) qE n)^k ≤
      edgePowerConstant k (p+2) 0 qE * n^(k+1) := by
  exact (Nat.pow_le_pow_left
    (edgeExtremal_le_jointExtremal (thetaFin k hk p) 0 qE n) k).trans
      (jointExtremal_power_le k hk p 0 qE n)

/-- Pointwise real-power bound on the actual edge-only robust maximum. -/
theorem edgeExtremal_le_rpow (k : ℕ) (hk : 2 ≤ k) (p qE n : ℕ) :
    (edgeExtremal (thetaFin k hk p) qE n : ℝ) ≤
      (edgeConstant k (p+2) 0 qE : ℕ) * (n : ℝ)^(1+1/(k : ℝ)) := by
  have hdom : (edgeExtremal (thetaFin k hk p) qE n : ℝ) ≤
      (jointExtremal (thetaFin k hk p) 0 qE n : ℝ) := by
    exact_mod_cast edgeExtremal_le_jointExtremal (thetaFin k hk p) 0 qE n
  exact hdom.trans (jointExtremal_le_rpow k hk p 0 qE n)

/-- For every fixed length, branch count, and local conflict bounds, the
actual joint robust extremal number is `O(n^(1+1/k))`. -/
theorem jointExtremal_isBigO (k : ℕ) (hk : 2 ≤ k) (p qV qE : ℕ) :
    (fun n : ℕ => (jointExtremal (thetaFin k hk p) qV qE n : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^(1+1/(k : ℝ))) := by
  apply Asymptotics.IsBigO.of_bound (edgeConstant k (p+2) qV qE)
  filter_upwards [] with n
  have h := jointExtremal_le_rpow k hk p qV qE n
  have hn : (0 : ℝ) ≤ (n : ℝ)^(1+1/(k : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hj : (0 : ℝ) ≤ (jointExtremal (thetaFin k hk p) qV qE n : ℝ) := Nat.cast_nonneg _
  simpa only [Real.norm_eq_abs, abs_of_nonneg hj, abs_of_nonneg hn] using h

/-- For every fixed length, branch count, and local edge-conflict bound,
the actual edge robust extremal number is `O(n^(1+1/k))`. -/
theorem edgeExtremal_isBigO (k : ℕ) (hk : 2 ≤ k) (p qE : ℕ) :
    (fun n : ℕ => (edgeExtremal (thetaFin k hk p) qE n : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^(1+1/(k : ℝ))) := by
  have hdom : (fun n : ℕ => (edgeExtremal (thetaFin k hk p) qE n : ℝ)) =O[atTop]
      (fun n : ℕ => (jointExtremal (thetaFin k hk p) 0 qE n : ℝ)) := by
    apply Asymptotics.isBigO_of_le
    intro n
    have h : (edgeExtremal (thetaFin k hk p) qE n : ℝ) ≤
        (jointExtremal (thetaFin k hk p) 0 qE n : ℝ) := by
      exact_mod_cast edgeExtremal_le_jointExtremal (thetaFin k hk p) 0 qE n
    simpa [Real.norm_eq_abs] using h
  exact hdom.trans (jointExtremal_isBigO k hk p 0 qE)

end E571ThetaConflictSharp
