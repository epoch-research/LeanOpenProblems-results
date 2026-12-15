import Submission.ThetaConflictImprovedUpper
import Submission.ThetaFamilyPath

/-!
# Improved locally robust theta extremal numbers

This module packages the all-host moment bound as actual extremal maxima
for simultaneous vertex/edge conflicts and for edge conflicts alone.  It
handles every branch count, using containment in a `(p+2)`-branch theta
when necessary.  No globally bounded conflict coloring is assumed.
-/

open Finset SimpleGraph Filter Asymptotics
open scoped Classical

namespace E571ThetaConflictImproved

open E571EdgeConflict E571VertexEdgeConflict E571ThetaFamily E571DiameterTwoConflict

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (RV : V → V → Prop) (RE : Sym2 V → Sym2 V → Prop)

/-- The polynomial bound for every branch count, including `p=0,1`. -/
theorem edges_power_le_all_p (k : ℕ) (hk : 2 ≤ k) (p qV qE : ℕ)
    (hsymV : Std.Symm RV) (hsymE : Std.Symm RE)
    (hV : LocallyVertexBounded G RV qV) (hE : LocallyBounded G RE qE)
    (hfree : ¬ JointCleanCopy G RV RE (theta k hk p)) :
    G.edgeFinset.card^(2*k) ≤ edgePowerConstant k (p+2) qV qE * (Fintype.card V)^(3*k+1) := by
  have hfree' : ¬ JointCleanCopy G RV RE (theta k hk (p+2)) := by
    intro hcopy
    obtain ⟨i⟩ := theta_contained k hk (show p ≤ p+2 by omega)
    exact hfree (jointCleanCopy_of_copy G RV RE i hcopy)
  exact edges_power_le G RV RE k hk (p+2) (by omega) qV qE hsymV hsymE hV hE hfree'

/-- The corresponding all-orders real-power bound for every branch count. -/
theorem edges_le_rpow_all_p (k : ℕ) (hk : 2 ≤ k) (p qV qE : ℕ)
    (hsymV : Std.Symm RV) (hsymE : Std.Symm RE)
    (hV : LocallyVertexBounded G RV qV) (hE : LocallyBounded G RE qE)
    (hfree : ¬ JointCleanCopy G RV RE (theta k hk p)) :
    (G.edgeFinset.card : ℝ) ≤ (edgePowerConstant k (p+2) qV qE : ℕ) *
      (Fintype.card V : ℝ)^((3 : ℝ)/2 + 1/(2*(k : ℝ))) := by
  have h := E571CompleteBipartiteUpper.le_rpow_of_integral_power_bound
    G.edgeFinset.card (Fintype.card V) (2*k) (3*k+1) (edgePowerConstant k (p+2) qV qE)
    (by omega) (edges_power_le_all_p G RV RE k hk p qV qE hsymV hsymE hV hE hfree)
  simpa only [improved_exponent k hk] using h

/-- Density-to-embedding form of the improved bound. -/
theorem joint_theta_of_edges_gt (k : ℕ) (hk : 2 ≤ k) (p qV qE : ℕ)
    (hsymV : Std.Symm RV) (hsymE : Std.Symm RE)
    (hV : LocallyVertexBounded G RV qV) (hE : LocallyBounded G RE qE)
    (hdense : (edgePowerConstant k (p+2) qV qE : ℕ) *
      (Fintype.card V : ℝ)^((3 : ℝ)/2 + 1/(2*(k : ℝ))) < (G.edgeFinset.card : ℝ)) :
    JointCleanCopy G RV RE (theta k hk p) := by
  by_contra hfree
  exact (not_lt_of_ge (edges_le_rpow_all_p G RV RE k hk p qV qE hsymV hsymE hV hE hfree)) hdense

/-- Edge-only version for the genuinely local physical-edge relation. -/
theorem edge_only_edges_le_rpow (k : ℕ) (hk : 2 ≤ k) (p qE : ℕ)
    (hsymE : Std.Symm RE) (hE : LocallyBounded G RE qE)
    (hfree : ¬ CleanCopy (theta k hk p) G RE) :
    (G.edgeFinset.card : ℝ) ≤ (edgePowerConstant k (p+2) 0 qE : ℕ) *
      (Fintype.card V : ℝ)^((3 : ℝ)/2 + 1/(2*(k : ℝ))) := by
  let R0 : V → V → Prop := fun _ _ => False
  have hs0 : Std.Symm R0 := ⟨fun _ _ h => h.elim⟩
  have h0 : LocallyVertexBounded G R0 0 := by
    intro z v
    simp [R0]
  have hfree0 : ¬ JointCleanCopy G R0 RE (theta k hk p) := by
    rintro ⟨f,_,he⟩
    exact hfree ⟨f,he⟩
  exact edges_le_rpow_all_p G R0 RE k hk p 0 qE hs0 hsymE h0 hE hfree0

/-- Integral bound on the actual joint-conflict extremal maximum. -/
theorem jointExtremal_power_le (k : ℕ) (hk : 2 ≤ k) (p qV qE n : ℕ) :
    (jointExtremal (thetaFin k hk p) qV qE n)^(2*k) ≤
      edgePowerConstant k (p+2) qV qE * n^(3*k+1) := by
  classical
  let S := jointAdmissible (thetaFin k hk p) qV qE n
  by_cases hs : S.Nonempty
  · obtain ⟨G,hG,hmax⟩ := Finset.exists_mem_eq_sup S hs (fun G => G.edgeFinset.card)
    obtain ⟨RV,RE,hsymV,hsymE,hV,hE,hfree⟩ := (Finset.mem_filter.mp hG).2
    have hfree' : ¬ JointCleanCopy G RV RE (theta k hk p) := by
      intro hcopy
      exact hfree (jointCleanCopy_of_copy G RV RE (thetaFinIso k hk p).symm.toCopy hcopy)
    have h := edges_power_le_all_p G RV RE k hk p qV qE hsymV hsymE hV hE hfree'
    change (S.sup (fun H => H.edgeFinset.card))^(2*k) ≤ _
    rw [hmax]
    simpa only [Fintype.card_fin] using h
  · have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    change (S.sup (fun H => H.edgeFinset.card))^(2*k) ≤ _
    simp [hempty, show 2*k ≠ 0 by omega]

/-- All-orders bound on the actual simultaneous vertex/edge extremal
number. -/
theorem jointExtremal_le_rpow (k : ℕ) (hk : 2 ≤ k) (p qV qE n : ℕ) :
    (jointExtremal (thetaFin k hk p) qV qE n : ℝ) ≤
      (edgePowerConstant k (p+2) qV qE : ℕ) *
        (n : ℝ)^((3 : ℝ)/2 + 1/(2*(k : ℝ))) := by
  have h := E571CompleteBipartiteUpper.le_rpow_of_integral_power_bound
    (jointExtremal (thetaFin k hk p) qV qE n) n (2*k) (3*k+1)
    (edgePowerConstant k (p+2) qV qE) (by omega) (jointExtremal_power_le k hk p qV qE n)
  simpa only [improved_exponent k hk] using h

/-- Uniformly for all fixed parameters, the actual simultaneous robust
extremal number has exponent `3/2+1/(2k)`. -/
theorem jointExtremal_isBigO (k : ℕ) (hk : 2 ≤ k) (p qV qE : ℕ) :
    (fun n : ℕ => (jointExtremal (thetaFin k hk p) qV qE n : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^((3 : ℝ)/2 + 1/(2*(k : ℝ)))) := by
  apply Asymptotics.IsBigO.of_bound (edgePowerConstant k (p+2) qV qE)
  filter_upwards [] with n
  have h := jointExtremal_le_rpow k hk p qV qE n
  have hn : (0 : ℝ) ≤ (n : ℝ)^((3 : ℝ)/2 + 1/(2*(k : ℝ))) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hj : (0 : ℝ) ≤ (jointExtremal (thetaFin k hk p) qV qE n : ℝ) := Nat.cast_nonneg _
  simpa only [Real.norm_eq_abs, abs_of_nonneg hj, abs_of_nonneg hn] using h

/-- The edge-conflict-only robust maximum satisfies the same improved
all-length exponent. -/
theorem edgeExtremal_isBigO (k : ℕ) (hk : 2 ≤ k) (p qE : ℕ) :
    (fun n : ℕ => (edgeExtremal (thetaFin k hk p) qE n : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^((3 : ℝ)/2 + 1/(2*(k : ℝ)))) := by
  have hdom : (fun n : ℕ => (edgeExtremal (thetaFin k hk p) qE n : ℝ)) =O[atTop]
      (fun n : ℕ => (jointExtremal (thetaFin k hk p) 0 qE n : ℝ)) := by
    apply Asymptotics.isBigO_of_le
    intro n
    have h : (edgeExtremal (thetaFin k hk p) qE n : ℝ) ≤
        (jointExtremal (thetaFin k hk p) 0 qE n : ℝ) := by
      exact_mod_cast edgeExtremal_le_jointExtremal (thetaFin k hk p) 0 qE n
    simpa [Real.norm_eq_abs] using h
  exact hdom.trans (jointExtremal_isBigO k hk p 0 qE)

/-- The improved all-host exponent is strictly smaller than two. -/
theorem exponent_lt_two (k : ℕ) (hk : 2 ≤ k) :
    (3 : ℝ)/2 + 1/(2*(k : ℝ)) < 2 := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpos : (0 : ℝ) < 2*(k : ℝ) := by positivity
  have hfrac : (1 : ℝ)/(2*(k : ℝ)) ≤ 1/4 := by
    apply (div_le_iff₀ hpos).mpr
    nlinarith
  linarith

end E571ThetaConflictImproved
