import Submission.Proof.Work.BareNode27
import Submission.Proof.Work3.FoldedForest

/-! # From one-step witness cuts to the bare split claim

All masks count original ordinary flags. A cut can send different members of its exit
list to the independently priced high mask or to witness nodes of smaller rank. The
initial cover is the chart cover of `BareNode27.roots`, including its direct charge.
-/

noncomputable section
namespace Erdos1083.BareFinish27
open BareNode27 FoldedForest PolarForest32 PolarClaims5

/-- A submask of one actual witness node of rank at most `h`, at the allowed format. -/
abbrev WMask {d L : ℕ} (h : ℕ) : Mask (Fam d L) := forestMask (strata d L) h

/-- `none` leaves the witness forest; `some j` stays on the same parent at rank ≤ `j`. -/
abbrev Exit (d L h : ℕ) : Mask (Fam d L) :=
  anyOf fun tag : Option (Fin h) => match tag with
    | none   => HighMask d L
    | some j => WMask (d := d) (L := L) j.val

/-- The one-step geometry. `Captures` chooses limits before seeing the input, and
returns actual strict leaves and routed parent masks, not an affordability estimate. -/
abbrev WSteps (d L : ℕ) (ε : ℝ) : Prop :=
  ∀ h : ℕ, Captures (Fam d L) ε (WMask (d := d) (L := L) h) (Exit d L h)

/-- Fold the native rank. There is no separate base-case bill: `Fin 0` has no tags. -/
theorem affordable_witness {d L : ℕ} {ε : ℝ}
    (costHigh : Affordable (Fam d L) ε (HighMask d L))
    (bill : DirtyBill (Fam d L) ε) (cut : WSteps d L ε) (h : ℕ) :
    Affordable (Fam d L) ε (WMask h) := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    refine assemble (cut h) (Affordable.anyOf ?_) bill
    intro tag
    cases tag with
    | none => exact costHigh
    | some j => exact ih j.val j.isLt

/-- A uniform f480 chart cover transfers affordability to the full mask. Request a
node tolerance *after* learning the root fanout `B`, so its total coefficient is at
most `η`, even for overlapping charts. This uses neither a cut nor a dirty bill. -/
theorem affordable_full_of_roots {a b : ℕ} {F : Family a b} {ε : ℝ} (G : Strata F)
    (roots : Roots G ε) (paid : ∀ h, Affordable F ε (forestMask G h)) :
    Affordable F ε (full F) := by
  obtain ⟨t,h,fmt,B,hB,root⟩ := root_of_charts G roots
  obtain ⟨A,R₀,hA,cover⟩ := root t le_rfl
  intro _ η hη
  let δ := η / (B + 1)
  have hpos : 0 < B + 1 := by linarith
  have hδ : 0 < δ := div_pos hη hpos
  have budget : B * δ ≤ η := calc
    B * δ ≤ (B + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
    _ = η := (mul_comm _ _).trans (div_mul_cancel₀ η hpos.ne')
  obtain ⟨C,R,hC,node⟩ := paid h fmt δ hδ
  refine ⟨A+B*C, max ⌈R₀⌉₊ R, by positivity, ?_⟩
  intro i hi E _ hE K hK ih
  change E = F.flags i at hE
  subst E
  have hr : R₀ ≤ (F.R i : ℝ) :=
    (Nat.le_ceil R₀).trans (Nat.cast_le.mpr ((le_max_left ..).trans hi))
  have H := cover i hr (C+δ*K) (by positivity) (by
    rintro ⟨j,s⟩ live hh hf
    change j = i at live
    subst j
    exact node i ((le_max_right ..).trans hi) (G.edges s) (G.eligible s)
      ⟨s,hh,hf,fun _ he => he⟩ K hK ih)
  change ((F.flags i).card : ℝ) ≤ (A+B*(C+δ*K)) * price a b (F.R i) ε at H
  apply H.trans
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  linarith only [mul_le_mul_of_nonneg_right budget hK]

/-- Close the scale recurrence on all ordinary flags of the original good split input. -/
theorem split_of_witness {d L : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε)
    (costHigh : Affordable (Fam d L) ε (HighMask d L))
    (bill : DirtyBill (Fam d L) ε) (cut : WSteps d L ε) :
    SplitClaim RealCanon d 0 0 L ε := by
  have roots := BareNode27.roots d L (by omega) hε.le
  obtain ⟨C,hC,bound⟩ := claim_of_affordable <|
    affordable_full_of_roots (strata d L) roots (affordable_witness costHigh bill cut)
  refine ⟨C,hC,?_⟩
  intro V add mod fd Q hdim hpos hneg R hR X Y hX hY
  let A : Ambient := { V := V, Q := Q }
  exact bound (⟨A, hdim, hpos, hneg, R, hR, X, Y, hX, hY⟩ : Input d L)

end Erdos1083.BareFinish27
