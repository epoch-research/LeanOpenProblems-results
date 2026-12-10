import Submission.LatticeUnary24
import Submission.LatticeCells24
import Submission.LatticeTruncate24
import Submission.LatticeBinCut24

/-! Arithmetic cuts directly on the lattice. In addition to not requiring a same-bin
second moment, we do not assume any independence or an exact pair moment on a phase lift. -/
noncomputable section
namespace E101DirectCut24
open Set Filter MeasureTheory Erdos101.Ordinary29 E101MaskedCut24 E101CrossUI24 E101LatticeBinCut24
open E101LatticeCells24 (cell stencils)
open scoped Topology ENNReal
variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] [AddAction Site X] [ErgodicVAdd Site X μ]
  (O : OrdinaryModel lattice μ) {P Q : X → ℕ → Prop}

/-- The numerical cut on the original names, with no appeal to a pair-law solver.
Gap and co-occurrence are needed only on this sample space, not across different samples. -/
theorem cut_of_gap (mP : ∀ i, MeasurableSet {x | P x i}) (mQ : ∀ i, MeasurableSet {x | Q x i})
    (cP : Cov O P) (cQ : Cov O Q) {δ : ℝ} (hδ : 0<δ)
    (gap : ∀ x i, i ∈ O.layout.line x → P x i → ∀ j, j ∈ O.layout.line x → Q x j →
      δ ≤ O.layout.m x j - O.layout.m x i)
    (hc : ∃ᵐ x ∂μ, Cooccur O P Q x) : Cut μ O.layout P Q := by
  obtain ⟨a,_,limA,hap⟩ := E101LatticeUnary24.unary_rate O mP cP
  obtain ⟨b,_,limB,hbp⟩ := E101LatticeUnary24.unary_rate O mQ cQ
  have ha := hap (hc.mono fun _ h => h.1); have hb := hbp (hc.mono fun _ h => h.2)
  obtain ⟨mV,C,D,T,U,hC,hD,hT,hU,hlo,hhi⟩ := stencils O mP mQ cP cQ hδ gap
  have mA := cnt_meas O.layout mP; have mB := cnt_meas O.layout mQ
  have iV := E101Truncate24.cell_integrable O.preserving mV hC T hT hlo mA mB limA limB
  let c := min a b / 2
  let Λ := max a b + 1
  have hpos : 0<c := half_pos (lt_min ha hb)
  have h₁ := half_lt_self (lt_min ha hb)
  have hu : a < Λ := lt_of_le_of_lt (le_max_left ..) (lt_add_one _)
  have hv : b < Λ := lt_of_le_of_lt (le_max_right ..) (lt_add_one _)
  refine ⟨c,Λ,hpos,ha.trans hu,?_,?_⟩
  · have h := eventual_good c Λ (h₁.trans_le (min_le_left ..)) (h₁.trans_le (min_le_right ..)) hu hv hpos.le limA limB
    exact rare_measures (fun n => (measurableSet_good mA mB c Λ n).compl)
      (h.mono fun x hx => hx.mono fun _ hn => not_not_intro hn)
  · exact fun E _ hE => E101Truncate24.rare_cost O.preserving mV hD U hU hhi mA mB iV
      (tendsto_atTop_mono (fun n => show n≤2*n+2 by omega) tendsto_id) hE

/-- No preassigned transverse bins: thin the two input masks by fixed rational half-bins
while retaining true joint presence. Only the numerical estimates needed for the cut are claimed. -/
theorem select_cut (mP : ∀ i, MeasurableSet {x | P x i}) (mQ : ∀ i, MeasurableSet {x | Q x i})
    (cP : Cov O P) (cQ : Cov O Q)
    (h : ∃ᵐ x ∂μ, ∃ i ∈ O.layout.line x, P x i ∧
      ∃ j ∈ O.layout.line x, Q x j ∧ O.layout.m x i < O.layout.m x j) :
    ∃ q r : ℚ, q < r ∧ (∃ᵐ x ∂μ, Cooccur O (lowerMask O P q) (upperMask O Q r) x) ∧
      Cut μ O.layout (lowerMask O P q) (upperMask O Q r) := by
  obtain ⟨q,r,hqr,hco⟩ := exists_bins O h
  refine ⟨q,r,hqr,hco,cut_of_gap O (lower_meas O mP q) (upper_meas O mQ r) (cov_lower O cP q)
    (cov_upper O cQ r) (sub_pos.mpr (Rat.cast_lt.mpr hqr)) ?_ hco⟩
  exact fun _ _ _ hp _ _ hq => sub_le_sub hq.2 hp.2

#print axioms select_cut
end E101DirectCut24
