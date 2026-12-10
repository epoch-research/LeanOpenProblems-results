import Submission.Proof.Work.BareLow27
import Submission.Proof.Work.BareFinish27

/-! # Routing the actual rank-two witness cuts and their two high-label exits

The root, low labels, terminal strata and all native walls are discharged here. The
only same-scale external input is the safe endpoint estimate on `BareNode27.HighMask`.
The two high masks share only their chart, *not* their incidence witnesses. -/

noncomputable section
namespace Erdos1083.BareSteps27
open BareNode27 BareFmt27 BareFormat8 BareFinish27 FoldedForest PolarForest32 PolarClaims5
open RealRank Finset WitnessCut14.Forest
open scoped Classical
variable {d L b h : ℕ} {ε τ : ℝ} {i : Input d L}

private theorem high_mono {b' : ℕ} {E : Finset (Edge i)} (hb : b ≤ b')
    (p : HighMask d L b i E) : HighMask d L b' i E := by
  obtain ⟨c,X,Y,hX,hY,H⟩ := p
  exact ⟨c,X,Y,hX.mono hb,hY.mono hb,H⟩

private abbrev zeroCoeff (d L b : ℕ) : ℕ :=
  (projFmt (Witness (I d)) b * projFmt (Witness (I d)) b)^Fintype.card (Witness (I d)) * max 2 L

private def limits (d L b : ℕ) (B : Bounds) : Limits where
  M := B.ratio
  strictMax := B.fan
  wallMax := 3
  nextFmt := max (splitFmt (I d) b) (wallFmt b B.degree)
  Rmin := B.Rmin
  frac := 3/4
  frac_pos := by norm_num
  A := zeroCoeff d L b
  A_nonneg := by positivity

private theorem price_pow (i : Input d L) (hε : 0 ≤ ε) :
    ((i.R^(2*d-1):ℕ):ℝ) ≤ price d d i.R ε := by
  simp only [Nat.cast_pow, two_mul]
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr i.R_one) (le_add_of_nonneg_right hε)

private theorem zero_capture {B : Bounds} (s : Node i) (hd : 0 < d) (hb : s.fmt ≤ b)
    (hε : 0 ≤ ε) (hτ : 0 < τ) (h0 : dim s.W = 0) {E : Finset (Edge i)} (hE : E ⊆ s.E) :
    Nonempty (Capture (Fam d L) ε τ (Exit d L h) (limits d L b B) E) := by
  have hc : E.card ≤ zeroCoeff d L b * i.R^(2*d-1) :=
    (card_le_card hE).trans (by simpa only [zeroCoeff,Nat.mul_assoc] using zero_card s hd hb h0)
  have hp : (0:ℝ) ≤ price d d i.R ε := Real.rpow_nonneg (by positivity) _
  have hcost : (E.card:ℝ) ≤ ((zeroCoeff d L b:ℕ):ℝ)*price d d i.R ε :=
    calc (E.card:ℝ) ≤ (zeroCoeff d L b : ℝ) * ((i.R^(2*d-1):ℕ):ℝ) := by exact_mod_cast hc
         _ ≤ _ := mul_le_mul_of_nonneg_left (price_pow i hε) (by positivity)
  refine ⟨{
    ns := 0, strict := Fin.elim0, ns_le := Nat.zero_le _, nw := 0, lower := Fin.elim0,
    nw_le := Nat.zero_le _, eligible := fun k => k.elim0, routed := fun k => k.elim0, cover := ?_, packing := ?_ }⟩
  · simpa only [limits,Finset.univ_eq_empty,Finset.sum_empty,add_zero] using
      ((show (3/4:ℝ)*E.card ≤ E.card by linarith only [Nat.cast_nonneg (α := ℝ) E.card]).trans hcost)
  · simpa only [limits, Finset.univ_eq_empty, Finset.sum_empty] using
      mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 3/4 by norm_num) hτ.le) hp

private theorem live_capture {B : Bounds} {s : Node i} (o : BareLow27.Output s b ε ((3/4)*τ) B)
    (hd : 2 ≤ d) (hk : s.rank ≤ h) {E : Finset (Edge i)} (hE : E ⊆ s.E) :
    Nonempty (Capture (Fam d L) ε τ (Exit d L h) (limits d L b B) E) := by
  let q := limits d L b B
  let lower : Fin 3 → Finset (Edge i) := ![s.redHigh,s.blueHigh,o.lower.E]
  have hc : E.card ≤ s.redHigh.card + s.blueHigh.card + s.lowLow.card := by
    have sub : E ⊆ (s.redHigh ∪ s.blueHigh) ∪ s.lowLow := by
      intro e he
      simpa only [mem_union, or_assoc] using s.decomposition (hE he)
    exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  have hb := s.high_masks hd o.fmt_le
  refine ⟨{
    ns := o.packet.ns, strict := o.packet.strict, ns_le := o.packet.bound,
    nw := 3, lower := lower, nw_le := le_rfl, eligible := ?_, routed := ?_, cover := ?_, packing := o.pack }⟩
  · intro k
    fin_cases k
    · exact (filter_subset ..).trans s.eligible
    · exact (filter_subset ..).trans s.eligible
    · exact o.lower.eligible
  · intro k
    fin_cases k
    · exact ⟨none,high_mono (le_max_left ..) hb.1⟩
    · exact ⟨none,high_mono (le_max_left ..) hb.2⟩
    · exact ⟨some ⟨o.lower.rank,o.lower_rank.trans_le hk⟩,o.lower,le_rfl,le_max_right ..,fun _ hz => hz⟩
  · change (3/4:ℝ)*E.card ≤ (zeroCoeff d L b:ℝ)*price d d i.R ε + _ + _
    rw [Fin.sum_univ_three]; simp only [lower, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    change (3/4:ℝ)*E.card ≤ (zeroCoeff d L b:ℝ)*price d d i.R ε +
      (∑ k, ((o.packet.strict k).E.card:ℝ)) + (s.redHigh.card + s.blueHigh.card + (o.lower.E.card:ℝ))
    have hh : (E.card:ℝ) ≤ s.redHigh.card + s.blueHigh.card + s.lowLow.card := by exact_mod_cast hc
    have hcost : (0:ℝ) ≤ (zeroCoeff d L b:ℝ)*price d d i.R ε :=
      mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by positivity) _)
    linarith only [hh, o.cover, hcost, Nat.cast_nonneg (α := ℝ) s.redHigh.card,
      Nat.cast_nonneg (α := ℝ) s.blueHigh.card]

/-- No high-label estimate is needed to *construct* this rank-decreasing captured cut. -/
theorem steps (d L : ℕ) (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) : WSteps d L ε := by
  intro h b τ hτ
  obtain ⟨B,_,run⟩ := BareLow27.uniform (by omega : 0 < d) b hε (by positivity : 0 < (3/4:ℝ)*τ)
  refine ⟨limits d L b B,?_⟩
  rintro i hR E _ ⟨s,hk,hb,he⟩
  change s.rank ≤ h at hk
  change s.fmt ≤ b at hb
  by_cases h0 : dim s.W = 0
  · exact zero_capture s (by omega) hb hε.le hτ h0 he
  · obtain ⟨o⟩ := run i s hb hR (by omega)
    exact live_capture o hd hk he

/-- The split bare branch, conditional only on the external endpoint cut and the
strict-leaf bill. All initial atlas, relative trace, and native polynomial cuts are actual. -/
theorem split_of_high (hd : 2 ≤ d) (hε : 0 < ε) (high : Affordable (Fam d L) ε (HighMask d L))
    (bill : DirtyBill (Fam d L) ε) : SplitClaim RealCanon d 0 0 L ε :=
  split_of_witness hd hε high bill (steps d L hd hε)

end Erdos1083.BareSteps27
