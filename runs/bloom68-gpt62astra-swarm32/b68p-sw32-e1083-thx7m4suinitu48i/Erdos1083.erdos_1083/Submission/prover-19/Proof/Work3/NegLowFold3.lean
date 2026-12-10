import Submission.Proof.Work3.NegLow3
import Submission.Proof.Work.WCutFold14

/-! # Fold the native .neg witness wall beside two ordinary high exits -/

noncomputable section
namespace Erdos1083.NegLow3
open NegInstance3 PolarForest32 PolarClaims5 FoldedForest RealRank RQE ZoneGates WitnessCut14.Forest Finset
open scoped Classical

variable {a b nx ny d d' : ℕ} {F : Family a b} {i : F.ι} {E : Finset (F.Pair i)}
    {ha : 2 ≤ a} {hab : a ≤ b} {ε τ : ℝ}

private def weakenWitness (s : Witness ha hab i nx ny d E) (h : d ≤ d') : Witness ha hab i nx ny d' E :=
  { s with atlas := s.atlas.weaken h, fmtW := fmt_mono s.fmtW h }

private theorem weakenSafe (H : Safe F nx ny d i E) (h : d ≤ d') : Safe F nx ny d' i E := by
  obtain ⟨M,X,Y,hX,hY,cap⟩ := H
  exact ⟨M,X,Y,fmt_mono hX h,fmt_mono hY h,cap⟩

/-- Below the blue cutoff the entire original mask is one external lower occurrence.
No fixed-witness rectangle bound or rank-zero grid is needed in this chart mode. -/
private def oneExit {L : Mask F} (q : Limits) (pay : L q.nextFmt i E) (he : E ⊆ F.flags i)
    (hf : q.frac ≤ 1) (hw : 1 ≤ q.wallMax) (hτ : 0 ≤ τ) : Capture F ε τ L q E where
  ns := 0
  strict := Fin.elim0
  ns_le := Nat.zero_le _
  nw := 1
  lower _ := E
  nw_le := hw
  eligible _ := he
  routed _ := pay
  cover := by
    simp only [Fintype.sum_empty, add_zero, Fin.sum_univ_one]
    have hp : 0 ≤ q.A * price a b (F.R i) ε := mul_nonneg q.A_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    exact (mul_le_of_le_one_left (Nat.cast_nonneg _) hf).trans (le_add_of_nonneg_left hp)
  packing := by
    simp only [Fintype.sum_empty]
    exact mul_nonneg (mul_nonneg q.frac_pos.le hτ) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- One ranked step for the original .neg witness class. All three format bounds and
all packet limits are chosen before the parent, the current wall, and its witnesses.
Only the single witness wall decreases the active count; high endpoints switch to
`Safe` at the unchanged radius (even when both high filters contain the same edge). -/
theorem scene_captures (ha : 2 ≤ a) (hab : a ≤ b) (hε : 0 < ε) (h : ℕ) :
    Captures F ε (SceneMask F ha hab nx ny h)
      (Prior (SceneMask F ha hab nx ny) (Safe F nx ny) h) := by
  intro d τ hτ
  obtain ⟨D,gates⟩ := uniform_gates ha hab nx ny d
  obtain ⟨ds,small⟩ := uniform_small_blue ha hab nx ny d
  obtain ⟨B,cut⟩ := menu ha hab nx ny d hε (mul_pos (by norm_num : 0 < (3/4:ℝ)) hτ)
  let q : Limits := ⟨B.ratio,B.fan,3,max (max (d+1) B.degree) (max (max d D) ds),B.Rmin,
    3/4,by norm_num,0,le_rfl⟩
  have fs : ds ≤ q.nextFmt := (le_max_right ..).trans (le_max_right ..)
  have fg : max d D ≤ q.nextFmt := (le_max_left ..).trans (le_max_right ..)
  have fw : max (d+1) B.degree ≤ q.nextFmt := le_max_left ..
  refine ⟨q,?_⟩
  rintro i hR E he ⟨s,hs⟩
  by_cases hz : b ≤ dim s.W
  · let X := E.filter fun e => highX s e.1
    let Y := E.filter fun e => highY s e.2
    let T := E.filter fun e => ¬highX s e.1 ∧ ¬highY s e.2
    have hx : X ⊆ E := filter_subset ..
    have hy : Y ⊆ E := filter_subset ..
    have ht : T ⊆ E := filter_subset ..
    obtain ⟨dx,dy⟩ := gates F i E s
    have xout := weakenSafe (s.safe_highX dx hx (fun _ h => (mem_filter.mp h).2)) fg
    have yout := weakenSafe (s.safe_highY dy hy (fun _ h => (mem_filter.mp h).2)) fg
    obtain ⟨o⟩ := cut F i E s T ht (ht.trans he) (fun _ h => (mem_filter.mp h).2) hz hR
    have wout : SceneMask F ha hab nx ny (active o.lower.W).card q.nextFmt i o.wallMask :=
      ⟨weakenWitness o.lower fw,le_rfl⟩
    apply Nonempty.intro (o.packet.capture3 q le_rfl le_rfl le_rfl X Y (hx.trans he) (hy.trans he)
      (ht.trans he) (Prior.high xout) (Prior.high yout) (Prior.native (o.drop.trans_le hs) wout) ?_ le_rfl)
    apply retain_of_three (q := q) (hq := le_rfl)
    intro e hE
    by_cases x : highX s e.1
    · exact Or.inl (mem_filter.mpr ⟨hE,x⟩)
    by_cases y : highY s e.2
    · exact Or.inr (Or.inl (mem_filter.mpr ⟨hE,y⟩))
    exact Or.inr (Or.inr (mem_filter.mpr ⟨hE,x,y⟩))
  · exact ⟨oneExit q (Prior.high (weakenSafe (small F i E s (lt_of_not_ge hz)) fs)) he
      (by norm_num [q]) (by norm_num [q]) hτ.le⟩

/-- The f1034 fold instantiated on the actual recuttable witness class, at every
active-count bound. There is no rich-child, new witness, or low-relation premise. -/
theorem scene_affordable (ha : 2 ≤ a) (hab : a ≤ b) (hε : 0 < ε) (bill : DirtyBill F ε)
    (paidSafe : Affordable F ε (Safe F nx ny)) (h : ℕ) :
    Affordable F ε (SceneMask F ha hab nx ny h) :=
  affordable_of_ranked paidSafe bill (scene_captures ha hab hε) h

end Erdos1083.NegLow3
