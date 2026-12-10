import Submission.Design
import Submission.NearGeomGuarded
import Submission.SigSched

/-! # Near-pair response entropy on the scheduled integer construction -/

noncomputable section
namespace Erdos66.Assembly.Design
open Finset Filter Topology
open Classical in
/-- All possible marked-incidence signatures are covered by the outside key fields
and one finite response table per hidden physical factor. -/
theorem signatures_le_schedule_tables {E r : ℕ → ℕ} {charge : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ}
    (W : Design E r charge) {j e k s t N : ℕ}
    (hs : j-1 ≤ s ∧ s ≤ j) (ht : j-1 ≤ t ∧ t ≤ j) (hN : N ≤ k*W.S.B (j+e))
    (hnear : W.lay.Near s t) :
    ((range N).image (W.lay.signature s t)).card ≤ W.S.outsideSigCost j e k *
      Entropy.Tables (Ico (W.lay.sigLo s t) (W.lay.sigHi s t)) W.fam.R W.fam.L W.fam.K := by
  refine (Geom.Layout.signature_range_card_le hnear N _ fun f _ u _ =>
    GuardedCell.tab_image_card_le_exact W.fam _ _ _ f u).trans (Nat.mul_le_mul_right _ ?_)
  simpa only [Geom.P, Geom.Layout.sigLo, Geom.Layout.sigHi, Geom.Layout.lowEd, Geom.Layout.highEd,
    W.aligned.m_eq, W.aligned.lo_eq, W.aligned.hi_eq, Schedule.Ladder.start,Schedule.Ladder.topEnd,
    Nat.add_sub_cancel,Nat.add_assoc,Nat.reduceAdd] using W.S.near_ends_le_outsideSigCost hs ht hN

variable {E r : ℕ → ℕ} {charge : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ} (W : Design E r charge)
variable (hE : ∀ t, t+1 ≤ E t) (hch : ∀ t K h R : ℕ, (K:ℝ) ≤ charge t K h R 0)

include hch in
private theorem K_paid (f : ℕ) : W.S.K f ≤ f+W.S.A := by
  have h := Schedule.tableBudget_spec (cost := fun t m => charge t (2^W.a t) (W.h t) (Schedule.tierReserve W.a r t) m)
    (t := W.S.k f) (k := W.S.k f) (m := 0) (Nat.le_succ _) (Nat.zero_le _)
  have paid := (hch (W.S.k f) _ _ _).trans h
  have hp := Nat.cast_le.mp paid
  have hm := W.S.money f
  change 2 ^ W.a (W.S.k f) ≤ _
  omega

include hE hch
private theorem table_bound {j s t : ℕ} (hs : j-1 ≤ s ∧ s ≤ j) (ht : j-1 ≤ t ∧ t ≤ j) :
    let I := Ico (W.lay.sigLo s t) (W.lay.sigHi s t)
    Real.log (Entropy.Tables I W.fam.R W.fam.L W.fam.K) / W.S.L j ≤
      10/((j:ℝ)+W.S.A) + 16*Real.log 5/((j:ℝ)+W.S.A)^2 + 320/(W.S.k j:ℝ) := by
  intro I
  have elem {i : ℕ} (hi : i∈I) : W.S.W.b (j-1) ≤ i ∧ i ≤ j := by
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hi
    simp only [Geom.Layout.sigLo,Geom.Layout.sigHi,Geom.Layout.lowEd,Geom.Layout.highEd,
      W.aligned.lo_eq,W.aligned.hi_eq,Schedule.Ladder.start, Schedule.Ladder.topEnd] at hl hu
    have hs' := W.S.W.bottom_mono hs.1; have hb := W.S.W.cut s; omega
  apply W.S.table_entropy_bound I (fun i hi => mem_range.mpr (Nat.lt_succ_of_le (elem hi).2))
    (fun i _ => W.pal_pos i) (fun i _ => W.pal_pow i) _ (fun i hi => (W.K_paid hch i).trans
      (Nat.add_le_add_right (elem hi).2 _))
  intro i hi
  have hki := W.S.W.near_span (d:=0) (j:=j) (t:=j) (by decide) (elem hi).1 (by omega)
  exact (Nat.mul_le_mul_right _ (hki.trans (hE _))).trans (W.entropy_precision _)

open Classical in
/-- Uniform little-o entropy at each pair of adjacent stages in the actual layout.
It applies to every target in `range N`; in particular, it never encodes a cut
through either endpoint's hidden digits. Only the tier label and one copy of `K`
are required in the precision and charge budgets respectively. -/
theorem signature_subexp (e k0 : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ s t N : ℕ, j-1 ≤ s → s ≤ j → j-1 ≤ t → t ≤ j →
    N ≤ k0*W.S.B (j+e) → W.lay.Near s t →
      (((range N).image (W.lay.signature s t)).card : ℝ) ≤ Real.exp (ε*W.S.L j) := by
  have hM : Tendsto (fun j : ℕ => (j:ℝ)+W.S.A) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hK : Tendsto (fun j:ℕ => (W.S.k j:ℝ)) atTop atTop := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp W.S.W.divergent
  have hM₂ : Tendsto (fun j:ℕ => ((j:ℝ)+W.S.A)^2) atTop atTop := (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hM
  let bound (j:ℕ) := 10/((j:ℝ)+W.S.A) + 16*Real.log 5/((j:ℝ)+W.S.A)^2 + 320/(W.S.k j:ℝ)
  have hbound : Tendsto bound atTop (𝓝 0) := by
    simpa only [bound,zero_add] using ((hM.const_div_atTop 10).add (hM₂.const_div_atTop (16*Real.log 5))).add (hK.const_div_atTop 320)
  have hv := (W.S.tendsto_log_outsideSigCost e k0).add hbound
  simp only [zero_add] at hv
  filter_upwards [hv.eventually_lt_const hε] with j hj
  intro s t N hsl hsu htl htu hN hn
  let I := Ico (W.lay.sigLo s t) (W.lay.sigHi s t)
  let T := Entropy.Tables I W.fam.R W.fam.L W.fam.K
  let O := W.S.outsideSigCost j e k0
  have hT : 0 < T := prod_pos fun i _ => Nat.mul_pos (pow_pos (W.fam.hR _) _) (pow_pos (Nat.succ_pos _) _)
  have hO : 0 < O := Nat.mul_pos (W.S.B_pos _) (Nat.succ_pos _)
  have ha := W.signatures_le_schedule_tables ⟨hsl,hsu⟩ ⟨htl,htu⟩ hN hn
  have hlog : Real.log ((O*T:ℕ):ℝ) / W.S.L j < ε := by
    rw [Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr hO.ne') (Nat.cast_ne_zero.mpr hT.ne'),add_div]
    exact lt_of_le_of_lt (add_le_add le_rfl (W.table_bound hE hch ⟨hsl,hsu⟩ ⟨htl,htu⟩)) hj
  exact (Nat.cast_le.mpr ha).trans ((Real.log_le_iff_le_exp (Nat.cast_pos.mpr (Nat.mul_pos hO hT))).1
    ((div_lt_iff₀ (W.S.L_pos j)).1 hlog).le)

end Erdos66.Assembly.Design
