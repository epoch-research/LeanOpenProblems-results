import Submission.Proof.Focus127Schedule

/-! # ShortGroup handoffs: do not change the supplying group

For an already-selected group there is no additional averaging. For a
single unsplit raw score on `O`, the thresholding step only shrinks `O`;
it does NOT select a new key or replace the score on the original cohort. -/
namespace Erdos970.Research.Focus127
open Finset Group127 Supply126 Surplus127 Packet126 ClassSmooth126 Real Filter
open scoped BigOperators Classical Topology
noncomputable section

/-- Reuse a `Group127.Selected` directly, charging its one factor of `δ`
in owner density. Its signed/unsplit pool on ALL of `O` is preserved. -/
theorem selected_focus (r : ℕ) {A b M α u c v : ℝ} (hb : 0≤b) (hu : 0≤u) (hc : 0≤c) (hv : 0<v)
    (gridGap : 4*A+b<M) (slotGap : b+1<α) (hr : 0<r) (slotsMany : 500*b≤r)
    (targetScale : 100*b+10<M) : ∃ C > (0:ℝ), ∀ᶠ L : ℝ in atTop,
    let δ := L^(-b); let K := ⌊sqrt L⌋₊; let G := ⌈L^(2*b+20)⌉₊; let V := ⌊L^u⌋₊; let S := ⌊L^(M/8)⌋₊
    ∀ (F : Family) (N H P R : ℕ) (g : Key F.r) (O I : Finset ℕ), F.r=r → log N=L → 0<P →
      v*L ≤ log P → log P ≤ L → (H:ℝ) ≤ (L^A)^4 → L^M ≤ (g.Q:ℝ) → (g.Q:ℝ) ≤ L^(2*M) →
      (∀ i, L^α ≤ (g.S i:ℝ) ∧ 2*(g.S i:ℝ) ≤ L^u) →
      (∀ p ∈ I, p.Prime ∧ F.cap<p ∧ P≤p ∧ p<2*P ∧ 2*H<p) →
      (P:ℝ)*exp (-c*scaleLoss L) ≤ O.card → Selected F N (radius N L) 8 H R O δ g I →
      Explains F g I N (radius N L) 8 H P R K G V S δ ((P:ℝ)*exp (-C*scaleLoss L)) := by
  obtain ⟨C,cp,h⟩ := scheduled_focus r hb hu (add_nonneg hc hb) hv gridGap slotGap hr slotsMany targetScale
  refine ⟨C,cp,?_⟩; filter_upwards [h,eventually_ge_atTop (1:ℝ)] with L focus hl
  dsimp only; intro F N H P R g O I rank logN pp pl pu cut low high slots owners dense sel
  apply focus F N H P R g I rank logN pp pl pu cut sel.group low high slots owners sel.absolute
  simpa only [add_zero,Nat.cast_one,zero_mul,exp_zero,one_mul] using
    thin_out (K:=1) hl hb dense sel.count (show ((1:ℕ):ℝ) ≤ exp (0*scaleLoss L) by simp)

/-- ShortGroup's unsigned *unsplit* supply, on a specified key: the
conclusion retains the unsplit inequality on the original cohort as well
as the large subset and its own line. No absolute value was pushed inside
the owner mean to infer cancellation in the other direction. -/
theorem unsplit_focus (r : ℕ) {A b M α u c v : ℝ} (hb : 0≤b) (hu : 0≤u) (hc : 0≤c) (hv : 0<v)
    (gridGap : 4*A+b<M) (slotGap : b+1<α) (hr : 0<r) (slotsMany : 500*b≤r)
    (targetScale : 100*b+10<M) : ∃ C > (0:ℝ), ∀ᶠ L : ℝ in atTop,
    let δ := L^(-b); let K := ⌊sqrt L⌋₊; let G := ⌈L^(2*b+20)⌉₊; let V := ⌊L^u⌋₊; let S := ⌊L^(M/8)⌋₊
    ∀ (F : Family) (N H P R : ℕ) (g : Key F.r) (O : Finset ℕ), F.r=r → log N=L → 0<P →
      v*L ≤ log P → log P ≤ L → (H:ℝ) ≤ (L^A)^4 → g ∈ groups F H → L^M ≤ (g.Q:ℝ) → (g.Q:ℝ) ≤ L^(2*M) →
      (∀ i, L^α ≤ (g.S i:ℝ) ∧ 2*(g.S i:ℝ) ≤ L^u) →
      (∀ p ∈ O, p.Prime ∧ F.cap<p ∧ P≤p ∧ p<2*P ∧ 2*H<p) →
      (P:ℝ)*exp (-c*scaleLoss L) ≤ O.card → 8*δ < 𝔼 p ∈ O, ‖joint F N (radius N L) 8 H p R g‖ →
      ∃ I ⊆ O, δ*O.card ≤ (I.card:ℝ) ∧ (∀ p ∈ I, 6*δ ≤ ‖joint F N (radius N L) 8 H p R g‖) ∧
        Explains F g I N (radius N L) 8 H P R K G V S δ ((P:ℝ)*exp (-C*scaleLoss L)) := by
  obtain ⟨C,cp,h⟩ := scheduled_focus r hb hu (add_nonneg hc hb) hv gridGap slotGap hr slotsMany targetScale
  refine ⟨C,cp,?_⟩; filter_upwards [h,eventually_ge_atTop (1:ℝ)] with L focus hl
  dsimp only; intro F N H P R g O rank logN pp pl pu cut hg low high slots owners dense score
  let δ := L^(-b); let y p := ‖joint F N (radius N L) 8 H p R g‖; let I := O.filter fun p => 6*δ≤y p
  have ne := card_pos.mp (Nat.cast_pos.mp ((mul_pos (Nat.cast_pos.mpr pp) (exp_pos _)).trans_le dense))
  have dt : 0<δ := rpow_pos_of_pos (zero_lt_one.trans_le hl) _
  have count := (many ne y dt (fun p hp => (joint_le ..).trans (qscore_unit F _ _ _ _ _ _ (owners p hp).2.2.2.2 hg)) score).1
  have sub : I ⊆ O := filter_subset ..
  have val (p) (h : p∈I) : 6*δ ≤ y p := (mem_filter.mp h).2
  refine ⟨I,sub,count,val,?_⟩
  apply focus F N H P R g I rank logN pp pl pu cut hg low high slots (fun p hp => owners p (sub hp)) (fun p hp => (val p hp).trans (joint_le ..))
  simpa only [add_zero,Nat.cast_one,zero_mul,exp_zero,one_mul] using
    thin_out (K:=1) hl hb dense count (show ((1:ℕ):ℝ) ≤ exp (0*scaleLoss L) by simp)

end
end Erdos970.Research.Focus127
