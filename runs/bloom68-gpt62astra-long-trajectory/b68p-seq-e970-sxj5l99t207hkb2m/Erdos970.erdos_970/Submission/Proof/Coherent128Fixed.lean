import Submission.Proof.Coherent128Charts

/-! # Fixed-representative version of the rich focus

This is the join of the two components of `Focus127.rich_focus`, without
calling `word_lift` inside the join. Thus even the CRT quotient digits (not
merely their prime reductions) use the specified integer. -/
namespace Erdos970.Research.Coherent128
open Real Filter Finset Focus127 Supply126 Surplus127 Group127 LinePack125 ClassSmooth126
open scoped Classical Topology
noncomputable section

theorem rich_focus_at (r : ℕ) {A b M α B c v : ℝ} (hA : 10≤A) (win : 6*A+5<b) (gridGap : 4*A+b<M)
    (hα : 3*A+4≤α) (sepExp : α≤M) (slotGap : b+1<α) (hu : 0≤α*B) (hc : 0≤c) (hv : 0<v)
    (hr : 0<r) (slotsMany : 500*b≤r) (targetScale : 100*b+10<M) : ∃ C > (0:ℝ), ∀ᶠ L : ℝ in atTop,
    let δ := L^(-b); let k := ⌊sqrt L⌋₊; let G := ⌈L^(2*b+20)⌉₊; let V := ⌊L^(α*B)⌋₊; let S := ⌊L^(M/8)⌋₊
    ∀ (F : Family) (N P R : ℕ) (K : ℝ) (O : Finset ℕ) (ρ : (s : ℕ) → ZMod s),
      F.r=r → log N=L → F.X=sqrt ((N:ℝ)/P) → F.W=L^A → F.Z=⌊F.X/L^10⌋₊ → 0<N → 0<P → 0≤K →
      v*L ≤ log P → log P ≤ L → (P:ℝ)*exp (-c*scaleLoss L) ≤ O.card →
      F.Q ⊆ fullBank L M (2*M) → F.S ⊆ fullBank L α (α*B) → (∀ t ∈ F.D, L^α ≤ (t:ℝ)) →
      (∀ p ∈ O, p.Prime ∧ F.cap<p ∧ P≤p ∧ p<2*P ∧ 2*⌊F.W^4⌋₊<p ∧ Rich F N p L K ρ) →
      (∀ p ∈ O, (R:ZMod p)=ρ p) → (∀ j ∈ F.J, ∀ s ∈ j.primeFactors, (R:ZMod s)=ρ s) → ∃ g I,
        Selected F N (radius N L) 8 ⌊F.W^4⌋₊ R O δ g I ∧ g.m*P ≤ N ∧
        Explains F g I N (radius N L) 8 ⌊F.W^4⌋₊ P R k G V S δ ((P:ℝ)*exp (-C*scaleLoss L)) := by
  obtain ⟨C,cp,focus⟩ := selected_focus r (by linarith : 0≤b) hu hc hv gridGap slotGap hr slotsMany targetScale
  refine ⟨C,cp,?_⟩; filter_upwards [focus,rich_at_lift r hA win gridGap hα sepExp] with L line raw
  dsimp only; intro F N P R K O ρ rank logN x w z np pp kp pl pu dense qt sl df owners rows digs
  have ne := card_pos.mp (Nat.cast_pos.mp ((mul_pos (Nat.cast_pos.mpr pp) (exp_pos _)).trans_le dense))
  obtain ⟨g,I,sel,modu⟩ := raw F N R P K O ρ rank logN x w z np (Nat.cast_pos.mpr pp) kp qt sl df ne (fun p hp => by
    obtain ⟨pr,ab,lo,hi,sp,rc⟩ := owners p hp; exact ⟨pr,ab,by exact_mod_cast lo,by exact_mod_cast hi,sp,rc⟩) rows digs
  have cut : (⌊F.W^4⌋₊:ℝ) ≤ (L^A)^4 := (Nat.floor_le (pow_nonneg (zero_le_one.trans F.hW) _)).trans_eq (congrArg (·^4) w)
  obtain ⟨q,slots⟩ := group_ranges F sel.group qt sl
  refine ⟨g,I,sel,by exact_mod_cast modu,?_⟩
  apply line F N _ P R g O I rank logN pp pl pu cut q.1 (le_trans (by linarith only [Nat.cast_nonneg (α:=ℝ) g.Q]) q.2) slots _ dense sel
  intro p hp; obtain ⟨pr,ab,lo,hi,sp,_⟩ := owners p (sel.sub hp); exact ⟨pr,ab,lo,hi,sp⟩

end
end Erdos970.Research.Coherent128
