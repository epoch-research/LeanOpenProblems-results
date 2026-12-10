import Submission.Proof.Focus127Readout
import Submission.Proof.Focus127Rich

/-! # Physical focusing on a prescribed target restriction

* `scheduled_focus`: one already specified integer-box normalized group with
  large raw q-score on the given cohort. No downstream sample, fits or line
  required. `unsplit_focus`/`selected_focus`: the same supplying key for
  ShortGroup, including its signed mode and common (possibly defect) modulus.
* `rich_focus`: optional join back to `Group127.Rich` on a prespecified
  restricted family. Supplies a word-wide lift and the actual `Selected`.
* `Explains.readout`: exact matches of ORIGINAL installed offset digits, on
  one owner graph and at more than `sqrt g.Q` distinct prescribed targets.
* `aperture`, `reduced_period`: height/short period of this physical chart.
-/
namespace Erdos970.Research.Focus127
open Finset Group127 Supply126 Surplus127 ClassSmooth126 LinePack125 Real Filter
open scoped BigOperators Classical Topology
noncomputable section

/-- Original rich inputs for a restricted rerun. `F.Q` need not be a full
prime bank; the independent veto bank `F.T` is not shrunk. There is NO
lower bound on an individual dyad prime count, nor a positive-score premise.
The `Rich` tests (mass/private sites, etc.) are on the restricted column family. -/
theorem rich_focus (r : ℕ) {A b M α B c v : ℝ} (hA : 10≤A) (win : 6*A+5<b) (gridGap : 4*A+b<M)
    (hα : 3*A+4≤α) (sepExp : α≤M) (slotGap : b+1<α) (hu : 0≤α*B) (hc : 0≤c) (hv : 0<v)
    (hr : 0<r) (slotsMany : 500*b≤r) (targetScale : 100*b+10<M) : ∃ C > (0:ℝ), ∀ᶠ L : ℝ in atTop,
    let δ := L^(-b); let k := ⌊sqrt L⌋₊; let G := ⌈L^(2*b+20)⌉₊; let V := ⌊L^(α*B)⌋₊; let S := ⌊L^(M/8)⌋₊
    ∀ (F : Family) (N P : ℕ) (K : ℝ) (O : Finset ℕ) (ρ : (s : ℕ) → ZMod s),
      F.r=r → log N=L → F.X=sqrt ((N:ℝ)/P) → F.W=L^A → F.Z=⌊F.X/L^10⌋₊ → 0<N → 0<P → 0≤K →
      v*L ≤ log P → log P ≤ L → (P:ℝ)*exp (-c*scaleLoss L) ≤ O.card →
      F.Q ⊆ fullBank L M (2*M) → F.S ⊆ fullBank L α (α*B) → (∀ t ∈ F.D, L^α ≤ (t:ℝ)) →
      (∀ p ∈ O, p.Prime ∧ F.cap<p ∧ P≤p ∧ p<2*P ∧ 2*⌊F.W^4⌋₊<p ∧ Rich F N p L K ρ) →
      ∃ R : ℕ, (∀ p ∈ O, (R:ZMod p)=ρ p) ∧ (∀ q ∈ F.Q, (R:ZMod q)=ρ q) ∧
        (∀ j ∈ F.J, ∀ s ∈ j.primeFactors, (R:ZMod s)=ρ s) ∧ ∃ g I,
        Selected F N (radius N L) 8 ⌊F.W^4⌋₊ R O δ g I ∧ g.m*P ≤ N ∧
        Explains F g I N (radius N L) 8 ⌊F.W^4⌋₊ P R k G V S δ ((P:ℝ)*exp (-C*scaleLoss L)) := by
  obtain ⟨C,cp,focus⟩ := selected_focus r (by linarith : 0≤b) hu hc hv gridGap slotGap hr slotsMany targetScale
  refine ⟨C,cp,?_⟩; filter_upwards [focus,rich_at_lift r hA win gridGap hα sepExp] with L line raw
  dsimp only; intro F N P K O ρ rank logN x w z np pp kp pl pu dense qt sl df owners
  have ne := card_pos.mp (Nat.cast_pos.mp ((mul_pos (Nat.cast_pos.mpr pp) (exp_pos _)).trans_le dense))
  obtain ⟨R,rows,targ,digs⟩ := word_lift F O (fun p hp => (owners p hp).1) ρ
  obtain ⟨g,I,sel,modu⟩ := raw F N R P K O ρ rank logN x w z np (Nat.cast_pos.mpr pp) kp qt sl df ne (fun p hp => by
    obtain ⟨pr,ab,lo,hi,sp,rc⟩ := owners p hp; exact ⟨pr,ab,by exact_mod_cast lo,by exact_mod_cast hi,sp,rc⟩) rows digs
  have cut : (⌊F.W^4⌋₊:ℝ) ≤ (L^A)^4 := (Nat.floor_le (pow_nonneg (zero_le_one.trans F.hW) _)).trans_eq (congrArg (·^4) w)
  obtain ⟨q,slots⟩ := group_ranges F sel.group qt sl
  refine ⟨R,rows,targ,digs,g,I,sel,by exact_mod_cast modu,?_⟩
  apply line F N _ P R g O I rank logN pp pl pu cut q.1 (le_trans (by linarith only [Nat.cast_nonneg (α:=ℝ) g.Q]) q.2) slots _ dense sel
  intro p hp; obtain ⟨pr,ab,lo,hi,sp,_⟩ := owners p (sel.sub hp); exact ⟨pr,ab,lo,hi,sp⟩

end
end Erdos970.Research.Focus127
