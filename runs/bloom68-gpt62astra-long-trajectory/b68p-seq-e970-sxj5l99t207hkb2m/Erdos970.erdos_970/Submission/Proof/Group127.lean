import Submission.Proof.Group127Rich
import Submission.Proof.Group127ScheduledFit
import Submission.Proof.Group127Fiber

/-! # Extraction (5)–(8) feeding the actual Packet126 catalogue

Consumer entry points:
* `retained_grouped`, `mask_annulus`: exact signed reindexing/cuts;
* `budget`, `eventual_budget`, `modulus_price`: (6) and (8);
* `select`, `scheduled`, `rich_to_group`: one signed **unsplit** group,
  a large subset of owners, and the `q`-absolute score of that same group;
* `selected_high`, `scheduled_fits`, `rich_to_fits`: literal normalized
  gridded score/menus with one true index table and no PNT hypothesis.

No modification of an official proof and no unconditional supply of rich
owners. `Rich` states the original private-site/mass/slack tests of (4).
-/
namespace Erdos970.Research.Group127
open Finset Supply126 Surplus127 ClassSmooth126 Packet126 LinePack125 Real Filter
open scoped Topology
noncomputable section

/-- Joined optional downstream consumer, including the floors in sampling,
erasure and aperture, and a rational threshold. There is a *single* CRT
representative and a *single* key throughout. No lower bound on the density
of the true target primes, empirical score, or moment budget is an input. -/
theorem rich_to_fits (r : ℕ) {A β M α B : ℝ} (hA : 10≤A) (win : 6*A+5<β) (targetGap : 4*A+β<M)
    (hα : 3*A+4≤α) (sepExp : α≤M) (slotGap : β+1<α) (ePos : 0≤α*B) (hr : 0<r)
    (slotsMany : 500*β ≤ r) (targetScale : 100*β<M) : ∀ᶠ L : ℝ in atTop,
    let δ := L^(-β); let K₀ := ⌊sqrt L⌋₊; let V := ⌊L^(α*B)⌋₊; let J := ⌈L^(2*β+20)⌉₊; let S := ⌊L^(M/8)⌋₊
    ∀ (F : Family) (N : ℕ) (P K : ℝ) (O : Finset ℕ) (ρ : (s : ℕ) → ZMod s),
      F.r=r → log N=L → F.X=sqrt (N/P) → F.W=L^A → F.Z=⌊F.X/L^10⌋₊ → 0<N → 0<P → 0≤K →
      F.Q ⊆ fullBank L M (2*M) → F.S ⊆ fullBank L α (α*B) → (∀ t ∈ F.D, L^α ≤ (t:ℝ)) →
      O.Nonempty → (∀ p ∈ O, p.Prime ∧ F.cap<p ∧ P≤p ∧ (p:ℝ)<2*P ∧ 2*⌊F.W^4⌋₊<p ∧ Rich F N p L K ρ) →
      ∃ R : ℕ, (∀ p ∈ O, (R:ZMod p)=ρ p) ∧ (∀ j ∈ F.J, ∀ s ∈ j.primeFactors, (R:ZMod s)=ρ s) ∧
        ∃ (g : Key F.r) (I : Finset ℕ), Selected F N (radius N L) 8 ⌊F.W^4⌋₊ R O δ g I ∧ (g.m:ℝ)*P ≤ N ∧
        ∃ (ne : (targets F g).Nonempty) (τ : ℚ), δ ≤ (τ:ℝ) ∧ 0<τ ∧
          let bank' := bank F ne; let W := ruleWeight (J:=J) F N (radius N L) 8 ⌊F.W^4⌋₊ P g
          let cat := catalogue F.r K₀ J V; let menu := fun (w : Record F.r K₀ J V) => w.menu (crtRule g.h W) g.m g.h S τ
          log cat.card ≤ log J+2*(F.r:ℝ)*K₀*log V ∧ (∀ w ∈ cat, Width bank' (menu w) S) ∧
          (∀ p ∈ I, ∃ w ∈ cat, Fits bank' (glyph g.m R) (menu w) τ p) := by
  have bp : 0≤β := by linarith
  have mp : 0<M := by linarith
  obtain ⟨order,width⟩ := order_margins M β r mp hr slotsMany targetScale
  filter_upwards [rich_to_group r hA win targetGap hα sepExp,scheduled_fits r _ bp mp ePos targetGap slotGap order width] with L pool fit
  dsimp only; intro F N P K O ρ rank eq x w z npos pp kp qt sl df ne ow
  obtain ⟨R,rows,digs,g,I,sel,modu,hq,hs,_⟩ := pool F N P K O ρ rank eq x w z npos pp kp qt sl df ne ow
  refine ⟨R,rows,digs,g,I,sel,modu,?_⟩
  have wp := zero_le_one.trans F.hW
  have cut : (⌊F.W^4⌋₊:ℝ) ≤ (L^A)^4 := (Nat.floor_le (pow_nonneg wp 4)).trans_eq (congrArg (·^4) w)
  apply fit F N _ R P I O g rank npos pp cut _ hq.1 (le_trans (by linarith only [Nat.cast_nonneg (α:=ℝ) g.Q]) hq.2) hs sel
  intro p hp; obtain ⟨pr,ab,lo,hi,sp,_⟩ := ow p (sel.sub hp); exact ⟨pr,ab,lo,hi,sp⟩

end
end Erdos970.Research.Group127
