import Submission.E773.FrontCharts15
import Submission.E773.LabelTailReady

/-! # A large chart response forces three genuine signed peaks

Select the rich physical triples, bound the diffuse Fourier energies of both
bounded inputs on those very triples and apply the positive row inverse.
All output peaks have the same parity and the same parameter per label.
The only conditions on the tested input are support and a square-mass bound. -/
namespace E773.Front15
open Finset FrontCharts15

/-- The actual Fourier sieve on the rich labels at the required scale. -/
theorem tails {Y K : ℕ} {f h k : Wave} (T : Finset Label)
    (hr : FrontReady4.Ready Y K) (hY : height K ≤ Y)
    (hgood : ∀ l∈T, Good Y K f h k l)
    (hsh : Supported Y h) (hsk : Supported Y k) (huh : UnitBound h) (huk : UnitBound k) :
    Tails Y K T (family Y f h k) := by
  have hT : T ⊆ GapMult.labels Y := by
    rintro ⟨m,n,d⟩ ht
    obtain ⟨hm,hn,hmn,hd,hd',_⟩ := hgood _ ht
    exact GapMult.mem_labels.mpr ⟨hm,hn,hd,hmn,hd'⟩
  have get (l : Label) (hl : l∈T) : ∃ ha hb hc hab hac hbc,
      family Y f h k l = Chart7.ofAxis l.1 l.2.1 l.2.2 f h k ha hb hc hab hac hbc := by
    obtain ⟨m,n,d⟩ := l
    obtain ⟨hm,hn,hmn,_⟩ := hgood _ hl
    exact family_eq _ _ _ _ hr.hY hm hn hmn
  have hs := le_scale K
  refine LabelTailReady.chart_tails_pair T (family Y f h k) h k (hr.hK.trans hs) hY hs
    (hr.log.trans (by exact_mod_cast hs)) hr.hY hT ?_ ?_ ?_ ?_ ?_ hsh hsk huh huk
  · intro n hn
    exact hr.tau n (hn.trans ((show Y^8 ≤ rootN Y from Nat.pow_le_pow_right (by have := hr.hY; omega) (by decide)).trans (by omega)))
  · intro n hn
    exact_mod_cast hr.weak_tau n hn
  · intro l hl i
    obtain ⟨_,_,_,_,_,_,he⟩ := get l hl
    rw [he]; rfl
  · intro l hl p
    obtain ⟨_,_,_,_,_,_,he⟩ := get l hl
    rw [he]; rfl
  · intro l hl p
    obtain ⟨_,_,_,_,_,_,he⟩ := get l hl
    rw [he]; rfl

set_option exponentiation.threshold 12000 in
/-- Finite startup for the true-peaks inverse. The response is that of the
original starred trade form, not an assumed derivative or Fourier response. -/
theorem of_tradeForm {Y K : ℕ} {f g h k : Wave} (hr : FrontReady4.Ready Y K) (hY : height K ≤ Y)
    (hf : Supported Y f) (hg : Supported Y g) (hh : Supported Y h) (hk : Supported Y k)
    (hmf : massSq Y f ≤ 1) (hbg : UnitBound g) (hbh : UnitBound h) (hbk : UnitBound k)
    (hresp : 1/(K:ℝ) ≤ ‖tradeForm Y f g h k‖) : Peaks Y K f h k := by
  have hcost : RichLabels.cost K ≤ height K := by
    unfold height
    exact (cost_le_scale K).trans (Nat.le_pow (a:=scale K) (b:=11120) (by decide))
  obtain ⟨T,hden,hgood⟩ := RichChart.of_tradeForm hf hmf hg hh hk hbg hbh hbk
    (by have := hr.hK; omega) (hcost.trans hY) hr.palette_room hr.weak_tau hresp
  exact of_rich T hr.hK hr.hY hf hh hk hmf hbh hbk hden hgood (tails T hr hY hgood hh hk hbh hbk)

end E773.Front15
