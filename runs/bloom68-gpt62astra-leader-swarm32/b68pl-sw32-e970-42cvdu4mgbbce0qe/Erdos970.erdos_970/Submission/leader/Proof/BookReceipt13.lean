import Submission.Proof.RunHost17
import Submission.Proof.LinkD20
import Submission.Proof.CapCatch13

/-! # The actual signed, unshifted line from a detected pivot

The catalog uses the abscissa bound `graphN t`, whereas the density of the
first arm is measured on `[2^t.2.1,2*2^t.2.1)`. Both prices are inherited from
the same key and the same catalog, before any change of signed origin. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.BookReceipt13
open Filter Finset Box21 ShelfFiscal17 DivEnergy17 BookCost17 ActualHost17 RectRun17
open Brun18.DelMeso Brun18.DelMeso.Keys Origin13

set_option exponentiation.threshold 512

/-- Membership in the image is an actual bounded presentation, even when a
particular covered edge uses a different presentation of that rational. -/
lemma raw_form {F : Finset Form} {h : ℚ} {N G : ℕ}
    (hb : ∀f∈F, 0<f.1 ∧ f.1≤4*G^8 ∧ f.2.natAbs≤8*N*G^8) (hh : h∈F.image ratio) :
    ∃(u:ℕ)(t:ℤ), 0<u ∧ u≤4*G^8 ∧ |t|≤8*(N:ℤ)*G^8 ∧ h=Rat.divInt t u := by
  obtain ⟨⟨u,t⟩, hm, hf⟩ := mem_image.mp hh
  obtain ⟨hu,hub,ht⟩ := hb _ hm
  refine ⟨u,t,hu,hub,?_,?_⟩
  · have hcast : (t.natAbs : ℤ) ≤ 8*(N:ℤ)*G^8 := by exact_mod_cast ht
    simpa only [Int.natCast_natAbs] using hcast
  · simpa only [ratio,Rat.divInt_eq_div,Int.cast_natCast] using hf.symm

/-- At an actual pivot, the mass is strictly positive. Nonemptiness is not
inferred from a non-strict lower density bound with an empty denominator. -/
lemma population {B : Finset Pair} {R J W : ℕ} {α:ℝ} {t:Box21.Key}
    (hα : 0 ≤ α) (den : Dense B R J (avoids W.primesLE) α t) :
    0 < (survivors (2^t.2.1) (2^t.2.1) W.primesLE).card *
      (survivors (2^t.2.2) (2^t.2.2) W.primesLE).card := by
  have he' : 0 < ((edges B t).card : ℝ) := lt_of_le_of_lt (by positivity) den.density
  have he : 0 < (edges B t).card := by exact_mod_cast he'
  have hm := he.trans_le (card_le_card den.natural)
  simpa only [arm_eq,card_product] using hm

/-- The true rectangle and common test family imply the raw f459 line receipt.
The population and arm exponents are fixed before the requested price `τ`;
thresholds are simultaneous over all signed origins, candidate sets, pivots,
and scheme choices at the given height. -/
theorem at_pivot {κ : Type*} {g : ℕ} (hg : 0<g) (j T L C : ℕ)
    {α:ℝ} (hα : 0<α) (hα1 : α≤1) {τ:ℝ} (ht : 0<τ) :
    ∀ᶠ H : ℕ in atTop, ∀ (W:ℕ) (bad:Finset Pair) (a:ℤ) (t:Box21.Key),
      2≤W → W≤(gridW g H)^2 →
      Dense bad H.sqrt (depth (gridW g H) T) (avoids W.primesLE) α t →
      (∀u∈edges bad t,length (-a) H (t.1*u.1*u.2)≤(gridW g H)^L) →
      ∀d : Scheme ℕ κ, Tests (run a H g j W bad t) d H g j C →
      Nonempty (LineReceipt ((α/4)^2) (2/5) τ H a) := by
  have sv : Small (gridW g) := w_small.mono (Eventually.of_forall (gridW_le hg))
  obtain ⟨p,su,_⟩ := real_expenses j T L
  filter_upwards [actual (κ:=κ) hg j T L C hα hα1 ht,
    (sv.pow 2).relative (by decide : 0 < 4) 384, PivotClock13.real_price (sv.pow 2) ht,
    PivotClock13.real_price lp_low.small ht, PivotClock13.real_price p.small ht,
    PivotClock13.real_price su ht] with H hrun hdepth hwheel hlow hfee hpivot
  intro W bad a t hw hW den len d dtest
  let x := run a H g j W bad t
  let G := price j (budget T L) H
  obtain ⟨I,ha,_,hn,F,bounds,h,hm,hhost⟩ := hrun W bad a t hW den len d dtest
  have hdep : W^384 ≤ x.A := (Nat.pow_le_pow_left hW 384).trans (hdepth _ I.a_big)
  let T' := Meso17.tags 5 (Meso17.scale H)
  have feed := HostArm20.book_feed W x.A (low H) (4*G^8) F T' x.E x.B h ((α/4)^2)
    (rep x.b) (rep x.b) hw (by change 0 < (2:ℕ)^t.2.1; positivity)
    hdep I.bad_sub (population hα.le den) hhost (rep_compatible x.b) (fun _ _ => Int.ModEq.refl _)
    (fun f hf => ⟨(bounds f hf).1,(bounds f hf).2.1⟩)
    (fun _ hq => ⟨(Meso17.tags_spec hq).1.pos,(Meso17.tags_spec hq).2.2⟩)
  refine ⟨{ w:=W, N:=x.A, Q:=low H, U:=4*G^8, graphN:=graphN t, envelope:=G,
            D:=survivors x.A x.A W.primesLE, E:=x.E, edges:=hosted (rep x.b) F T' x.B h,
            C:=rep x.b, r:=rep x.b, h:=h, paired:=feed,
            origin:=fun _ _ => (Int.mod_modEq ..).symm,
            wheel:=(by exact_mod_cast hW : (W:ℝ) ≤ ((gridW g H)^2:ℕ)).trans hwheel,
            pivots:=max_le hlow hpivot, scale:=ha, box:=hn, fee:=hfee, line:=raw_form bounds hm }⟩

end Erdos970.BookReceipt13
