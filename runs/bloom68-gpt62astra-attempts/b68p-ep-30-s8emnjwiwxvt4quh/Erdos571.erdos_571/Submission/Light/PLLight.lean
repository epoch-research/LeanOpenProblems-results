import Submission.Construction.PBase
import Submission.Light.PLCompiler
import Submission.Light.PLTwo
import Submission.Light.PLFanFit
import Submission.Light.PLPathCap

/-! # The hereditary light-case upper theorem for private-port pages

`PP.light` uses the fixed `PBase.LightBound` with its original quantifiers:
the first allowance is independent of the cap, the scale coefficient need not
be, and the first-hub colour is prescribed. The footprint compiler and all
packing, restoration, counting, and good-port inputs are proved locally.
-/
namespace PP

/-- Full light-host estimate, by induction on the number of links. -/
theorem light (T : Page) (h : T.lo<T.hi) (hk : 2≤T.k) (β : ℝ) (hb : 0<β)
    (hb' : β*(T.k:ℝ)<1) (hbT : T.Budget β) : LightBound T β :=
  PL.light_of_support hb T h hk hb' hbT (PL.support_all T.k)

/-- Independent one-edge (no-link) base, without the upper restriction on β. -/
theorem light_no_links (T : Page) (h : T.lo<T.hi) (hp : T.p=0) (β : ℝ) (hb : 0<β) :
    LightBound T β := PL.light_zero T h hp β hb.le

/-- Independent one-hub fan proof; in particular it does not need β k < 1. -/
theorem light_two_single (T : Page) (h : T.hi=T.lo+1) (hk : T.k=2) (β : ℝ) (hb : 0<β)
    (hB : T.Budget β) : LightBound T β := PL.light_fan T h hk β hb.le hB

/-- The k=2-only compiler can also be used independently of the general one. -/
theorem light_two (T : Page) (h : T.lo<T.hi) (hk : T.k=2) (β : ℝ) (hb : 0<β)
    (hb' : β*(T.k:ℝ)<1) (hbT : T.Budget β) : LightBound T β :=
  PL.light_k_two T h hk β hb hb' hbT

/-- Reusable combination interface. For the unconditional instance see `light`. -/
theorem light_of_inputs (T : Page) (h : T.lo<T.hi) (hk : 2≤T.k) (β : ℝ) (hb : 0<β)
    (hb' : β*(T.k:ℝ)<1) (hbT : T.Budget β) (inputs : PL.Support T.k) : LightBound T β :=
  PL.light_of_support hb T h hk hb' hbT inputs

end PP
