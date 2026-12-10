import Submission.Proof.SecantZoomValuation
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Signed scales and exact reciprocal bars
A gauge records the embedded integer scales; it does not say that they exhaust the
value group. This is important in the algebraic closure. -/
namespace PlaceOrder
noncomputable section
open scoped Classical WithZero
open SecantZoom Audit104.Height.Valuation
variable {K L Γ : Type*} [Field K] [Field L] [LinearOrderedCommGroupWithZero Γ]
abbrev Point (K : Type*) := K × K
def Bar (h p : Point K) := (h.1-p.1)*(h.2-p.2)=1
def graph (p : Point K) (x : K) := p.2 + (x-p.1)⁻¹
def back (p : Point K) (y : K) := p.1 + (y-p.2)⁻¹
namespace Bar
variable {h g p : Point K} (e : Bar h p)
include e
theorem xn : h.1-p.1 ≠ 0 := left_ne_zero_of_mul_eq_one e
theorem yn : h.2-p.2 ≠ 0 := right_ne_zero_of_mul_eq_one e
theorem inverse : h.2-p.2 = (h.1-p.1)⁻¹ := eq_inv_of_mul_eq_one_right e
theorem read : graph p h.1 = h.2 := by simp [graph,← e.inverse]
theorem swap : Bar h.swap p.swap := by simpa only [Bar,Prod.fst_swap,Prod.snd_swap,mul_comm] using e
theorem secant (d : Bar g p) : h.2-g.2 = -(h.1-g.1)/((h.1-p.1)*(g.1-p.1)) := by
  rw [show h.2-g.2 = (h.2-p.2)-(g.2-p.2) by ring,e.inverse,d.inverse]; field_simp [e.xn,d.xn]; ring
end Bar
structure Gauge (K Γ : Type*) [Field K] [LinearOrderedCommGroupWithZero Γ] where
  v : Valuation K Γ
  ρ : Γ
  pos : 0 < ρ
  small : ρ < 1
namespace Gauge
variable (D : Gauge K Γ)
def At (n : ℤ) (x : K) := D.v x = D.ρ ^ n
def Near (n : ℤ) (x : K) := D.v x ≤ D.ρ ^ n
def Deep (n : ℤ) (x : K) := D.v x < D.ρ ^ n
theorem anti : StrictAnti (fun n : ℤ => D.ρ^n) := fun _ _ => zpow_lt_zpow_right_of_lt_one₀ D.pos D.small
variable {D} {a b : ℤ} {x y z : K}
theorem At.nz (h : D.At a x) : x ≠ 0 := D.v.ne_zero_iff.mp (h.trans_ne (zpow_ne_zero _ D.pos.ne'))
theorem At.unique (h : D.At a x) (h' : D.At b x) : a=b := D.anti.injective (h.symm.trans h')
theorem At.neg (h : D.At a x) : D.At a (-x) := by simpa [At] using h
theorem At.flip (h : D.At a (x-y)) : D.At a (y-x) := by simpa using h.neg
theorem At.inv (h : D.At a x) : D.At (-a) x⁻¹ := by simpa only [At,map_inv₀,zpow_neg] using congrArg Inv.inv h
theorem At.mul (h : D.At a x) (j : D.At b y) : D.At (a+b) (x*y) := by unfold At at *; rw [map_mul,zpow_add₀ D.pos.ne',h,j]
theorem At.div (h : D.At a x) (j : D.At b y) : D.At (a-b) (x/y) := by simpa only [sub_eq_add_neg,div_eq_mul_inv] using h.mul j.inv
theorem At.deep (h : D.At a x) (j : b<a) : D.Deep b x := h.trans_lt (D.anti j)
theorem Near.deep (h : D.Near a x) (j : b<a) : D.Deep b x := h.trans_lt (D.anti j)
theorem At.add_small (h : D.At a x) (j : D.Deep a y) : D.At a (x+y) := (D.v.map_add_eq_of_lt_left (j.trans_eq h.symm)).trans h
theorem At.sub_small (h : D.At a x) (j : D.Deep a y) : D.At a (x-y) := (D.v.map_sub_eq_of_lt_left (j.trans_eq h.symm)).trans h
theorem At.changeLeft (h : D.At a (x-y)) (j : D.Deep a (z-x)) : D.At a (z-y) := by
  simpa only [add_comm (x-y),sub_add_sub_cancel] using h.add_small j
theorem At.changeRight (h : D.At a (x-y)) (j : D.Deep a (z-y)) : D.At a (x-z) := (h.flip.changeLeft j).flip
theorem At.opp {h p : Point K} (s : D.At a (h.1-p.1)) (e : Bar h p) : D.At (-a) (h.2-p.2) := e.inverse ▸ s.inv
theorem At.secant {h g p : Point K} {d : ℤ} (h₁ : D.At a (h.1-p.1)) (h₂ : D.At b (g.1-p.1))
    (hd : D.At d (h.1-g.1)) (e : Bar h p) (f : Bar g p) : D.At (d-(a+b)) (h.2-g.2) := by
  rw [e.secant f]; exact hd.neg.div (h₁.mul h₂)
/-- Arbitrary off-lattice/zero default. All tested values have a certified scale. -/
def tag (D : Gauge K Γ) (x : K) : ℤ := if e : ∃ n, D.At n x then e.choose else 0
theorem At.tag (h : D.At a x) : D.tag x=a := by
  have e : ∃ n, D.At n x := ⟨_,h⟩; exact (dif_pos e).trans (e.choose_spec.unique h)
end Gauge

theorem Gauge.fork {D : Gauge K Γ} {a b c : ℤ} {x y z : K} (h : D.At a (x-z)) (j : D.At b (y-z)) (d : D.At c (x-y)) : min a b ≤ c := by
  have v := D.v.map_sub (x-z) (y-z); rw [sub_sub_sub_cancel_right,h,j,d] at v
  rcases le_total a b with l|l
  · rw [min_eq_left l]; rw [max_eq_left (D.anti.antitone l)] at v; exact D.anti.le_iff_ge.mp v
  · rw [min_eq_right l]; rw [max_eq_right (D.anti.antitone l)] at v; exact D.anti.le_iff_ge.mp v

def clockGauge (C : Clock K) : Gauge K ℤᵐ⁰ where
  v := C.v
  ρ := WithZero.exp (-1)
  pos := WithZero.exp_pos
  small := by rw [← WithZero.exp_zero,WithZero.exp_lt_exp]; decide

theorem clock_at (C : Clock K) (x : K) (hx : x≠0) : (clockGauge C).At (C.ord x) x := by
  change C.v x=WithZero.exp (-1:ℤ)^C.ord x; rw [valuation_eq_exp_neg_ord C.v hx,← WithZero.exp_zsmul]; simp [Clock.ord]

/-- One common valued algebraic closure with faithful integer scales. Only units
and the uniformizer are needed to prove restriction. -/
theorem prolong (C : Clock K) (φ : K →+* L) : ∃ V : ValuationSubring L,
    ∃ D : Gauge L V.ValueGroup, ∀ x : K, x ≠ 0 → D.At (C.ord x) (φ x) := by
  let f := φ.comp C.O.subtype
  obtain ⟨V,mem,hf⟩ := IsLocalRing.exists_factor_valuationRing f
  let ψ := f.codRestrict V.toSubring mem
  let : IsLocalHom ψ := hf
  have units (u : C.O) : IsUnit u ↔ V.valuation (φ (u:K)) = 1 :=
    (isUnit_map_iff ψ u).symm.trans (V.valuation_eq_one_iff (ψ u))
  have piMem : C.π ∈ C.O := (mem_valuationSubring_iff_ord_nonneg _).mpr (by rw [C.order_one]; decide)
  have piSmall : V.valuation (φ C.π) < 1 := lt_of_le_of_ne (V.valuation_le_one (ψ ⟨_,piMem⟩)) (by
    intro eq; have hu := (units ⟨_,piMem⟩).mpr eq
    have hn := C.residue_zero (x:=⟨_,piMem⟩) C.pi_ne |>.mpr (by change 0 < ord C.v C.π; rw [C.order_one]; decide)
    exact (hu.map (IsLocalRing.residue C.O)).ne_zero hn)
  let D : Gauge L V.ValueGroup := ⟨V.valuation,_,V.valuation.pos_iff.mpr ((map_ne_zero φ).mpr C.pi_ne),piSmall⟩
  refine ⟨V,D,fun x hx => ?_⟩
  let u := C.scaled (C.ord x) x
  have um := (C.scaled_mem hx).mpr le_rfl
  have un : u ≠ 0 := div_ne_zero hx (zpow_ne_zero _ C.pi_ne)
  have uo : C.ord u = 0 := by simp [u,Clock.scaled,Clock.ord,ord_div_zpow _ hx C.pi_ne,show ord C.v C.π=1 from C.order_one]
  have unit : IsUnit (⟨u,um⟩ : C.O) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit]; intro eq
    exact (lt_irrefl 0) (uo ▸ ((C.residue_zero un).mp eq))
  have := (units ⟨_,um⟩).mp unit
  change V.valuation (φ (x/C.π^C.ord x)) = 1 at this
  simp only [map_div₀,map_zpow₀] at this
  exact (div_eq_one_iff_eq (zpow_ne_zero _ D.pos.ne')).mp this

structure Bars {K : Type*} [Field K] (T : Table) where
  pin : ℂ → Point K
  site : ℂ → Point K
  px : Set.InjOn (fun p => (pin p).1) T.pins
  py : Set.InjOn (fun p => (pin p).2) T.pins
  sx : Set.InjOn (fun h => (site h).1) T.sites
  sy : Set.InjOn (fun h => (site h).2) T.sites
  bar : ∀ h ∈ T.sites, ∀ i, Bar (site h) (pin (T.w h i))
variable {T : Table}
def Bars.cut (B : Bars (K:=K) T) (S : Finset ℂ) (hs : S ⊆ T.sites) : Bars (K:=K) (T.restrict S hs) :=
  ⟨B.pin,B.site,B.px.mono (T.used_subset hs),B.py.mono (T.used_subset hs),B.sx.mono hs,B.sy.mono hs,fun h hh => B.bar h (hs hh)⟩
def Bars.order (B : Bars (K:=K) T) (C : Clock K) (h : ℂ) (i : Fin 3) := C.ord ((B.site h).1-(B.pin (T.w h i)).1)
def mapPt (φ : K →+* L) (p : Point K) : Point L := (φ p.1,φ p.2)
def Bars.map (B : Bars (K:=K) T) (φ : K →+* L) : Bars (K:=L) T where
  pin := mapPt φ ∘ B.pin
  site := mapPt φ ∘ B.site
  px := φ.injective.comp_injOn B.px
  py := φ.injective.comp_injOn B.py
  sx := φ.injective.comp_injOn B.sx
  sy := φ.injective.comp_injOn B.sy
  bar h hh i := by simpa [Bar,mapPt,← map_sub,← map_mul] using congrArg φ (B.bar h hh i)

end
end PlaceOrder
