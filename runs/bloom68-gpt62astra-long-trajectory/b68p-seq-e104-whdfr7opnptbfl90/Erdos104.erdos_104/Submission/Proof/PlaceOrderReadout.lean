import Submission.Proof.PlaceOrderBasic
/-! # The first reciprocal box reading, including transverse tied minima
`digit 0` translates each integral coset by its own origin. Superposing all
these box planes causes no difficulty: a finite pin reads its own cosets,
and a secant hypothesis is tested only at a common pin. -/
namespace PlaceOrder
noncomputable section
open SecantZoom Audit104.Height.Valuation IsLocalRing
open scoped Classical
variable {K : Type*} [Field K] {T : Table}

def scale (tau : K) (p : Point K) : Point K := (p.1/tau,p.2*tau)
def Bars.scaleBy (B : Bars (K:=K) T) (tau : K) (hn : tau ≠ 0) : Bars (K:=K) T where
  pin := scale tau ∘ B.pin
  site := scale tau ∘ B.site
  px := fun _ ha _ hb e => B.px ha hb ((div_left_inj' hn).mp e)
  py := fun _ ha _ hb e => B.py ha hb (mul_right_cancel₀ hn e)
  sx := fun _ ha _ hb e => B.sx ha hb ((div_left_inj' hn).mp e)
  sy := fun _ ha _ hb e => B.sy ha hb (mul_right_cancel₀ hn e)
  bar h hh i := by have e := B.bar h hh i; dsimp [Bar,scale] at *; rw [← sub_div,← sub_mul]; field_simp; exact e

def Bars.zoom (B : Bars (K:=K) T) (C : Clock K) (c : ℤ) := B.scaleBy (C.π^c) (zpow_ne_zero _ C.pi_ne)
theorem Bars.zoom_order (B : Bars (K:=K) T) (C : Clock K) (c : ℤ) {h} (hh : h ∈ T.sites) (i) :
    (B.zoom C c).order C h i = B.order C h i-c := by
  dsimp [order,zoom,scaleBy,scale,Clock.ord]; rw [← sub_div,ord_div_zpow _ (B.bar h hh i).xn C.pi_ne,C.order_one,mul_one]

def Res (C : Clock K) (x : K) (s : C.k) := ∃ h : x ∈ C.O, residue C.O ⟨x,h⟩=s
namespace Res
variable {C : Clock K} {x y : K} {s t : C.k}
theorem unique (h : Res C x s) (e : Res C x t) : s=t := by obtain ⟨a,rfl⟩ := h; obtain ⟨_,rfl⟩ := e; rfl
theorem nz (h : Res C x s) (hx : x ≠ 0) (ord : C.ord x=0) : s ≠ 0 := by
  obtain ⟨a,rfl⟩ := h; intro e; have := (C.residue_zero hx).mp e; change 0<C.ord x at this; omega
theorem neg (h : Res C x s) : Res C (-x) (-s) := by
  obtain ⟨a,rfl⟩ := h; exact ⟨neg_mem a,map_neg _ (⟨_,a⟩ : C.O)⟩
theorem mul (h : Res C x s) (j : Res C y t) : Res C (x*y) (s*t) := by
  obtain ⟨a,rfl⟩ := h; obtain ⟨b,rfl⟩ := j; exact ⟨mul_mem a b,map_mul _ (⟨_,a⟩ : C.O) ⟨_,b⟩⟩
theorem inv (h : Res C x s) (hx : x≠0) (ord : C.ord x=0) : Res C x⁻¹ s⁻¹ := by
  have hi : x⁻¹ ∈ C.O := (mem_valuationSubring_iff_ord_nonneg _).mpr (by rw [ord_inv,show Audit104.Height.Valuation.ord C.v x=0 from ord]; decide)
  refine ⟨hi,eq_inv_of_mul_eq_one_right ?_⟩; have prod := h.mul (show Res C x⁻¹ _ from ⟨hi,rfl⟩)
  rw [mul_inv_cancel₀ hx] at prod; exact prod.unique ⟨one_mem _,map_one (residue C.O)⟩
end Res

def rd (C : Clock K) (x : K) := C.digit 0 x
def point (C : Clock K) (p : Point K) := (rd C p.1,rd C p.2)
theorem rd_sub (C : Clock K) {x y : K} (hi : 0 ≤ C.ord (x-y)) : Res C (x-y) (rd C x-rd C y) := by
  have hm := (mem_valuationSubring_iff_ord_nonneg C.v).mpr hi
  have e := C.normalized_diff (d:=0) (x:=x) (y:=y) (by simpa [Clock.scaled] using hm)
  exact ⟨hm,by simpa [rd,Clock.scaled] using e.symm⟩

theorem rd_close (C : Clock K) {x y : K} (hi : 0<C.ord (x-y)) : rd C x=rd C y := C.digits.below hi



theorem read_round (C : Clock K) {h p : Point K} (e : Bar h p) (u : C.ord (h.1-p.1)=0) :
    Bar (point C h) (point C p) := by
  have v : C.ord (h.2-p.2)=0 := by rw [e.inverse]; change ord _ _=0; rw [ord_inv,show ord _ _=0 from u,neg_zero]
  have hh := (rd_sub C u.ge).mul (rd_sub C v.ge); rw [show (h.1-p.1)*(h.2-p.2)=1 from e] at hh
  exact hh.unique ⟨one_mem _,map_one (residue C.O)⟩

theorem read_flat (C : Clock K) {h p : Point K} (e : Bar h p) (u : C.ord (h.1-p.1)<0) :
    rd C h.2 = rd C p.2 := by apply rd_close; rw [e.inverse]; change 0<ord _ _; rw [ord_inv]; exact neg_pos.mpr u

def tangent {k : Type*} [Field k] (x p : k) := -((x-p)⁻¹*(x-p)⁻¹)

theorem finite_secant (C : Clock K) {h g p : Point K} (e : Bar h p) (f : Bar g p) (ne : h.1 ≠ g.1)
    (u : C.ord (h.1-p.1)=0) (v : C.ord (g.1-p.1)=0) (eq : rd C h.1 = rd C g.1) :
    C.Slope (h.1-g.1) (h.2-g.2) (tangent (rd C h.1) (rd C p.1)) := by
  have eq' : (h.2-g.2)/(h.1-g.1) = -((h.1-p.1)⁻¹*(g.1-p.1)⁻¹) := by rw [e.secant f]; field_simp [sub_ne_zero.mpr ne,e.xn,f.xn]
  rw [Clock.Slope,eq']; have hi := (rd_sub C u.ge).inv e.xn u; have gi := (rd_sub C v.ge).inv f.xn v
  simpa only [← eq,tangent,Res] using (hi.mul gi).neg

theorem secant_order (C : Clock K) {h g p : Point K} (e : Bar h p) (f : Bar g p) (ne : h.1 ≠ g.1) :
    C.ord (h.2-g.2) = C.ord (h.1-g.1)-(C.ord (h.1-p.1)+C.ord (g.1-p.1)) := by
  rw [e.secant f]; dsimp [Clock.ord]; rw [ord_div _ (neg_ne_zero.mpr (sub_ne_zero.mpr ne)) (mul_ne_zero e.xn f.xn),ord_neg,ord_mul _ e.xn f.xn]

/-- The quotient of the *direct* unit spokes, before taking its residue. -/
def Transverse (C : Clock K) (U V : K) := ¬ Res C (U/V) 1 ∧ ¬ Res C (U/V) (-1)

theorem tangent_different (C : Clock K) {h p q : K} (hu : h-p ≠ 0) (hv : h-q ≠ 0)
    (a : C.ord (h-p)=0) (b : C.ord (h-q)=0) (tr : Transverse C (h-p) (h-q)) :
    tangent (rd C h) (rd C p) ≠ tangent (rd C h) (rd C q) ∧ rd C p ≠ rd C q := by
  let u := rd C h-rd C p; let v := rd C h-rd C q
  have ru := rd_sub C a.ge; have rv := rd_sub C b.ge
  have vu : u ≠ 0 := ru.nz hu a; have vv : v ≠ 0 := rv.nz hv b
  have qt : Res C ((h-p)/(h-q)) (u/v) := by simpa only [div_eq_mul_inv] using ru.mul (rv.inv hv b)
  have neq : u ≠ v := by intro eq; rw [eq,div_self vv] at qt; exact tr.1 qt
  have opp : u ≠ -v := by intro eq; rw [eq,neg_div,div_self vv] at qt; exact tr.2 qt
  constructor
  · intro eq; change -(u⁻¹*u⁻¹) = -(v⁻¹*v⁻¹) at eq
    have e := neg_injective eq; rw [← mul_inv,← mul_inv,inv_inj] at e
    have z : (u-v)*(u+v)=0 := by linear_combination e
    exact (mul_ne_zero (sub_ne_zero.mpr neq) (by simpa using sub_ne_zero.mpr opp)) z
  · intro eq; exact neq (by simp [u,v,eq])

/-- One template, slots ordered per mark as low, middle/other low, high. -/
structure Level {K : Type*} [Field K] {T : Table} (B : Bars (K:=K) T) (C : Clock K) (tied : Bool) (c : ℤ) : Prop where
  low : ∀ h ∈ T.sites, if tied then B.order C h 0=c else B.order C h 0<c
  mid : ∀ h ∈ T.sites, B.order C h 1=c
  high : ∀ h ∈ T.sites, c<B.order C h 2
  trans : tied=true → ∀ h ∈ T.sites, Transverse C ((B.site h).1-(B.pin (T.w h 0)).1) ((B.site h).1-(B.pin (T.w h 1)).1)

theorem Level.zero {B : Bars (K:=K) T} {C : Clock K} {t : Bool} {c : ℤ} (H : Level B C t c) : Level (B.zoom C c) C t 0 where
  low h hh := by have := H.low h hh; rw [B.zoom_order C c hh]; cases t <;> simp_all
  mid h hh := by rw [B.zoom_order C c hh,H.mid h hh,sub_self]
  high h hh := by rw [B.zoom_order C c hh]; exact sub_pos.mpr (H.high h hh)
  trans ht h hh := by
    dsimp [Bars.zoom,Bars.scaleBy,scale,Transverse]; rw [← sub_div,← sub_div,div_div_div_cancel_right₀ (zpow_ne_zero _ C.pi_ne)]; exact H.trans ht h hh
namespace Level
variable {B : Bars (K:=K) T} {C : Clock K} {t : Bool}

theorem cut {c : ℤ} (H : Level B C t c) (S : Finset ℂ) (hs : S ⊆ T.sites) : Level (B.cut S hs) C t c :=
  ⟨fun h hh => H.low h (hs hh),fun h hh => H.mid h (hs hh),fun h hh => H.high h (hs hh),fun ht h hh => H.trans ht h (hs hh)⟩

/-- At a fixed child there is a single slope per finite pin, not one per incidence. -/
def child (H : Level B C t 0) (u : C.k) (same : ∀ h ∈ T.sites, rd C (B.site h).1=u) : Exact C.digits T := by
  let sl p := tangent u (rd C (B.pin p).1)
  apply C.exact T (fun h => (B.site h).1) (fun h => (B.site h).2) (if t then sl else fun _ => 0) sl B.sx B.sy
  · intro h hh; have l := H.low h hh; have b := H.mid h hh; have e := B.bar h hh
    cases t
    · simp only [Bool.false_eq_true,if_false]; dsimp [sl]; rw [← same h hh]; have nz := ((rd_sub C b.ge).nz (e 1).xn b)
      exact Ne.symm (neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero nz) (inv_ne_zero nz)))
    · simp only [if_true] at l ⊢; dsimp [sl]; rw [← same h hh]; exact (tangent_different C (e 0).xn (e 1).xn l b (H.trans rfl h hh)).1
  · intro h hh g hg ne eq; have l := H.low h hh; have r := H.low g hg
    have e := B.bar h hh 0; have f := B.bar g hg 0; rw [← eq] at f
    change (if t then C.ord ((B.site g).1-(B.pin (T.w g 0)).1)=0 else C.ord ((B.site g).1-(B.pin (T.w g 0)).1)<0) at r
    rw [← eq] at r; have x := B.sx.ne hh hg ne
    cases t
    · simp only [Bool.false_eq_true,if_false] at l r ⊢; apply (C.slope_zero (sub_ne_zero.mpr x) (sub_ne_zero.mpr (B.sy.ne hh hg ne))).mpr
      rw [secant_order C e f x]; change C.ord _ < 0 at l; omega
    · simp only [if_true] at l r ⊢; dsimp [sl]; rw [← same h hh]; exact finite_secant C e f x l r ((same h hh).trans (same g hg).symm)
  · intro h hh g hg ne eq; have r := H.mid g hg; change C.ord ((B.site g).1-(B.pin (T.w g 1)).1)=0 at r
    have f := B.bar g hg 1; rw [← eq] at r f; dsimp [sl]; rw [← same h hh]; exact finite_secant C (B.bar h hh 1) f (B.sx.ne hh hg ne) (H.mid h hh) r ((same h hh).trans (same g hg).symm)
  · intro h hh g hg ne eq; have l := H.high h hh; have r := H.high g hg; change 0<C.ord _ at l
    change 0<C.ord ((B.site g).1-(B.pin (T.w g 2)).1) at r; have f := B.bar g hg 2; rw [← eq] at f r
    rw [secant_order C (B.bar h hh 2) f (B.sx.ne hh hg ne)]; omega

/-- Three different children of the abscissa ball: this uses the direct leading
ratio condition, not just equality of the two low orders. -/
theorem three_children {c : ℤ} (H : Level B C true c) {h : ℂ} (hh : h ∈ T.sites) {i j : Fin 3} (ne : i ≠ j) :
    C.ord ((B.pin (T.w h i)).1-(B.pin (T.w h j)).1)=c := by
  let Z := B.zoom C c; let x := (Z.site h).1; let p i := (Z.pin (T.w h i)).1
  have a : C.ord (x-p 0)=0 := H.zero.low h hh
  have b : C.ord (x-p 1)=0 := H.zero.mid h hh
  have d : 0<C.ord (x-p 2) := H.zero.high h hh
  have z i := (Z.bar h hh i).xn
  have tr := tangent_different C (z 0) (z 1) a b (H.zero.trans rfl h hh)
  have n0 := (rd_sub C a.ge).nz (z 0) a; have n1 := (rd_sub C b.ge).nz (z 1) b
  have hd : rd C x = rd C (p 2) := rd_close C d
  have dg : Function.Injective (fun i => rd C (p i)) := by
    intro i j eq; fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (tr.2 eq) | exact False.elim (tr.2 eq.symm) | exfalso; apply n0; exact sub_eq_zero.mpr (by grind)
  have nn (i) : 0 ≤ C.ord (x-p i) := by fin_cases i <;> first | exact a.ge | exact b.ge | exact d.le
  have pn : (B.pin (T.w h i)).1 ≠ (B.pin (T.w h j)).1 := B.px.ne (T.pin_mem h hh i) (T.pin_mem h hh j) ((T.distinct h hh).ne ne)
  have nz : p i ≠ p j := fun e => ne (dg (congrArg (rd C) e))
  have lb : 0 ≤ C.ord (p i-p j) := by
    rw [show p i-p j = (x-p j) + -(x-p i) by ring]; apply le_trans _ (min_ord_le_ord_add _ (by rw [show (x-p j)+ -(x-p i)=p i-p j by ring]; exact sub_ne_zero.mpr nz)); rw [ord_neg]; exact le_min (nn j) (nn i)
  have zero : C.ord (p i-p j)=0 := le_antisymm (le_of_not_gt (fun gt => ne (dg (rd_close C gt)))) lb
  dsimp only [p,Z,Bars.zoom,Bars.scaleBy,scale,Function.comp_apply,Clock.ord] at zero
  rw [← sub_div,ord_div_zpow _ (sub_ne_zero.mpr pn) C.pi_ne,C.order_one,mul_one] at zero; exact sub_eq_zero.mp zero
end Level
end
end PlaceOrder
