import Submission.Proof.PlaceEqualFrame

/-! # Actual secants at one prescribed calibrated order

We shear *only* the auxiliary ordinate for the injectivity test. It is never
used to find a common root or to read a root label. -/
namespace PlaceEqual
noncomputable section
open SecantZoom PlaceOrder Audit104.Height.Valuation Finset
open scoped Classical
variable {K : Type*} [Field K] {T : Table} {C : Clock K} {B : Bars (K:=K) T} {s : K} {t a b : ℂ → ℤ}
set_option backward.isDefEq.respectTransparency false

/-- Choose one infinitesimal avoiding the finitely many forbidden slopes.
This is not a bound on fibers of the unperturbed ordinate. -/
theorem shear (C : Clock K) (A : Finset ℂ) (x y : ℂ → K) (inj : Set.InjOn x A) :
    ∃ e : K, (G C).Deep 0 e ∧ Set.InjOn (fun h => y h+e*x h) A := by
  let bad (p : ℂ × ℂ) := (y p.2-y p.1)/(x p.1-x p.2)
  let F := insert 0 ((A ×ˢ A).image (fun p => C.ord (bad p)))
  obtain ⟨m,_,mx⟩ := exists_max_image F id (insert_nonempty ..)
  have h0 : 0≤m := mx 0 (mem_insert_self ..)
  refine ⟨C.π^(m+1),(pi_scale C _).deep (by omega),fun h hh g hg eq => ?_⟩
  by_contra ne
  have nx := sub_ne_zero.mpr (inj.ne hh hg ne)
  have e : C.π^(m+1)=bad (h,g) := (eq_div_iff nx).mpr (by dsimp only at eq; linear_combination eq)
  have hh' : C.ord (bad (h,g))≤m := mx _ (mem_insert_of_mem (mem_image_of_mem _ (mem_product.mpr ⟨hh,hg⟩)))
  rw [← e,clock_ord (pi_scale C _)] at hh'; omega

/-- Reading of the global high secant before the small shear. The raw
orders `b h,b g` need not agree even on a common high pin. -/
theorem vertical_orders (F : Frame (G C) B s t a b) (U : Signed (G C) B s a)
    {h g : ℂ} (hh : h∈T.sites) (hg : g∈T.sites) (ne : h≠g) (same : T.w h 2=T.w g 2) :
    let v := C.ord ((B.site h).1-(B.site g).1)
    (G C).At (v-3*a h) (rz s (B.site h).1-rz s (B.site g).1) ∧
    (G C).At (v-(b h+b g)) (ry s (B.site h)-ry s (B.site g)) ∧ a g=a h := by
  have ag := (F.singleton g hg).unique (same ▸ F.singleton h hh)
  have bg := F.base g hg; rw [ag] at bg
  have dx := clock_at C _ (sub_ne_zero.mpr (B.sx.ne hh hg ne))
  have su := U h hh g hg; rw [ag,min_self] at su
  have rz' := rz_at (F.base h hh) bg dx su
  have rx' := rx_at (F.base h hh) bg dx
  have bh := F.high h hh; rw [same] at bh
  have bar := B.bar h hh 2; rw [same] at bar
  have dy := bh.secant (F.high g hg) dx bar (B.bar g hg 2)
  have gh := F.gap h hh; have gg := F.gap g hg
  have vy := dy.sub_small (rx'.deep (by omega))
  exact ⟨by convert rz' using 1; ring,by convert vy using 1; dsimp [ry]; ring,ag⟩

/-- The finite pin's residual slope in the chart `(Z,Y/π^r)` is exactly
`res(d_p/π^r)`, including the flat case. -/
theorem low_slope (F : Frame (G C) B s t a b) (U : Signed (G C) B s a) {r : ℤ} {h g : ℂ}
    (hh : h∈T.sites) (hg : g∈T.sites) (ne : h≠g) {i : Fin 3} (i2 : i≠2) (same : T.w h i=T.w g i)
    (le : r≤t (T.w h i)) :
    C.Slope (rz s (B.site h).1-rz s (B.site g).1) ((ry s (B.site h)-ry s (B.site g))/C.π^r) (lc C r (off s (B.pin (T.w h i)))) := by
  let x := rx s (B.site h).1; let y := rx s (B.site g).1; let p := B.pin (T.w h i)
  obtain ⟨vd,lt⟩ := F.low h hh i i2; have lt' := (F.low g hg i i2).2; rw [← same] at lt'
  have su := U h hh g hg; have vx := (F.base h hh).inv; have vy := (F.base g hg).inv
  have rd := unit_res (rotation_one vd vx vy (by omega) (by omega) su)
  have cr := lc_read (vd.le.trans ((G C).anti.antitone le))
  have dz := sub_ne_zero.mpr (U.inj.ne hh hg ne)
  have jh := bar_J (s:=s) (B.bar h hh i) (F.base h hh).nz; have jg := bar_J (s:=s) (B.bar g hg i) (F.base g hg).nz; rw [← same] at jg
  change Res C _ _; rw [jh,jg,J_diff su.nz (OneMod.one_sub ((vd.mul vx).deep (by omega : 0<t (T.w h i)+ -a h))).at0.nz (OneMod.one_sub ((vd.mul vy).deep (by omega : 0<t (T.w h i)+ -a g))).at0.nz]
  convert rd.mul cr using 1
  · change rotation (off s p) x y*off s p*(x^2-y^2)/C.π^r/(x^2-y^2)=_
    change x^2-y^2 ≠ 0 at dz; field_simp; simp only [x,y,p,rx,off,one_div]
  · simp

/-- One input to the proved two-finite-slopes/vertical theorem (flat is
permitted). Distinctness is needed only on the mark, not on full pin lists. -/
def exact_at (F : Frame (G C) B s t a b) (U : Signed (G C) B s a) (r : ℤ)
    (mid : ∀ h∈T.sites, t (T.w h 1)=r) (low : ∀ h∈T.sites, r≤t (T.w h 0)) : Exact C.digits T := by
  let z h := rz s (B.site h).1; let y h := ry s (B.site h)/C.π^r; let slope p := lc C r (off s (B.pin p))
  let e := (shear C T.sites z y U.inj).choose
  obtain ⟨small,inj⟩ := (shear C T.sites z y U.inj).choose_spec
  let w h := y h+e*z h
  have delta h g : w h-w g=(ry s (B.site h)-ry s (B.site g))/C.π^r+e*(z h-z g) := by simp only [w,y,sub_div]; ring
  have sl {h g} (hh : h∈T.sites) (hg : g∈T.sites) (ne : h≠g) (i : Fin 3) (i2 : i≠2) (same : T.w h i=T.w g i) (le : r≤t (T.w h i)) :
      C.Slope (z h-z g) (w h-w g) (slope (T.w h i)) := by
    have q := res_add (low_slope F U hh hg ne i2 same le) (deep_res.mp small)
    change Res C _ _; rw [delta,add_div,mul_div_cancel_right₀ _ (sub_ne_zero.mpr (U.inj.ne hh hg ne))]; simpa only [add_zero] using q
  apply C.exact T z w slope slope U.inj inj
  · intro h hh; have m := mid h hh; have l := low h hh
    have va := (F.low h hh 0 (by decide)).1; have vb := (F.low h hh 1 (by decide)).1; rw [m] at vb
    have ra := lc_read (va.le.trans ((G C).anti.antitone l)); have rb := lc_read vb.le
    rcases l.eq_or_lt with eq|lt
    · have d := F.unlike h hh (eq.symm.trans m.symm); rw [m] at d
      have rd := res_sub ra rb; rw [← sub_div,off,off,sub_sub_sub_cancel_right] at rd
      exact sub_ne_zero.mp (rd.nz (div_ne_zero d.nz (zpow_ne_zero _ C.pi_ne)) (by simpa using clock_ord (d.div (pi_scale C r))))
    · have za := deep_res.mp ((va.div (pi_scale C r)).deep (by omega))
      change lc C r _ ≠ lc C r _; rw [ra.unique za]; exact (lc_nz vb).symm
  · exact fun h hh g hg ne eq => sl hh hg ne 0 (by decide) eq (low h hh)
  · exact fun h hh g hg ne eq => sl hh hg ne 1 (by decide) eq (mid h hh).ge
  · intro h hh g hg ne eq; have ⟨dz,dy,ag⟩ := vertical_orders F U hh hg ne eq
    have main := dy.div (pi_scale C r); have pert := deep_mul small dz
    have gh := F.gap h hh; have gg := F.gap g hg; have hi := (F.low h hh 1 (by decide)).2; rw [mid h hh] at hi
    have lt : C.ord ((B.site h).1-(B.site g).1)-(b h+b g)-r < C.ord ((B.site h).1-(B.site g).1)-3*a h := by omega
    have yw := main.add_small (pert.trans_le ((G C).anti.antitone (by omega)))
    rw [delta,clock_ord yw,clock_ord dz]; exact lt

end
end PlaceEqual
