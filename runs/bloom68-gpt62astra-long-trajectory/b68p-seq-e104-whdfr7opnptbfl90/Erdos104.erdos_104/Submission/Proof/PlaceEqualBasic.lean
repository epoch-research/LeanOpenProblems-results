import Submission.Proof.PlaceOrderProbe
import Submission.Proof.PlaceOrderReadout

/-! # The reciprocal-square calibration over a valued field

All probe calculations use a multiplicative gauge. The integral lattice need not
exhaust the prolonged value group. In particular bounds on differences permit zero.
-/
namespace PlaceEqual
noncomputable section
open PlaceOrder SecantZoom Audit104.Height.Valuation
open scoped Classical
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable {D : Gauge K Γ} {x y z s d : K} {i j a b t n : ℤ}

abbrev rx (s z : K) := (z-s)⁻¹
abbrev rz (s z : K) := (rx s z)^2
abbrev ry (s : K) (h : Point K) := h.2-rx s h.1

def J (s : K) (p : Point K) (x : K) := p.2 + (p.1-s)*x^2/(1-(p.1-s)*x)
def rotation (d x y : K) := (1-d*x*y/(x+y))/((1-d*x)*(1-d*y))

theorem one_at (D : Gauge K Γ) : D.At 0 1 := by simp [Gauge.At]
theorem deep_zero (D : Gauge K Γ) (n : ℤ) : D.Deep n 0 := by simpa [Gauge.Deep] using zpow_pos D.pos n

theorem near_neg (h : D.Near n x) : D.Near n (-x) := by simpa [Gauge.Near] using h
theorem near_flip (h : D.Near n (x-y)) : D.Near n (y-x) := by simpa using near_neg h
theorem deep_flip (h : D.Deep n (x-y)) : D.Deep n (y-x) := by unfold Gauge.Deep at *; rwa [← neg_sub x y,Valuation.map_neg]
theorem near_add (h : D.Near n x) (g : D.Near n y) : D.Near n (x+y) := (D.v.map_add x y).trans (max_le h g)
theorem deep_sub (h : D.Deep n x) (g : D.Deep n y) : D.Deep n (x-y) := (D.v.map_sub x y).trans_lt (max_lt h g)
theorem near_mul (h : D.Near i x) (g : D.Near j y) : D.Near (i+j) (x*y) := by
  unfold Gauge.Near; rw [map_mul,zpow_add₀ D.pos.ne']; exact mul_le_mul h g zero_le (zpow_nonneg D.pos.le _)
theorem deep_mul (h : D.Deep i x) (g : D.At j y) : D.Deep (i+j) (x*y) := by
  unfold Gauge.Deep; rw [map_mul,g,zpow_add₀ D.pos.ne']; exact mul_lt_mul_of_pos_right h (zpow_pos D.pos _)
theorem near_div (h : D.Near i x) (g : D.At j y) : D.Near (i-j) (x/y) := by simpa only [div_eq_mul_inv,sub_eq_add_neg] using near_mul h g.inv.le

theorem at_sq (h : D.At a x) : D.At (2*a) (x^2) := by simpa only [two_mul,pow_two] using h.mul h

theorem sum_at_min (h : D.At i x) (g : D.At j y) (ne : i≠j) : D.At (min i j) (x+y) := by
  rcases lt_or_gt_of_ne ne with lt|gt
  · rw [min_eq_left lt.le]; exact h.add_small (g.deep lt)
  · rw [min_eq_right gt.le,add_comm]; exact g.add_small (h.deep gt)

/-- Unit factors congruent to one, without choosing any section of the residue map. -/
def OneMod (D : Gauge K Γ) (x : K) := D.Deep 0 (x-1)
namespace OneMod
variable {u v : K}
theorem at0 (h : OneMod D u) : D.At 0 u := by simpa using (one_at D).add_small h
theorem one_sub (h : D.Deep 0 x) : OneMod D (1-x) := by simpa [OneMod,Gauge.Deep] using h
theorem mul (h : OneMod D u) (g : OneMod D v) : OneMod D (u*v) := by
  have p : D.Deep 0 ((u-1)*v) := by simpa using deep_mul h g.at0
  have e := (D.v.map_add ((u-1)*v) (v-1)).trans_lt (max_lt p g)
  rwa [show (u-1)*v+(v-1)=u*v-1 by ring] at e
theorem div (h : OneMod D u) (g : OneMod D v) : OneMod D (u/v) := by
  have q := deep_mul (deep_sub h g) g.at0.inv
  have eq : ((u-1)-(v-1))*v⁻¹=u/v-1 := by field_simp [g.at0.nz]; ring
  simpa only [OneMod,eq,neg_zero,add_zero] using q
end OneMod

/-- The rotation in the exact rational secant is a principal unit, even if
`x,y` come from different singleton depths. -/
theorem rotation_one (hd : D.At t d) (hx : D.At i x) (hy : D.At j y)
    (hi : 0<t+i) (hj : 0<t+j) (sum : D.At (min i j) (x+y)) : OneMod D (rotation d x y) := by
  have u := ((hd.mul hx).mul hy).div sum
  exact (OneMod.one_sub (u.deep (by omega))).div ((OneMod.one_sub ((hd.mul hx).deep hi)).mul (OneMod.one_sub ((hd.mul hy).deep hj)))

theorem graph_J {p : Point K} (hs : z-s≠0) (hp : z-p.1≠0) : graph p z-rx s z=J s p (rx s z) := by
  have h : 1-(p.1-s)*(z-s)⁻¹=(z-p.1)/(z-s) := by field_simp; ring
  unfold graph J rx; rw [h]; field_simp; ring

theorem J_diff {p : Point K} (hs : x+y≠0) (hx : 1-(p.1-s)*x≠0) (hy : 1-(p.1-s)*y≠0) :
    J s p x-J s p y = rotation (p.1-s) x y*(p.1-s)*(x^2-y^2) := by
  unfold J rotation; field_simp; ring

theorem J_at {p : Point K} (hd : D.At t (p.1-s)) (hx : D.At i x) (hy : D.At j y)
    (hi : 0<t+i) (hj : 0<t+j) (su : D.At (min i j) (x+y)) (diff : D.At n (x^2-y^2)) :
    D.At (t+n) (J s p x-J s p y) := by
  rw [J_diff su.nz (OneMod.one_sub ((hd.mul hx).deep hi)).at0.nz (OneMod.one_sub ((hd.mul hy).deep hj)).at0.nz]
  simpa using (((rotation_one hd hx hy hi hj su).at0.mul hd).mul diff)

theorem low_denom {p : Point K} (hs : D.At a (z-s)) (hd : D.At t (p.1-s)) (lt : a<t) : D.At a (z-p.1) := by
  simpa using hs.sub_small (hd.deep lt)

theorem bar_J {h p : Point K} (bar : Bar h p) (hs : h.1-s≠0) : ry s h=J s p (rx s h.1) := by
  rw [← graph_J hs bar.xn,bar.read]

theorem rx_diff (hx : x-s≠0) (hy : y-s≠0) : rx s x-rx s y= -(x-y)/((x-s)*(y-s)) := by dsimp [rx]; field_simp; ring

theorem rx_at (hx : D.At a (x-s)) (hy : D.At b (y-s)) (h : D.At n (x-y)) : D.At (n-(a+b)) (rx s x-rx s y) := by rw [rx_diff hx.nz hy.nz]; exact h.neg.div (hx.mul hy)

theorem rz_at (hx : D.At a (x-s)) (hy : D.At b (y-s)) (h : D.At n (x-y)) (su : D.At i (rx s x+rx s y)) :
    D.At (n-(a+b)+i) (rz s x-rz s y) := by
  rw [rz,rz,sq_sub_sq,mul_comm (rx s x+rx s y)]; exact (rx_at hx hy h).mul su

/-- Pole-free reciprocal-square ball transfer; unlike an equality of orders
this includes the possibility that the actual root equals the comparison site. -/
theorem square_ball (hy : D.At a (y-s)) (h : D.Near n (x-y)) (lt : a<n) :
    D.At a (x-s) ∧ D.Near (n-2*a) (rx s x-rx s y) ∧ D.Near (n-3*a) (rz s x-rz s y) := by
  have hx := hy.changeLeft (h.deep lt)
  have r : D.Near (n-2*a) (rx s x-rx s y) := by
    rw [rx_diff hx.nz hy.nz,two_mul]; exact near_div (near_neg h) (hx.mul hy)
  refine ⟨hx,r,?_⟩
  have q := near_mul r (near_add hx.inv.le hy.inv.le)
  rw [rz,rz,sq_sub_sq,mul_comm (rx s x+rx s y)]; simpa only [show n-2*a + -a=n-3*a by ring] using q

end
end PlaceEqual
