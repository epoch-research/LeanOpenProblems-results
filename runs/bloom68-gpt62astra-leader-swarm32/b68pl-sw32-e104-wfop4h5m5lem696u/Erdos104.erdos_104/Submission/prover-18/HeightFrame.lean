import FormalConjecturesUtil

/-! # Height comparisons in split coordinates

`DegreeHeight` abstracts only elementary height axioms (in particular no condition on
constant fields, algebraic closures, derivatives or genus). Two coordinate charts are
compared in `include_ball`; the reference phase can be any nonzero split-unit spoke. -/

namespace Erdos104.HeightFrame

variable {K : Type*} [Field K]

structure DegreeHeight (K : Type*) [Field K] where
  h : K → ℝ
  nonneg : ∀ x, 0 ≤ h x
  one : h 1 = 0
  neg : ∀ x, h (-x) = h x
  inv : ∀ x, h x⁻¹ = h x
  add_le : ∀ x y, h (x+y) ≤ h x + h y
  mul_le : ∀ x y, h (x*y) ≤ h x + h y
  sq : ∀ x, h (x^2) = 2 * h x

namespace DegreeHeight
variable (H : DegreeHeight K)

lemma zero : H.h 0 = 0 := by
  have hh := H.sq 0
  norm_num at hh
  linarith

lemma hsub (a b : K) : H.h (a-b) ≤ H.h a + H.h b := by
  simpa only [sub_eq_add_neg, H.neg] using H.add_le a (-b)

lemma hdiv (a b : K) : H.h (a/b) ≤ H.h a + H.h b := by
  simpa only [div_eq_mul_inv, H.inv] using H.mul_le a b⁻¹

lemma root_bound {a b x : K} (h : x^2+a*x+b=0) : H.h x ≤ H.h a + H.h b := by
  have e : x^2 = -(a*x+b) := by linear_combination h
  have m := H.mul_le a x
  have n := H.add_le (a*x) b
  have hsq := H.sq x
  rw [e,H.neg] at hsq
  linarith

lemma gain_bound {x D : K} (he : x^2 + (D-2)*x + 1=0) : H.h x ≤ H.h D := by
  have hg := H.root_bound he
  have ha := H.hsub D 2
  have hb := H.add_le 1 1
  norm_num [H.one] at hg hb
  linarith

end DegreeHeight

abbrev Pt (K : Type*) := K × K

def chord (p r : Pt K) := (p.1-r.1)*(p.2-r.2)
def unit (p q : Pt K) : Prop := chord p q = 1
noncomputable def gaugeDist (H : DegreeHeight K) (g : K) (p r : Pt K) :=
  H.h ((p.1-r.1)/g) + H.h ((p.2-r.2)*g)

variable (H : DegreeHeight K)

lemma dist_nonneg (g : K) (p r : Pt K) : 0 ≤ gaugeDist H g p r :=
  add_nonneg (H.nonneg _) (H.nonneg _)

lemma dist_self (g : K) (p : Pt K) : gaugeDist H g p p = 0 := by simp [gaugeDist,H.zero]

lemma dist_symm (g : K) (p r : Pt K) : gaugeDist H g p r = gaugeDist H g r p := by
  unfold gaugeDist
  rw [show (p.1-r.1)/g = -((r.1-p.1)/g) by ring,
      show (p.2-r.2)*g = -((r.2-p.2)*g) by ring, H.neg, H.neg]

lemma dist_triangle (g : K) (p q r : Pt K) :
    gaugeDist H g p r ≤ gaugeDist H g p q + gaugeDist H g q r := by
  unfold gaugeDist
  have hz := H.add_le ((p.1-q.1)/g) ((q.1-r.1)/g)
  have hw := H.add_le ((p.2-q.2)*g) ((q.2-r.2)*g)
  ring_nf at hz hw ⊢
  linarith

lemma chord_symm (p r : Pt K) : chord p r = chord r p := by unfold chord; ring

lemma unit_symm {p q : Pt K} (hq : unit p q) : unit q p := by
  rw [unit,chord_symm]; exact hq

private lemma var_unit {p q : Pt K} {g : K} (hg : g ≠ 0) (hp : unit p q) :
    ((p.1-q.1)/g)*((p.2-q.2)*g)=1 := by
  change (p.1-q.1)*(p.2-q.2) = 1 at hp
  field_simp [hg]
  linear_combination hp

private lemma unit_inv {x y : K} (h : x*y=1) : y=x⁻¹ := by
  exact eq_inv_of_mul_eq_one_left (mul_comm _ _ |>.trans h)

private lemma center_bound_aux {x y a b : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hb : b ≠ 0) (ha : a=x-y) (hc : b=x⁻¹-y⁻¹) :
    H.h x ≤ 2*H.h a + H.h b := by
  have hxy : x^2 + (-a)*x + a/b = 0 := by
    field_simp [hb]
    subst a b
    field_simp [hx,hy]
    ring
  have h := H.root_bound hxy
  rw [H.neg] at h
  linarith [H.hdiv a b]

lemma center_bound {g : K} (hg : g ≠ 0) {p q r : Pt K}
    (hp : unit p q) (hr : unit r q) (ha : p.2 ≠ r.2) :
    gaugeDist H g p q ≤ 4 * gaugeDist H g p r := by
  let x := (p.1-q.1)/g; let y := (r.1-q.1)/g
  let a := (p.1-r.1)/g; let b := (p.2-r.2)*g
  have px : x*((p.2-q.2)*g)=1 := var_unit hg hp
  have ry : y*((r.2-q.2)*g)=1 := var_unit hg hr
  have hpx := unit_inv px
  have hry := unit_inv ry
  have hb : b ≠ 0 := mul_ne_zero (sub_ne_zero.mpr ha) hg
  have hc : b=x⁻¹-y⁻¹ := by rw [←hpx,←hry]; dsimp [b]; ring
  have h := center_bound_aux H (left_ne_zero_of_mul_eq_one px) (left_ne_zero_of_mul_eq_one ry)
              hb (show a=x-y by dsimp [a,x,y]; ring) hc
  change H.h x+H.h ((p.2-q.2)*g) ≤ 4*(H.h a + H.h b)
  rw [hpx,H.inv]
  linarith [H.nonneg b]

private lemma gain_poly {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x/y)^2 + ((x-y)*(x⁻¹-y⁻¹)-2)*(x/y) + 1 = 0 := by
  field_simp [hx,hy]; ring

lemma spoke_base {p r q : Pt K} (hp : unit p q) (hr : unit r q) :
    gaugeDist H (p.1-q.1) p r ≤ 2*H.h (chord p r) := by
  let g := p.1-q.1
  let f := r.1-q.1
  have pu : g*(p.2-q.2)=1 := hp
  have ru : f*(r.2-q.2)=1 := hr
  have hg := left_ne_zero_of_mul_eq_one pu
  have hf := left_ne_zero_of_mul_eq_one ru
  have ez : p.1-r.1=g-f := by dsimp [g,f]; ring
  have ew : p.2-r.2=g⁻¹-f⁻¹ := by rw [←unit_inv pu, ←unit_inv ru]; ring
  have ed : chord p r = (g-f)*(g⁻¹-f⁻¹) := by rw [chord,ez,ew]
  have hd : chord p r = (f-g)*(f⁻¹-g⁻¹) := by rw [ed]; ring
  have ha := H.gain_bound (D := chord p r) (x := g/f) (by rw [ed]; exact gain_poly hg hf)
  have hb := H.gain_bound (D := chord p r) (x := f/g) (by rw [hd]; exact gain_poly hf hg)
  change H.h ((p.1-r.1)/g) + H.h ((p.2-r.2)*g) ≤ _
  rw [ez,ew, show (g-f)/g=1-f/g by field_simp,
             show (g⁻¹-f⁻¹)*g=1-g/f by field_simp]
  linarith [H.hsub 1 (g/f), H.hsub 1 (f/g), H.one]

private lemma trilat_aux {a b x y : K} (hb : b ≠ 0) :
    H.h x ≤ H.h (a*b) + 2 * H.h (x*y) + H.h ((x-a)*(y-b)) + H.h a + 2*H.h b := by
  have hp : x^2 + (((x-a)*(y-b) - a*b - x*y)/b)*x+(a*(x*y))/b=0 := by field_simp; ring
  have hz := H.root_bound hp
  linarith [H.hdiv ((x-a)*(y-b)-a*b-x*y) b, H.hdiv (a*(x*y)) b,
    H.hsub ((x-a)*(y-b)-a*b) (x*y), H.hsub ((x-a)*(y-b)) (a*b), H.mul_le a (x*y)]

lemma trilaterate {g : K} (hg : g ≠ 0) {p r s : Pt K}
    (hz : r.1 ≠ p.1) (hw : r.2 ≠ p.2) :
    gaugeDist H g s p ≤ 2*H.h (chord r p) + 4*H.h (chord s p) +
      2*H.h (chord s r) + 3*gaugeDist H g r p := by
  let a := (r.1-p.1)/g; let b := (r.2-p.2)*g
  let x := (s.1-p.1)/g; let y := (s.2-p.2)*g
  have ab : a*b=chord r p := by dsimp [a,b,chord]; field_simp
  have xy : x*y=chord s p := by dsimp [x,y,chord]; field_simp
  have xayb : (x-a)*(y-b)=chord s r := by dsimp [x,a,y,b,chord]; field_simp; ring
  have ha : a ≠ 0 := div_ne_zero (sub_ne_zero.mpr hz) hg
  have hb : b ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hw) hg
  have ex := trilat_aux H (a:=a) (x:=x) (y:=y) hb
  have ey := trilat_aux H (a:=b) (x:=y) (y:=x) ha
  rw [mul_comm b a, mul_comm y x, mul_comm (y-b) (x-a)] at ey
  rw [ab,xy,xayb] at ex ey
  change H.h x+H.h y ≤ _ + 3*(H.h a+H.h b)
  linarith

lemma gauge_change {g g' : K} (hg : g ≠ 0) (hg' : g' ≠ 0) (p r : Pt K) :
    gaugeDist H g p r ≤ gaugeDist H g' p r + 2*H.h (g'/g) := by
  have a := H.mul_le ((p.1-r.1)/g') (g'/g)
  have b := H.mul_le ((p.2-r.2)*g') ((g'/g)⁻¹)
  rw [show ((p.1-r.1)/g')*(g'/g)=(p.1-r.1)/g by field_simp] at a
  rw [H.inv,show ((p.2-r.2)*g')*(g'/g)⁻¹=(p.2-r.2)*g by field_simp] at b
  unfold gaugeDist; linarith

lemma gauge_overlap {g g' : K} (hg : g ≠ 0) (hg' : g' ≠ 0) {i j : Pt K} (hij : i.1 ≠ j.1) :
    H.h (g'/g) ≤ gaugeDist H g i j + gaugeDist H g' i j := by
  have a := H.hdiv ((i.1-j.1)/g) ((i.1-j.1)/g')
  have h : i.1-j.1 ≠ 0 := sub_ne_zero.mpr hij
  rw [show ((i.1-j.1)/g)/((i.1-j.1)/g')=g'/g by field_simp] at a
  unfold gaugeDist
  linarith [H.nonneg ((i.2-j.2)*g),H.nonneg ((i.2-j.2)*g')]

lemma include_ball {g g' : K} (hg : g ≠ 0) (hg' : g' ≠ 0) {p p' i j s : Pt K}
    {R : ℝ} (hij : i.1 ≠ j.1) (hi : gaugeDist H g p i ≤ R) (hj : gaugeDist H g p j ≤ R)
    (hi' : gaugeDist H g' p' i ≤ R) (hj' : gaugeDist H g' p' j ≤ R)
    (hs' : gaugeDist H g' p' s ≤ R) : gaugeDist H g p s ≤ 11*R := by
  have d := gauge_overlap H hg hg' hij
  have t := dist_triangle H g i p j
  have t' := dist_triangle H g' i p' j
  have u := dist_triangle H g' i p' s
  rw [dist_symm H g i p] at t
  rw [dist_symm H g' i p'] at t' u
  linarith [dist_triangle H g p i s,gauge_change H hg hg' i s]

end Erdos104.HeightFrame
