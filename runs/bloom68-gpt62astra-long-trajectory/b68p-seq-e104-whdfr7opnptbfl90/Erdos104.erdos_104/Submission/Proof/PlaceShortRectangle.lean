import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A rectangle test for the depth of a near-antipodal pair

The conclusion concerns *horizontal pin differences* at two sides of a
rectangle of marked low pairs. No comparison of physical and residue points,
and no static counting axiom. Multiplicative valuations keep zero defects
(including exact diameters) honest.
-/
namespace Research104.PlaceShort
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]

structure Low (K : Type*) where
  x : K
  y : K

/-- Normalize by the horizontal chord; it is a unit in a signed packet. -/
def err (p q : Low K) : K := q.y - p.y - 4 / (q.x-p.x)

/-- In a unit mark the normalized error is quadratic in the midpoint defect. -/
theorem bar_err {p q : Low K} {z w : K}
    (hp : (z-p.x)*(w-p.y)=1) (hq : (z-q.x)*(w-q.y)=1) (h : q.x-p.x ≠ 0) :
    err p q = -(2*z-p.x-q.x)^2 / ((z-p.x)*(z-q.x)*(q.x-p.x)) := by
  have ha : z-p.x ≠ 0 := fun hz => by simp [hz] at hp
  have hb : z-q.x ≠ 0 := fun hz => by simp [hz] at hq
  have ha' : w-p.y = 1/(z-p.x) := (eq_div_iff ha).mpr ((mul_comm ..).trans hp)
  have hb' : w-q.y = 1/(z-q.x) := (eq_div_iff hb).mpr ((mul_comm ..).trans hq)
  unfold err
  rw [show q.y-p.y=(w-p.y)-(w-q.y) by ring,ha',hb']
  field_simp [ha,hb,h]; ring

theorem val_bar_err (v : Valuation K Γ) {p q : Low K} {z w : K}
    (hp : (z-p.x)*(w-p.y)=1) (hq : (z-q.x)*(w-q.y)=1)
    (ha : v (z-p.x)=1) (hb : v (z-q.x)=1) (hc : v (q.x-p.x)=1) :
    v (err p q) = v (2*z-p.x-q.x)^2 := by
  rw [bar_err hp hq (v.ne_zero_iff.mp (hc.trans_ne one_ne_zero)), map_div₀, v.map_neg,
    v.map_pow, v.map_mul, v.map_mul, ha, hb, hc, one_mul, one_mul, div_one]

/-- The vertical pin coordinates telescope exactly. -/
theorem rectangle_err (p P q Q : Low K)
    (h : q.x-p.x ≠ 0) (i : q.x-P.x ≠ 0) (j : Q.x-p.x ≠ 0) (k : Q.x-P.x ≠ 0) :
    err p q - err P q - err p Q + err P Q =
    4*(p.x-P.x)*(q.x-Q.x)*(q.x+Q.x-p.x-P.x) /
      ((q.x-p.x)*(q.x-P.x)*(Q.x-p.x)*(Q.x-P.x)) := by
  unfold err
  field_simp [h,i,j,k]; ring

/-- Unit gap hypotheses hold in any single packet of opposite nonzero
residues in residue characteristic different from two. -/
theorem rectangle_price (v : Valuation K Γ) (p P q Q : Low K) (rho : Γ)
    (unit4 : v 4=1) (unitSum : v (q.x+Q.x-p.x-P.x)=1)
    (h : v (q.x-p.x)=1) (i : v (q.x-P.x)=1) (j : v (Q.x-p.x)=1) (k : v (Q.x-P.x)=1)
    (ee : v (err p q) ≤ rho^2) (Ee : v (err P q) ≤ rho^2)
    (eE : v (err p Q) ≤ rho^2) (EE : v (err P Q) ≤ rho^2) :
    v (p.x-P.x) * v (q.x-Q.x) ≤ rho^2 := by
  have hn {s : K} (hs : v s=1) : s ≠ 0 := v.ne_zero_iff.mp (hs.trans_ne one_ne_zero)
  have H := v.map_add_le (v.map_sub_le (v.map_sub_le ee Ee) eE) EE
  rw [rectangle_err p P q Q (hn h) (hn i) (hn j) (hn k)] at H
  simpa only [map_div₀,v.map_mul,unit4,unitSum,h,i,j,k,one_mul,mul_one,div_one] using H

/-- Either a strict reference on one side, or *both* pin tags equal the
corner defect. Strictness on one side alone cannot be forced. -/
theorem reference_alternative {s t rho : Γ} (hr : 0 < rho) (h : s*t ≤ rho^2) :
    s < rho ∨ t < rho ∨ (s = rho ∧ t = rho) := by
  rw [pow_two] at h
  rcases lt_or_ge s rho with hs | hs
  · exact Or.inl hs
  rcases lt_or_ge t rho with ht | ht
  · exact Or.inr (Or.inl ht)
  refine Or.inr (Or.inr ⟨le_antisymm ?_ hs,le_antisymm ?_ ht⟩)
  · by_contra! H
    exact (not_lt_of_ge h) ((mul_lt_mul_of_pos_right H hr).trans_le
      (mul_le_mul_of_nonneg_left ht zero_le))
  · by_contra! H
    exact (not_lt_of_ge h) ((mul_lt_mul_of_pos_left H hr).trans_le
      (mul_le_mul_of_nonneg_right hs zero_le))

/-- An actual corner, not four privately postulated chord prices. -/
structure Corner (p q : Low K) where
  z : K
  w : K
  left : (z-p.x)*(w-p.y)=1
  right : (z-q.x)*(w-q.y)=1

def Corner.defect {p q : Low K} (h : Corner p q) : K := 2*h.z-p.x-q.x

def Corner.Units {p q : Low K} (h : Corner p q) (v : Valuation K Γ) : Prop :=
  v (h.z-p.x)=1 ∧ v (h.z-q.x)=1

/-- One marked rectangle with a maximum multiplicative defect at `e`.
All four denominator units and the mixed-numerator unit follow from just
one unit gap and intracluster closeness; no division by any defect. -/
theorem marked_reference (v : Valuation K Γ) {p P q Q : Low K}
    (e : Corner p q) (f : Corner P q) (g : Corner p Q) (h : Corner P Q)
    (eu : e.Units v) (fu : f.Units v) (gu : g.Units v) (hu : h.Units v)
    (two : v 2=1) (pq : v (q.x-p.x)=1)
    (cp : v (P.x-p.x)<1) (cq : v (Q.x-q.x)<1)
    (domF : v f.defect ≤ v e.defect) (domG : v g.defect ≤ v e.defect)
    (domH : v h.defect ≤ v e.defect) (ne : e.defect ≠ 0) :
    v (p.x-P.x) < v e.defect ∨ v (q.x-Q.x) < v e.defect ∨
      (v (p.x-P.x) = v e.defect ∧ v (q.x-Q.x) = v e.defect) := by
  have rq : v (q.x-P.x)=1 := by
    rw [show q.x-P.x=(q.x-p.x)-(P.x-p.x) by ring, v.map_sub_eq_of_lt_left (pq ▸ cp), pq]
  have pQ : v (Q.x-p.x)=1 := by
    rw [show Q.x-p.x=(q.x-p.x)+(Q.x-q.x) by ring, v.map_add_eq_of_lt_left (pq ▸ cq), pq]
  have PQ : v (Q.x-P.x)=1 := by
    rw [show Q.x-P.x=(Q.x-p.x)-(P.x-p.x) by ring, v.map_sub_eq_of_lt_left (pQ ▸ cp), pQ]
  have dt : v (2*(q.x-p.x))=1 := by rw [v.map_mul,two,pq,one_mul]
  have us : v (q.x+Q.x-p.x-P.x)=1 := by
    rw [show q.x+Q.x-p.x-P.x=2*(q.x-p.x)+((Q.x-q.x)-(P.x-p.x)) by ring,
      v.map_add_eq_of_lt_left (dt ▸ v.map_sub_lt cq cp),dt]
  have four : v 4=1 := by rw [show (4:K)=2*2 by ring,v.map_mul,two,one_mul]
  have price {a b : Low K} (i : Corner a b) (iu : i.Units v) (di : v (b.x-a.x)=1)
      (dm : v i.defect ≤ v e.defect) : v (err a b) ≤ v e.defect ^ 2 := by
    rw [val_bar_err v i.left i.right iu.1 iu.2 di]
    exact pow_le_pow_left₀ zero_le dm 2
  exact reference_alternative (zero_lt_iff.mpr (v.ne_zero_iff.mpr ne))
    (rectangle_price v _ _ _ _ _ four us pq rq pQ PQ (price e eu pq le_rfl)
      (price f fu rq domF) (price g gu pQ domG) (price h hu PQ domH))

/-- Reciprocal shear about an anchor `a`, up to the irrelevant constant
ordinate of the moving pin `b`. Its second center is `(a+b)/2`. -/
def bend (a b z : K) : K := 1/(z-b) - 1/(z-a)

theorem bend_secant (a b z u : K)
    (ha : z-a ≠ 0) (hb : z-b ≠ 0) (hc : u-a ≠ 0) (hd : u-b ≠ 0) :
    bend a b z - bend a b u = (z-u)*(a-b)*(z+u-a-b) /
        ((z-a)*(z-b)*(u-a)*(u-b)) := by
  unfold bend; field_simp [ha,hb,hc,hd]; ring

/-- The two-point identity also controls contacts arbitrarily far below the
first nonzero jet. No truncation followed by division. -/
theorem val_bend (v : Valuation K Γ) {a b z u : K}
    (ha : v (z-a)=1) (hb : v (z-b)=1) (hc : v (u-a)=1) (hd : v (u-b)=1) :
    v (bend a b z-bend a b u) = v (z-u)*v (a-b)*v (z+u-a-b) := by
  have hn {s : K} (hs : v s=1) : s ≠ 0 := v.ne_zero_iff.mp (hs.trans_ne one_ne_zero)
  rw [bend_secant a b z u (hn ha) (hn hb) (hn hc) (hn hd)]
  simp only [map_div₀,v.map_mul,ha,hb,hc,hd,one_mul,div_one]

end Research104.PlaceShort
