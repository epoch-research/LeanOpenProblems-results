import Submission.SheetCells104

/-! # The actual four two-radical sheets of a real lens twin -/
noncomputable section
open Set MvPolynomial RadicalSub104 Erdos104.RadicalSign
namespace Erdos104.TwinCarrier

def dist2 (x y : Point) : ℝ := (x 0-y 0)^2+(x 1-y 1)^2

theorem dist2_pos {x y : Point} (h : x ≠ y) : 0 < dist2 x y := by
  by_contra! hn
  unfold dist2 at hn
  apply h
  funext i
  fin_cases i
  · exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero (show (x 0-y 0)^2=0 by linarith only [hn, sq_nonneg (x 0-y 0), sq_nonneg (x 1-y 1)]))
  · exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero (show (x 1-y 1)^2=0 by linarith only [hn, sq_nonneg (x 0-y 0), sq_nonneg (x 1-y 1)]))

def D (c : Point) : Poly := (X 0-C (c 0))^2+(X 1-C (c 1))^2

def rot (c : Point) : Fin 2 → Poly := ![-(X 1-C (c 1)), X 0-C (c 0)]

@[simp] theorem eval_D (c x : Point) : eval x (D c) = dist2 x c := by simp [D,dist2]

def R (c : Point) : Poly := D c * (C 4 - D c)
def den (c c' : Point) : Poly := C 2 * (D c * D c')
def numer (c c' : Point) (i : Fin 2) : Four :=
  ![C (c i+c' i)*(D c*D c'), rot c i *D c', rot c' i *D c, 0]

private theorem degree_D (c : Point) : (D c).totalDegree ≤ 2 := by
  have h (i : Fin 2) := totalDegree_sub_C_le (X i : Poly) (c i)
  unfold D
  exact (totalDegree_add ..).trans (max_le ((totalDegree_pow ..).trans (by simpa using Nat.mul_le_mul_left 2 (h 0)))
    ((totalDegree_pow ..).trans (by simpa using Nat.mul_le_mul_left 2 (h 1))))

private theorem degree_rot (c : Point) (i : Fin 2) : (rot c i).totalDegree ≤ 1 := by
  fin_cases i
  · change (-(X 1-C (c 1)) : Poly).totalDegree ≤ 1
    rw [totalDegree_neg]
    exact (totalDegree_sub_C_le ..).trans (le_of_eq (totalDegree_X _))
  · exact (totalDegree_sub_C_le ..).trans (le_of_eq (totalDegree_X _))

theorem degree_R (c : Point) : (R c).totalDegree ≤ 4 := by
  unfold R
  apply (totalDegree_mul ..).trans
  have hd := degree_D c
  exact Nat.add_le_add hd ((totalDegree_sub ..).trans (max_le (by simp) hd))

theorem degree_den (c c' : Point) : (den c c').totalDegree ≤ 4 := by
  unfold den
  exact (totalDegree_mul ..).trans (by simpa only [totalDegree_C, zero_add] using (totalDegree_mul _ _).trans (Nat.add_le_add (degree_D c) (degree_D c')))

theorem degree_numer (c c' : Point) (i : Fin 2) (j : Fin 4) : (numer c c' i j).totalDegree ≤ 4 := by
  fin_cases j
  · change (C _*(D c*D c')).totalDegree ≤ 4
    exact (totalDegree_mul ..).trans (by simpa only [totalDegree_C, zero_add] using (totalDegree_mul _ _).trans (Nat.add_le_add (degree_D c) (degree_D c')))
  · exact (totalDegree_mul ..).trans ((Nat.add_le_add (degree_rot c i) (degree_D c')).trans (by decide))
  · exact (totalDegree_mul ..).trans ((Nat.add_le_add (degree_rot c' i) (degree_D c)).trans (by decide))
  · simp [numer]

/-- Clearing denominators describes the two solutions of the lens centered at `a,c`. -/
theorem lens_param (a c q : Point) (ha : dist2 q a = 1) (hc : dist2 q c = 1) :
    ∃ u : ℝ, u^2=eval a (R c) ∧ ∀ i, (2*q i-a i-c i)*dist2 a c = u * eval a (rot c i) := by
  let x := a 0-c 0
  let y := a 1-c 1
  let X := 2*q 0-a 0-c 0
  let Y := 2*q 1-a 1-c 1
  let u := x*Y-y*X
  have dot : x*X+y*Y=0 := by dsimp [x,y,X,Y]; unfold dist2 at *; linear_combination hc-ha
  have norm : X^2+Y^2+dist2 a c=4 := by dsimp [X,Y]; unfold dist2 at *; linear_combination 2*hc+2*ha
  have lagrange : u^2+(x*X+y*Y)^2=dist2 a c*(X^2+Y^2) := by unfold u dist2 x y; ring
  refine ⟨u, ?_, ?_⟩
  · rw [dot, zero_pow (by decide : 2 ≠ 0), add_zero] at lagrange
    simp only [R,map_mul,map_sub,eval_D,eval_C,lagrange]
    rw [show X^2+Y^2=4-dist2 a c by linarith only [norm]]
  · intro i
    fin_cases i
    · change X * (x^2+y^2) = u * (eval a (-(MvPolynomial.X 1-C (c 1))))
      simp only [map_neg,map_sub,eval_X,eval_C]
      change X*(x^2+y^2) = u * -y
      dsimp only [u]
      linear_combination x * dot
    · change Y * (x^2+y^2) = u * (eval a (MvPolynomial.X 0-C (c 0)))
      simp only [map_sub,eval_X,eval_C]
      change Y*(x^2+y^2) = u*x
      dsimp only [u]
      linear_combination y * dot

/-- Evaluated sheet function, parameterized by the two actual twin coordinates. -/
def phi (c c' : Point) (s t : Bool) : Point → Point := sheet (R c) (R c') (den c c') (numer c c') s t

def dom (c c' : Point) : Set Point := domain (R c) (R c') (den c c')

theorem mark_on_sheet {a b c c' q : Point} (hac : a ≠ c) (hac' : a ≠ c')
    (hqa : dist2 q a=1) (hqc : dist2 q c=1) (hqb : dist2 q b=1) (hqc' : dist2 (a+b-q) c'=1) :
    a ∈ dom c c' ∧ ∃ s t : Bool, b = phi c c' s t a := by
  let r := a+b-q
  have hra : dist2 r a = 1 := by unfold dist2 at *; dsimp [r]; linear_combination hqb
  obtain ⟨u,hu,hu'⟩ := lens_param a c q hqa hqc
  obtain ⟨v,hv,hv'⟩ := lens_param a c' r hra hqc'
  obtain ⟨s,hs⟩ := exists_root hu
  obtain ⟨t,ht⟩ := exists_root hv
  have hden : 0 < eval a (den c c') := by simp only [den,map_mul,eval_C,eval_D]; positivity [dist2_pos hac,dist2_pos hac']
  refine ⟨⟨hu ▸ sq_nonneg u, hv ▸ sq_nonneg v, hden⟩, s, t, ?_⟩
  funext i
  change b i = value (numer c c' i) a _ _ / eval a (den c c')
  apply (eq_div_iff hden.ne').mpr
  rw [← hs, ← ht]
  simp [value, numer, den]
  have hv'' := hv' i
  change (2*(a i+b i-q i)-a i-c' i)*dist2 a c' = _ at hv''
  linear_combination (dist2 a c') * (hu' i) + (dist2 a c)*hv''

/-- One explicit lens solution at a specified square root. -/
def site (a c : Point) (u : ℝ) : Point := fun i => (a i+c i+u*eval a (rot c i)/dist2 a c)/2

theorem site_unit {a c : Point} {u : ℝ} (hd : dist2 a c ≠ 0) (hu : u^2=eval a (R c)) :
    dist2 (site a c u) a=1 ∧ dist2 (site a c u) c=1 := by
  let d := dist2 a c
  let x := a 0-c 0
  let y := a 1-c 1
  have he : x^2+y^2=d := rfl
  have hnd : d ≠ 0 := hd
  have hu' : u^2=d*(4-d) := by simpa [d,R] using hu
  have hsum (t : ℝ) (ht : t^2=1) :
      ((t*x-u*y/d)/2)^2+((t*y+u*x/d)/2)^2=1 := by
    have e : ((t*x-u*y/d)/2)^2+((t*y+u*x/d)/2)^2 = (t^2*d^2+u^2)*(x^2+y^2)/(4*d^2) := by
      field_simp [hnd]; ring
    rw [e, ht, hu', he]; field_simp [hnd]; ring
  have e0 : eval a (rot c 0)=-y := by simp [rot,y]
  have e1 : eval a (rot c 1)=x := by simp [rot,x]
  constructor
  · unfold dist2
    rw [show site a c u 0 - a 0 = (-1*x-u*y/d)/2 by unfold site x d; rw [e0]; ring,
        show site a c u 1 - a 1 = (-1*y+u*x/d)/2 by unfold site y d; rw [e1]; ring]
    exact hsum (-1) (by norm_num)
  · unfold dist2
    rw [show site a c u 0 - c 0 = (1*x-u*y/d)/2 by unfold site x d; rw [e0]; ring,
        show site a c u 1 - c 1 = (1*y+u*x/d)/2 by unfold site y d; rw [e1]; ring]
    exact hsum 1 (by norm_num)

theorem imagePoint_eq_sites {c c' a : Point} {u v : ℝ} (hd : dist2 a c ≠ 0) (hd' : dist2 a c' ≠ 0) :
    imagePoint (den c c') (numer c c') a u v = site a c u + site a c' v - a := by
  funext i
  simp [imagePoint,value,den,numer,site]
  field_simp [hd,hd']; ring

/-- Symmetry of the carrier: off its two exceptional values every output has at most four inputs. -/
theorem flip {c c' a : Point} (s t : Bool) (ha : a ∈ dom c c')
    (hb : phi c c' s t a ≠ c) (hb' : phi c c' s t a ≠ c') :
    ∃ p q : Bool, a = phi c c' p q (phi c c' s t a) := by
  let b := phi c c' s t a
  let u := root s (eval a (R c))
  let v := root t (eval a (R c'))
  have hu : u^2=eval a (R c) := root_sq s ha.1
  have hv : v^2=eval a (R c') := root_sq t ha.2.1
  have hden := ha.2.2.ne'
  simp only [den, map_mul, eval_C, eval_D, mul_ne_zero_iff] at hden
  let q := site a c u
  let r := site a c' v
  have hqa := site_unit hden.2.1 hu
  have hra := site_unit hden.2.2 hv
  have hvb : b = q+r-a := imagePoint_eq_sites hden.2.1 hden.2.2
  have hqb : dist2 q b=1 := by rw [hvb]; unfold dist2 at *; dsimp; linear_combination hra.1
  have hqr : b+a-q=r := by rw [hvb]; abel
  exact (mark_on_sheet (a := b) (b := a) hb hb' hqb hqa.2 hqa.1 (hqr ▸ hra.2)).2

/-- The fiber of one sheet, restricted to its real domain, over `b ≠ c,c'`. -/
theorem card_fiber_le_four {c c' b : Point} (s t : Bool) (W : Finset Point) (hb : b ≠ c) (hb' : b ≠ c')
    (hw : ∀ x ∈ W, x ∈ dom c c' ∧ phi c c' s t x = b) : W.card ≤ 4 := by
  classical
  let U := Finset.univ.image (fun p : Bool × Bool => phi c c' p.1 p.2 b)
  have hW : W ⊆ U := by
    intro x hx
    obtain ⟨hdom,he⟩ := hw x hx
    obtain ⟨p,q,hpq⟩ := flip s t hdom (he ▸ hb) (he ▸ hb')
    rw [he] at hpq
    exact Finset.mem_image.mpr ⟨(p,q), Finset.mem_univ _, hpq.symm⟩
  exact (Finset.card_le_card hW).trans (Finset.card_image_le.trans_eq (by decide))

end Erdos104.TwinCarrier
