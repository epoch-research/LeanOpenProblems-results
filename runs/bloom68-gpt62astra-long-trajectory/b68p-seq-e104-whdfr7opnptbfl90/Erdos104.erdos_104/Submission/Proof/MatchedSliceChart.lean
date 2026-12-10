import Submission.Proof.HeightCalibrateFrame
import Mathlib.Algebra.MvPolynomial.CommRing

/-! Input format. A coordinate is a numerator and a denominator in the
*original seeds*. A bar certificate is membership of its explicit cleared
row in the radical of the supplied row ideal; inclusion as a row suffices.
No certificate is requested on a function field, sheet, or real locus. -/
namespace Audit104.MatchedSlice
noncomputable section
open MvPolynomial HeightCalibrate
open scoped ComplexConjugate

abbrev Row (b : ℕ) (k : Type*) [CommSemiring k] := MvPolynomial (Fin b) k

structure Fraction (b : ℕ) (k : Type*) [CommSemiring k] where
  num : Row b k
  den : Row b k

namespace Fraction
variable {k L : Type*} [Field k] [Field L] {b : ℕ}

def value (r : Fraction b k) (v : Row b k →+* L) : L := v r.num / v r.den

def atSeed [Algebra k L] (r : Fraction b k) (s : Fin b → L) : L := r.value (aeval s).toRingHom

def regular [Algebra k L] (r : Fraction b k) (s : Fin b → L) : Prop := aeval s r.den ≠ 0

/-- Difference before dividing. -/
def diff (r t : Fraction b k) : Fraction b k := ⟨r.num*t.den-t.num*r.den,r.den*t.den⟩

def poly (p : Row b k) : Fraction b k := ⟨p,1⟩

theorem value_diff (r t : Fraction b k) (v : Row b k →+* L) (hr : v r.den ≠ 0) (ht : v t.den ≠ 0) :
    (r.diff t).value v = r.value v - t.value v := by
  simp only [diff,value,map_sub,map_mul]; field_simp

end Fraction

/-- Both split coordinates can have nonconstant denominators. -/
abbrev Split (b : ℕ) (k : Type*) [Field k] := Pt (Fraction b k)

namespace Split
variable {b : ℕ} {k : Type*} [Field k]

def point {L : Type*} [Field L] (p : Split b k) (v : Row b k →+* L) : Pt L :=
  ⟨p.x.value v,p.y.value v⟩

structure Fits [Algebra k ℂ] (p : Split b k) (s : Fin b → ℂ) (z : ℂ) : Prop where
  xden : p.x.regular s
  yden : p.y.regular s
  xval : p.x.atSeed s = z
  yval : p.y.atSeed s = conj z

def barRow (p q : Split b k) : Row b k :=
  let u := p.x.diff q.x; let v := p.y.diff q.y
  u.num*v.num-u.den*v.den

/-- This is the actual split unit equation, not a residue equation. -/
theorem bar_iff {L : Type*} [Field L] (p q : Split b k) (v : Row b k →+* L)
    (px : v p.x.den ≠ 0) (py : v p.y.den ≠ 0) (qx : v q.x.den ≠ 0) (qy : v q.y.den ≠ 0) :
    v (barRow p q) = 0 ↔ HeightCalibrate.D (point p v) (point q v) = 1 := by
  change _ ↔ (p.x.value v - q.x.value v)*(p.y.value v-q.y.value v) = 1
  rw [← Fraction.value_diff _ _ _ px qx,← Fraction.value_diff _ _ _ py qy]
  have hu : v (p.x.diff q.x).den ≠ 0 := by simpa only [Fraction.diff,map_mul] using mul_ne_zero px qx
  have hw : v (p.y.diff q.y).den ≠ 0 := by simpa only [Fraction.diff,map_mul] using mul_ne_zero py qy
  rw [barRow,map_sub,map_mul,map_mul,sub_eq_zero,Fraction.value,Fraction.value,div_mul_div_comm,
    div_eq_iff (mul_ne_zero hu hw),one_mul]

end Split

/-- Data in a bounded-degree seed presentation. Use `Chart.row_mem` if a
cleared bar is literally one of the supplied rows. The equations need not
generate the ideal of all relations of the physical point. -/
structure Chart {k : Type*} [Field k] [Algebra k ℂ] {b : ℕ} {ι I E : Type*}
    (s : Fin b → ℂ) (f : ι → Row b k) (pos : I → ℂ) (center : E → ℂ) (edge : I → E → Prop) where
  pin : I → Split b k
  site : E → Split b k
  pin_fits : ∀ i, Split.Fits (pin i) s (pos i)
  site_fits : ∀ e, Split.Fits (site e) s (center e)
  bar_mem : ∀ i e, edge i e → Split.barRow (pin i) (site e) ∈ (Ideal.span (Set.range f)).radical

theorem Chart.row_mem {R ι : Type*} [CommRing R] (f : ι → R) {p : R} (hp : p ∈ Set.range f) :
    p ∈ (Ideal.span (Set.range f)).radical := Ideal.le_radical (Ideal.subset_span hp)

end
end Audit104.MatchedSlice
