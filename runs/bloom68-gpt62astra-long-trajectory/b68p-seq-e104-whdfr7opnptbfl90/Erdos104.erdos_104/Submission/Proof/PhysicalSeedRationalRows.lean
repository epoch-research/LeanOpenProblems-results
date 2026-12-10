import Submission.Proof.PhysicalSeedRows

/-! The split output change uses `I`, but even the literal cleared split bar
polynomials are base changes of rational Cartesian rows. Exhibit their ℚ
sources; degree does not grow under the Gaussian display. -/
namespace Audit104.PhysicalSeed
noncomputable section
open MatchedSlice MvPolynomial HeightCalibrate Physical
open scoped Classical Audit104.MatchedSlice
variable {b : ℕ}

def commonDen (p : Cartesian b) := (p false).den*(p true).den
def commonX (p : Cartesian b) := (p false).num*(p true).den
def commonY (p : Cartesian b) := (p true).num*(p false).den

def cartBarRow (p q : Cartesian b) : Row b ℚ :=
  (commonX p*commonDen q-commonX q*commonDen p)^2 + (commonY p*commonDen q-commonY q*commonDen p)^2 -
    (commonDen p*commonDen q)^2

private theorem minusI_sq : (ii:Gaussian)^2 = -1 := Subtype.ext Complex.I_sq
private theorem plus_times_minus {R : Type*} [CommRing R] (x y z w t a d : R) (ht : t^2= -1) :
    ((x+t*y)*d-(z+t*w)*a)*((x+ -t*y)*d-(z+ -t*w)*a) = (x*d-z*a)^2+(y*d-w*a)^2 := by
  calc _ = (x*d-z*a)^2 - t^2*(y*d-w*a)^2 := by ring
       _ = _ := by rw [ht]; ring

theorem split_bar_rational (p q : Cartesian b) : Split.barRow (split p) (split q) = extend (cartBarRow p q) := by
  have ht : (MvPolynomial.C ii : Row b Gaussian)^2 = -1 := by rw [← map_pow,minusI_sq,map_neg,map_one]
  simp only [Split.barRow,Fraction.diff,split,mix,extendFrac,cartBarRow,extend,commonDen,commonX,commonY,
    map_mul,map_sub,map_add,map_pow,map_neg]
  rw [plus_times_minus _ _ _ _ _ _ _ ht,pow_two]
  ring

namespace Programs
variable {U : MesoPack.Table} {A : Slotted U} {C : Finset U.sites} {S : Finset ℂ} {o : U.sites} {B : ℕ}
variable (P : Programs A C o S B)

def rowsQ : Index A C S → Row (arity S) ℚ
  | .inl v => cartBarRow (P.pin v.val.1) (P.site v.val.2.val)
  | .inr j => let c := P.pin (labels S j).1 (labels S j).2; c.num - X j*c.den

theorem rows_from_Q (j : Index A C S) : P.rows j = extend (P.rowsQ j) := by
  cases j with
  | inl v => exact split_bar_rational ..
  | inr j => simp [rows,projection,Fraction.diff,extendFrac,variableFrac,Fraction.poly,rowsQ,extend]

theorem rational_system (j : Index A C S) : aeval (tuple (S := S) (A := A) (o := o)) (P.rowsQ j) = 0 ∧
    (P.rowsQ j).totalDegree ≤ rowCost B := by
  have h := P.solves j; have d := P.degree j; rw [P.rows_from_Q,read_extend] at h
  rw [P.rows_from_Q] at d
  have eq : (extend (P.rowsQ j)).totalDegree = (P.rowsQ j).totalDegree := by
    unfold totalDegree; rw [support_map_of_injective _ (algebraMap ℚ Gaussian).injective]
  exact ⟨h,eq ▸ d⟩

end Programs
end
end Audit104.PhysicalSeed
