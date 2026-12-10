import Submission.E101.Field.GaugePoly

/-! # From four symbols on one pencil to a common quadratic factor

`A` and `B` are the two feature witnesses at this row only. Four distinct
roots kill a *cubic*, including its leading coefficient. The resulting
covector is also recovered from **one named wire** without `A` or `B`.
-/

namespace E101.Gauge.QPoly
open Matrix Polynomial
noncomputable section
variable {b : ℕ} {P : QPoly b} {A B : Vec b}

private theorem cubic_four {v : Fin 4 → ℝ} (hv : Function.Injective v) {a b c d : ℝ}
    (h : ∀ i, a + b*v i + c*(v i)^2 + d*(v i)^3 = 0) : a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  let f : ℝ[X] := C a + C b*X + C c*X^2 + C d*X^3
  have hf : f = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero f hv (fun i => by simpa [f] using h i) (by
    change f.natDegree < 4
    apply Nat.lt_succ_of_le
    dsimp only [f]; compute_degree)
  have H (n : ℕ) := congrArg (fun p : ℝ[X] => p.coeff n) hf
  exact ⟨by simpa [f,coeff_C_mul_X_pow] using H 0, by simpa [f,coeff_C_mul_X_pow] using H 1,
    by simpa [f,coeff_C_mul_X_pow] using H 2, by simpa [f,coeff_C_mul_X_pow] using H 3⟩

/-- The homogeneous coefficient tests for `(A·F,B·F)` to be projective. -/
structure RowCoeffs (P : QPoly b) (A B : Vec b) : Prop where
  zero_tt : B ⬝ᵥ P 3 = 0
  mixed_t : B ⬝ᵥ P 4 = A ⬝ᵥ P 3
  mixed_y : A ⬝ᵥ P 4 = B ⬝ᵥ P 5
  zero_yy : A ⬝ᵥ P 5 = 0

theorem rowCoeffs_of_four {v : Fin 4 → ℝ} (hv : Function.Injective v) {z : Fin 4 → Vec b}
    (aff : ∀ i, z i = B - v i • A) (sym : ∀ i, P.symbol (v i) (z i) = 0) : RowCoeffs P A B := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := cubic_four (a := B ⬝ᵥ P 3) (b := B ⬝ᵥ P 4 - A ⬝ᵥ P 3)
    (c := B ⬝ᵥ P 5 - A ⬝ᵥ P 4) (d := -(A ⬝ᵥ P 5)) hv (fun i => by
      have h := sym i
      rw [aff i] at h
      simp only [symbol,sub_dotProduct,smul_dotProduct,smul_eq_mul] at h
      linear_combination h)
  exact ⟨h₀,sub_eq_zero.mp h₁,(sub_eq_zero.mp h₂).symm,neg_eq_zero.mp h₃⟩

def siteL (P : QPoly b) (A B : Vec b) : Plane := (A ⬝ᵥ P 3, B ⬝ᵥ P 5)

/-- The row symbol vanishes at **all** real velocities. -/
theorem RowCoeffs.symbol_all (H : RowCoeffs P A B) (u : ℝ) : P.symbol u (B-u • A) = 0 := by
  simp only [symbol,sub_dotProduct,smul_dotProduct,smul_eq_mul,H.zero_tt,H.mixed_t,H.mixed_y,H.zero_yy]; ring

/-- The homogeneous normal at the pencil has its geometric linear factor
and a *common* second factor. Both the direction and `q` are arbitrary. -/
theorem RowCoeffs.factor (H : RowCoeffs P A B) (u : ℝ) (q : Plane) :
    (B-u • A) ⬝ᵥ P.quad q = (q.2-u*q.1)*((P.siteL A B).1*q.1+(P.siteL A B).2*q.2) := by
  simp only [siteL,quad,dotProduct_add,dotProduct_smul,sub_dotProduct,smul_dotProduct,smul_eq_mul,
    H.zero_tt,H.mixed_t,H.mixed_y,H.zero_yy]; ring

/-- Full projective normal form of `Zᵖ=(A·F,B·F)` in the original chart.
The covector of its radial quadratic term is the explicit `siteL`. -/
theorem RowCoeffs.projective (H : RowCoeffs P A B) :
    ∃ (e : Plane) (M : Plane →ₗ[ℝ] Plane), ∀ q, (A ⬝ᵥ P.eval q, B ⬝ᵥ P.eval q) =
      e + M q + ((P.siteL A B).1*q.1 + (P.siteL A B).2*q.2) • q := by
  let f (z : Vec b) : Plane →ₗ[ℝ] ℝ :=
    (z ⬝ᵥ P 1) • LinearMap.fst ℝ ℝ ℝ + (z ⬝ᵥ P 2) • LinearMap.snd ℝ ℝ ℝ
  refine ⟨(A ⬝ᵥ P 0,B ⬝ᵥ P 0),(f A).prod (f B),fun q => ?_⟩
  apply Prod.ext <;>
    simp [f,eval,quad,siteL,dotProduct_add,dotProduct_smul,H.zero_tt,H.mixed_t,H.mixed_y,H.zero_yy] <;> ring

/-- Coefficient form of cancelling `y-vt`. In particular different row
witnesses at either end of a wire cannot change its second factor. -/
theorem RowCoeffs.wireL_eq (H : RowCoeffs P A B) {z : Vec b} {v : ℝ} (aff : z = B-v • A) :
    P.wireL v z = P.siteL A B := by
  rw [aff]; apply Prod.ext <;>
    simp [wireL,siteL,sub_dotProduct,smul_dotProduct,H.zero_yy,H.mixed_t,H.mixed_y]

/-- The quadratic coefficient of the row's *angular* motion polynomial. -/
def siteC (P : QPoly b) (A B : Vec b) (t : ℝ) : ℝ := -(A ⬝ᵥ P 2) - t*(P.siteL A B).2

/-- A scalar per wire, not per flag or ordered comparison. -/
def wireS (P : QPoly b) (h v : ℝ) (z : Vec b) : ℝ := -(z ⬝ᵥ P 2) - h*(P.wireL v z).2

/-- At a true incidence, **one** quadratic in the velocity gives the slopes
on this row. The row coefficients do not depend on the role. -/
theorem RowCoeffs.slope_eq (H : RowCoeffs P A B) {h v : ℝ} {z : Vec b} {p : Plane}
    (aff : z = B-v • A) (inc : p.2 = h+v*p.1) :
    P.slope h v z = (B ⬝ᵥ P 1 + p.2*(P.siteL A B).1) +
      (B ⬝ᵥ P 2 - A ⬝ᵥ P 1 + p.2*(P.siteL A B).2 - p.1*(P.siteL A B).1)*v + P.siteC A B p.1*v^2 := by
  rw [slope,H.wireL_eq aff,aff,inc]; simp only [siteC,sub_dotProduct,smul_dotProduct,smul_eq_mul]; ring

theorem RowCoeffs.wireS_eq (H : RowCoeffs P A B) {h v : ℝ} {z : Vec b} {p : Plane}
    (aff : z = B-v • A) (inc : p.2 = h+v*p.1) :
    P.wireS h v z = -(B ⬝ᵥ P 2) - p.2*(P.siteL A B).2 - P.siteC A B p.1*v := by
  rw [wireS,H.wireL_eq aff,aff,inc]; simp only [siteC,sub_dotProduct,smul_dotProduct,smul_eq_mul]; ring

private theorem secant (k d c x y : ℝ) (ne : x ≠ y) :
    ((k+d*x+c*x^2)-(k+d*y+c*y^2))/(x-y) = d+c*(x+y) := by
  field_simp [sub_ne_zero.mpr ne]; ring

/-- Difference of divided differences, with the sign of the *oriented*
comparison `i→j;k` of `Critical.ComparisonCycle`. -/
theorem RowCoeffs.comparison (H : RowCoeffs P A B) {p : Plane} {h v : Fin 4 → ℝ} {z : Fin 4 → Vec b}
    (aff : ∀ i, z i = B-v i • A) (inc : ∀ i, p.2 = h i+v i*p.1) (i j k : Fin 4)
    (hi : v i ≠ v k) (hj : v j ≠ v k) :
    let a := fun o => P.slope (h o) (v o) (z o)
    let s := fun o => P.wireS (h o) (v o) (z o)
    ((a i-a k)/(v i-v k) - (a j-a k)/(v j-v k) = P.siteC A B p.1*(v i-v j)) ∧
      s j-s i = P.siteC A B p.1*(v i-v j) := by
  dsimp only
  constructor
  · simp_rw [fun o => H.slope_eq (aff o) (inc o)]
    rw [secant _ _ _ _ _ hi,secant _ _ _ _ _ hj]; ring
  · rw [H.wireS_eq (aff j) (inc j), H.wireS_eq (aff i) (inc i)]; ring

end
end E101.Gauge.QPoly
