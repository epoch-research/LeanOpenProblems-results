import Submission.Proof.MinorExtractRank

/-! # Generic readings: transfer open tests, not complex constants
The variables are split *entries*, including every anchor/row/site used in a
test. The coefficient ring of a transferable test is ℚ. A one- or two-step
reading need not specialize all elements of the field, let alone identify its
constant field with the complex numbers. -/
namespace MinorExtract
open MixedMinor MvPolynomial Finset Matrix
open scoped Classical
noncomputable section
variable {σ K L F : Type*} [Field K] [CharZero K] [Field L] [CharZero L] [Field F] [CharZero F]

abbrev testAt (x : σ → K) := eval₂Hom (Rat.castHom K) x

def Generic (x : σ → K) (y : σ → F) : Prop := ∀ p : MvPolynomial σ ℚ, testAt x p ≠ 0 → testAt y p ≠ 0

theorem Generic.trans {x : σ → K} {z : σ → L} {y : σ → F} (a : Generic x z) (b : Generic z y) : Generic x y :=
  fun p h => b p (a p h)

theorem Generic.det {x : σ → K} {y : σ → F} (gen : Generic x y) {J : Type*} [Fintype J] [DecidableEq J]
    (P : Matrix J J (MvPolynomial σ ℚ)) (h : ((testAt x).mapMatrix P).det ≠ 0) : ((testAt y).mapMatrix P).det ≠ 0 := by
  rw [← RingHom.map_det] at h ⊢; exact gen P.det h

def quotMatrix {J : Type*} (x : σ → K) (P Q : Matrix J J (MvPolynomial σ ℚ)) : Matrix J J K :=
  Matrix.of fun i j => testAt x (P i j) / testAt x (Q i j)

private def productDen {J : Type*} [Fintype J] (Q : Matrix J J (MvPolynomial σ ℚ)) := ∏ a : J × J, Q a.1 a.2
private def cleared {J : Type*} [Fintype J] [DecidableEq J] (P Q : Matrix J J (MvPolynomial σ ℚ)) :=
  Matrix.of fun i j => P i j * ∏ a ∈ (univ.erase (i,j)), Q a.1 a.2
private theorem read_cleared {J : Type*} [Fintype J] [DecidableEq J] (z : σ → K) (P Q : Matrix J J (MvPolynomial σ ℚ))
    (hn : ∀ i j, testAt z (Q i j) ≠ 0) : (testAt z).mapMatrix (cleared P Q) = testAt z (productDen Q) • quotMatrix z P Q := by
  ext i j; change testAt z (P i j * _) = testAt z (productDen Q) * (testAt z (P i j)/testAt z (Q i j))
  rw [show productDen Q = _ from (prod_erase_mul univ (fun a : J × J => Q a.1 a.2) (mem_univ (i,j))).symm,map_mul,map_mul]
  dsimp only; field_simp [hn i j]; rw [mul_div_cancel_right₀ _ (hn i j)]

/-- A guarded rational determinant, even with different denominators in every
entry. Both numerator and denominator tests are over ℚ in the *joint* tuple. -/
theorem Generic.quotient_det {x : σ → K} {y : σ → F} (gen : Generic x y) {J : Type*} [Fintype J] [DecidableEq J]
    (P Q : Matrix J J (MvPolynomial σ ℚ)) (den : ∀ i j, testAt x (Q i j) ≠ 0)
    (nd : (quotMatrix x P Q).det ≠ 0) : (quotMatrix y P Q).det ≠ 0 := by
  have dn : testAt x (productDen Q) ≠ 0 := by rw [productDen,map_prod]; exact prod_ne_zero_iff.mpr fun a _ => den a.1 a.2
  have hi := gen.det (cleared P Q) (by rw [read_cleared x P Q den,Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ dn) nd)
  rw [read_cleared y P Q (fun i j => gen _ (den i j)),Matrix.det_smul] at hi; exact right_ne_zero_of_mul hi

private theorem clear_rat (p : MvPolynomial σ ℚ) : ∃ n : ℕ, 0 < n ∧ ∃ q : MvPolynomial σ ℤ,
    map (Int.castRingHom ℚ) q = C (n:ℚ)*p := by
  induction p using MvPolynomial.induction_on' with
  | monomial m a =>
    refine ⟨a.den,a.den_pos,monomial m a.num,?_⟩; rw [map_monomial,C_mul_monomial]; congr 1
    exact ((div_eq_iff (Nat.cast_ne_zero.mpr a.den_pos.ne')).mp a.num_div_den).trans (mul_comm ..)
  | add p r hp hr =>
    obtain ⟨a,ap,q,hq⟩ := hp; obtain ⟨b,bp,t,ht⟩ := hr
    refine ⟨a*b,Nat.mul_pos ap bp,C (b:ℤ)*q+C (a:ℤ)*t,?_⟩
    simp only [map_add,map_mul,hq,ht,map_natCast,Nat.cast_mul]; ring

private theorem read_clear {R : Type*} [CommRing R] (f : R →+* K) (v : σ → R) (p : MvPolynomial σ ℚ)
    (n : ℕ) (q : MvPolynomial σ ℤ) (eq : map (Int.castRingHom ℚ) q = C (n:ℚ)*p) :
    f (eval₂Hom (Int.castRingHom R) v q) = (n:K)*testAt (f ∘ v) p := by
  have h := congrArg (testAt (f ∘ v)) eq; rw [eval₂Hom_map_hom,map_mul,eval₂Hom_C,map_natCast] at h
  rw [map_eval₂Hom,RingHom.ext_int (f.comp _) ((Rat.castHom K).comp (Int.castRingHom ℚ))]; exact h

/-- Regular specialization on just a subring (which need not contain ℚ).
Clearing the finite coefficient denominators suffices. -/
theorem generic_of_regular (R : Subring F) (ev : R →+* K) (v : σ → R) : Generic (ev ∘ v) (R.subtype ∘ v) := by
  intro p good zero
  obtain ⟨n,np,q,eq⟩ := clear_rat p
  let a := eval₂Hom (Int.castRingHom R) v q
  have z : a = 0 := R.subtype_injective (by rw [show R.subtype a = _ from read_clear R.subtype v p n q eq,zero,mul_zero,map_zero])
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr np.ne') good) ((read_clear ev v p n q eq).symm.trans ((congrArg ev z).trans ev.map_zero))

/-- Coordinate variables range over sites as well as pins. No fitted wall
coefficient is a variable to be frozen or transported as a constant. -/
abbrev Slot (I E : Type*) := (I ⊕ E) × Fin 2

def tuple {I E R : Type*} (pin : I → Pt R) (site : E → Pt R) (v : Slot I E) : R :=
  let p := Sum.elim pin site v.1
  ![p.1,p.2] v.2

variable {I E : Type*}

private def rankPoly {d : ℕ} (r : Index d → I) : Matrix (Index d) (Index d) (MvPolynomial (Slot I E) ℚ) :=
  evaluation fun i => (X (.inl (r i),0),X (.inl (r i),1))
private theorem read_rank {d : ℕ} (r : Index d → I) (p : I → Pt K) (s : E → Pt K) :
    (testAt (tuple p s)).mapMatrix (rankPoly r) = evaluation (p ∘ r) := by
  ext i j; change testAt _ (_^_ * _^_) = _; simp [testAt,tuple,evaluation,vec]

/-- Lift the full evaluation determinant. All of its coefficients and entries
are constructed from the selected row coordinates, not numerical constants. -/
theorem generic_rank {lo : I → Pt K} {ls : E → Pt K} {up : I → Pt F} {us : E → Pt F}
    (gen : Generic (tuple lo ls) (tuple up us)) {d : ℕ} (r : Index d → I)
    (nd : (evaluation (lo ∘ r)).det ≠ 0) : LinearIndependent F (monomialColumn (up ∘ r) (d := d)) := by
  apply full_columns; rw [← read_rank r up us]; exact gen.det _ (by rwa [read_rank])

end
end MinorExtract
