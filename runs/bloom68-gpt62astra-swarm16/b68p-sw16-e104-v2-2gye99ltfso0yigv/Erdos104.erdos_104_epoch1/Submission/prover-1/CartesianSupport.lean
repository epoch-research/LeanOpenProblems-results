import Submission.GaussianPencil

/-! A complex polynomial relation on the conjugate pair supplies a genuine real
Cartesian support, with **no increase at all** in total degree. -/

open MvPolynomial
open Erdos104.Gaussian
open scoped Erdos104.Gaussian

namespace Erdos104.Cartesian

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {ι τ : Type*}

/-- The linear-coordinate substitution does not increase the total degree. -/
lemma totalDegree_bind_linear {k : Type*} [CommSemiring k] (φ : ι → MvPolynomial τ k)
    (h : ∀ i, (φ i).totalDegree ≤ 1) (p : MvPolynomial ι k) :
    (bind₁ φ p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => arg 1; rw [p.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [bind₁_monomial]
  calc
    _ ≤ (C (σ := τ) (coeff m p)).totalDegree + (∏ i ∈ m.support, φ i ^ m i).totalDegree := totalDegree_mul ..
    _ ≤ ∑ i ∈ m.support, (φ i ^ m i).totalDegree := by simpa using totalDegree_finsetProd m.support (fun i ↦ φ i ^ m i)
    _ ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum (fun i _ ↦ (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (h i)))
    _ ≤ _ := le_totalDegree hm

abbrev P (k : Type*) [CommRing k] := MvPolynomial (Fin 2) k

private noncomputable def shift (R : Type*) [CommRing R] : Fin 2 → P (G R) :=
  ![X 0 + C QuadraticAlgebra.omega * X 1,X 0 - C QuadraticAlgebra.omega * X 1]

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem deg_shift (i : Fin 2) : (shift R i).totalDegree ≤ 1 := by
  have hi : (C (QuadraticAlgebra.omega : G R) * (X (1:Fin 2))).totalDegree ≤ 1 := by
    simpa using totalDegree_mul (C (QuadraticAlgebra.omega : G R)) (X (1:Fin 2))
  have hx : (X (0:Fin 2) : P (G R)).totalDegree ≤ 1 := by simp
  fin_cases i
  · exact (totalDegree_add ..).trans (max_le hx hi)
  · exact (totalDegree_sub ..).trans (max_le hx hi)

omit [LinearOrder R] [IsStrictOrderedRing R] in
private lemma eval_shift (a b : G R) (p : P (G R)) :
    eval ![a,b] (bind₁ (shift R) p) =
    eval ![a+QuadraticAlgebra.omega*b,a-QuadraticAlgebra.omega*b] p := by
  change eval₂Hom (RingHom.id _) _ _ = _
  rw [eval₂Hom_bind₁]
  congr 2
  funext i; fin_cases i <;> simp [shift]

private lemma shift_ne {p : P (G R)} (hp : p ≠ 0) : bind₁ (shift R) p ≠ 0 := by
  intro h
  apply hp
  apply MvPolynomial.funext
  intro z
  rw [map_zero]
  let I : G R := QuadraticAlgebra.omega
  have hI : I ≠ 0 := by intro h; apply one_ne_zero (α := R); exact congrArg QuadraticAlgebra.im h
  let a := (z 0+z 1)/2
  let b := (z 0-z 1)/(2*I)
  have hz : ![a+I*b,a-I*b] = z := by
    funext i; fin_cases i <;> dsimp [a,b] <;> field_simp [hI] <;> ring
  have hh := eval_shift a b p
  rw [h,map_zero,show ![a+QuadraticAlgebra.omega*b,a-QuadraticAlgebra.omega*b] = z from hz] at hh
  exact hh.symm

noncomputable def realPart {κ : Type*} (p : MvPolynomial κ (G R)) : MvPolynomial κ R :=
  .ofCoeff ((AddMonoidAlgebra.coeff p).mapRange QuadraticAlgebra.re rfl)
noncomputable def imagPart {κ : Type*} (p : MvPolynomial κ (G R)) : MvPolynomial κ R :=
  .ofCoeff ((AddMonoidAlgebra.coeff p).mapRange QuadraticAlgebra.im rfl)

omit [LinearOrder R] [IsStrictOrderedRing R] in
private lemma reconstruct {κ : Type*} (p : MvPolynomial κ (G R)) :
    p = map (algebraMap R (G R)) (realPart p) + C QuadraticAlgebra.omega * map (algebraMap R (G R)) (imagPart p) := by
  apply MvPolynomial.ext
  intro d
  rw [coeff_add,coeff_C_mul,coeff_map,coeff_map]
  change coeff d p = (⟨_,0⟩ : G R)+ QuadraticAlgebra.omega * ⟨_,0⟩
  ext <;> simp <;> rfl

omit [LinearOrder R] [IsStrictOrderedRing R] in
private lemma eval_parts {κ : Type*} (p : MvPolynomial κ (G R)) (x : κ → R)
    (hit : eval (algebraMap R (G R) ∘ x) p = 0) :
    eval x (realPart p) = 0 ∧ eval x (imagPart p) = 0 := by
  conv at hit => lhs; arg 2; rw [reconstruct p]
  rw [map_add,map_mul,← MvPolynomial.map_eval,← MvPolynomial.map_eval,eval_C] at hit
  have h1 := congrArg QuadraticAlgebra.re hit
  have h2 := congrArg QuadraticAlgebra.im hit
  simpa using And.intro h1 h2

/-- Turn `P(z,conj z)=0` into one nonzero real polynomial of no larger degree on all such hits.
The support polynomial depends only on `P`, not on the number, field heights or labels of the hits. -/
theorem exists_real_support (p : P (G R)) (hp : p ≠ 0) :
    ∃ q : P R, q ≠ 0 ∧ q.totalDegree ≤ p.totalDegree ∧
      ∀ s : G R, eval ![s,bar R s] p = 0 → eval ![s.re,s.im] q = 0 := by
  let f := bind₁ (shift R) p
  have hdeg : f.totalDegree ≤ p.totalDegree := totalDegree_bind_linear _ deg_shift _
  have hparts (s : G R) (hs : eval ![s, bar R s] p = 0) :
      eval ![s.re,s.im] (realPart f) = 0 ∧ eval ![s.re,s.im] (imagPart f) = 0 := by
    apply eval_parts
    have h1 : (algebraMap R (G R)) ∘ ![s.re,s.im] = ![algebraMap R (G R) s.re,algebraMap R (G R) s.im] := by
      funext i; fin_cases i <;> rfl
    rw [h1,eval_shift]
    have he : ![(algebraMap R (G R)) s.re + QuadraticAlgebra.omega * (algebraMap R (G R)) s.im,
        (algebraMap R (G R)) s.re - QuadraticAlgebra.omega * (algebraMap R (G R)) s.im] = ![s,bar R s] := by
      funext i; fin_cases i <;> ext <;> simp
    rw [he]; exact hs
  by_cases h : realPart f = 0
  · refine ⟨imagPart f,?_,?_,fun _ hs ↦ (hparts _ hs).2⟩
    · intro hi; exact shift_ne hp (by simpa [h,hi] using reconstruct f)
    · exact (Finset.sup_mono (Finsupp.support_mapRange (hf := rfl))).trans hdeg
  · exact ⟨realPart f,h,(Finset.sup_mono (Finsupp.support_mapRange (hf := rfl))).trans hdeg,fun _ hs ↦ (hparts _ hs).1⟩

end Erdos104.Cartesian
