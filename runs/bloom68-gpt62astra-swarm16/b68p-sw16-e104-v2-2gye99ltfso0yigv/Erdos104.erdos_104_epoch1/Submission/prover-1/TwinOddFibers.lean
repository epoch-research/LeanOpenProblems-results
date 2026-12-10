import Submission.TwinSquareRank
/-! Paired circumcircles. -/
namespace Erdos104.TwinOddFibers
open MvPolynomial
open scoped Polynomial
variable {F : Type*} [Field F]
abbrev P (F : Type*) [Field F] := MvPolynomial (Fin 2) F
noncomputable def gap (p : F × F) : P F := (X 0 - C p.1) * (X 1 - C p.2)
noncomputable def disc (p : F × F) : P F := gap p * (gap p - 4)
noncomputable def fib (u : F) : P F →ₐ[F] F[X] := aeval ![Polynomial.C u, Polynomial.X]
@[simp] theorem fib_gap (u : F) (p : F × F) : fib u (gap p) =
    (Polynomial.C u - Polynomial.C p.1) * (Polynomial.X - Polynomial.C p.2) := by
  simp [fib,gap,Polynomial.algebraMap_eq]
@[simp] lemma fib_disc_self (p : F × F) : fib p.1 (disc p) = 0 := by simp [disc]
variable [CharZero F]
lemma fib_disc_ne {u : F} {p : F × F} (hu : u ≠ p.1) : fib u (disc p) ≠ 0 := by
  simp only [disc,map_mul,map_sub,map_ofNat,fib_gap]
  apply mul_ne_zero
  · exact mul_ne_zero (sub_ne_zero.mpr (Polynomial.C_injective.ne hu)) (Polynomial.X_sub_C_ne_zero _)
  · intro h
    have hh := congrArg (Polynomial.eval p.2) h
    simp at hh
lemma fib_disc_deriv (p : F × F) : fib p.1 (pderiv 0 (disc p)) ≠ 0 := by
  have he : fib p.1 (pderiv 0 (disc p)) = -4*(Polynomial.X - Polynomial.C p.2) := by
    simp [gap,disc,pderiv_X,fib,Polynomial.algebraMap_eq]
  rw [he]
  exact mul_ne_zero (by norm_num) (Polynomial.X_sub_C_ne_zero _)
omit [CharZero F] in
theorem nonsquare_at_fiber {u : F} {f : P F} (h0 : fib u f = 0)
    (h1 : fib u (pderiv 0 f) ≠ 0) : ¬ IsSquare (algebraMap (P F) (FractionRing (P F)) f) := by
  rintro ⟨r, hr⟩
  have hr' : algebraMap (P F) (FractionRing (P F)) f = r^2 := by simpa only [pow_two] using hr
  have hi : IsIntegral (P F) (r^2) := hr' ▸ isIntegral_algebraMap
  obtain ⟨g,rfl⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (by decide : 0<2) hi
  rw [← map_pow] at hr'
  have hf := (IsFractionRing.injective (P F) (FractionRing (P F))) hr'
  have hg : fib u g = 0 := by simpa [hf] using h0
  exact h1 (by simp [hf,pow_two,hg])
theorem nonsquare_prod {ι : Type*} (p : ι → F × F) (hp : Function.Injective (fun i => (p i).1))
    {s : Finset ι} (hs : s.Nonempty) :
    ¬IsSquare (algebraMap (P F) (FractionRing (P F)) (∏ i ∈ s, disc (p i))) := by
  classical
  obtain ⟨i,hi⟩ := hs
  rw [← Finset.mul_prod_erase s (fun j => disc (p j)) hi]
  apply nonsquare_at_fiber (u := (p i).1)
  · simp
  · simp only [pderiv_mul,map_add,map_mul,fib_disc_self,zero_mul,add_zero,map_prod]
    exact mul_ne_zero (fib_disc_deriv _)
      (Finset.prod_ne_zero_iff.mpr (fun j hj => fib_disc_ne (hp.ne (Finset.ne_of_mem_erase hj).symm)))
noncomputable def planeEval {L : Type*} [Field L] [Algebra F L] {x : Fin 2 → L}
    (hx : AlgebraicIndependent F x) (f : P F) : IntermediateField.adjoin F (Set.range x) :=
  hx.aevalEquivField (algebraMap _ (FractionRing (P F)) f)
omit [CharZero F] in
@[simp] theorem coe_planeEval {L : Type*} [Field L] [Algebra F L] {x : Fin 2 → L}
    (hx : AlgebraicIndependent F x) (f : P F) : (planeEval hx f : L) = aeval x f :=
  hx.aevalEquivField_algebraMap_apply_coe f
theorem plane_nonSquare {L ι : Type*} [Field L] [Algebra F L] {x : Fin 2 → L}
    (hx : AlgebraicIndependent F x) (p : ι → F × F) (hp : Function.Injective (fun i => (p i).1))
    {s : Finset ι} (hs : s.Nonempty) : ¬ IsSquare (planeEval hx (∏ i ∈ s, disc (p i))) := by
  rintro ⟨u,hu⟩
  apply nonsquare_prod p hp hs
  refine ⟨hx.aevalEquivField.symm u, hx.aevalEquivField.injective ?_⟩
  simpa [planeEval] using hu
theorem pow_count_hits {L K β ι : Type*} [Field L] [Algebra F L] {x : Fin 2 → L}
    (hx : AlgebraicIndependent F x) [Field K] [Algebra (IntermediateField.adjoin F (Set.range x)) K]
    [FiniteDimensional (IntermediateField.adjoin F (Set.range x)) K] [Fintype β]
    (p : ι → F × F) (hp : Function.Injective (fun i => (p i).1)) (s : β → Finset ι)
    (hs : ∀ b, (s b).Nonempty) (hd : Pairwise (Function.onFun Disjoint s))
    (hh : ∀ b, IsSquare (algebraMap _ K (planeEval hx (∏ i ∈ s b, disc (p i))))) :
    2^Fintype.card β ≤ Module.finrank (IntermediateField.adjoin F (Set.range x)) K := by
  classical
  apply TwinSquareRank.pow_card_le_finrank (fun b => planeEval hx (∏ i ∈ s b, disc (p i))) _ hh
  intro t ht
  have h := plane_nonSquare hx p hp (ht.biUnion (fun b _ => hs b))
  have hd' : Set.PairwiseDisjoint (↑t) s := fun _ _ _ _ e => hd e
  simpa only [Finset.prod_biUnion hd',planeEval,map_prod] using h
end Erdos104.TwinOddFibers
