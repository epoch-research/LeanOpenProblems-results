import Submission.PolynomialSpread

/-! # Coordinate-degree control for univariate rows of the static model -/
open Filter MvPolynomial
open scoped Polynomial.Bivariate
namespace Erdos104.PolynomialSpread

lemma inner_degree_one {k : Type*} [Field k] (p : Polynomial k) :
    (Polynomial.Bivariate.equivMvPolynomial k (Polynomial.C p)).degreeOf 1 = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [p.as_sum_support_C_mul_X_pow, map_sum, map_sum]
  apply (degreeOf_sum_le ..).trans
  apply Finset.sup_le
  intro n _
  simp only [map_mul,map_pow,Polynomial.Bivariate.equivMvPolynomial_C_C,
    Polynomial.Bivariate.equivMvPolynomial_C_X]
  simpa [degreeOf_X_pow_of_ne n (show (1:Fin 2) ≠ 0 by decide)] using
    degreeOf_mul_le 1 (C (p.coeff n) : MvPolynomial (Fin 2) k) (X 0 ^ n)

lemma outer_degree {k : Type*} [Field k] (p : k[X][Y]) :
    (Polynomial.Bivariate.equivMvPolynomial k p).degreeOf 1 ≤ p.natDegree := by
  conv_lhs => rw [p.as_sum_support_C_mul_X_pow, map_sum]
  apply (degreeOf_sum_le ..).trans
  apply Finset.sup_le
  intro n hn
  simp only [map_mul,map_pow,Polynomial.Bivariate.equivMvPolynomial_X]
  exact (degreeOf_mul_le ..).trans (by simpa [inner_degree_one] using Polynomial.le_natDegree_of_mem_supp n hn)

/-- Uniformly recognizable row carriers, in the coordinate order `(x inner,y outer)`.
Arbitrary row fields; the owner filter need only present the coefficient field.
Works also if the ordinate-degree bound is zero. -/
theorem Rows.roster_degree {I : Type*} {U : Ultrafilter I} {K : I → Type*} [(i:I) → Field (K i)]
    {E : Type*} [Field E] (M : Rows U K E) (p : E[X][Y]) (hp : Irreducible p) :
    let P := Polynomial.Bivariate.equivMvPolynomial E p
    ∃ Q : ∀ i, MvPolynomial (Fin 2) (K i),
      (∀ i, Irreducible (Q i) ∧ (Q i).totalDegree ≤ max P.totalDegree 1 ∧
        (Q i).degreeOf 1 ≤ p.natDegree) ∧ ∀ᶠ i in U, Q i = M.poly P i := by
  classical
  let P := Polynomial.Bivariate.equivMvPolynomial E p
  let Good i := Irreducible (M.poly P i) ∧ (M.poly P i).totalDegree ≤ max P.totalDegree 1 ∧
    (M.poly P i).degreeOf 1 ≤ p.natDegree
  have hg : ∀ᶠ i in U, Good i := (M.irreducible P ((MulEquiv.irreducible_iff _).mpr hp)).mono
    (fun _ h => ⟨h.1,h.2.1.le.trans (le_max_left ..), (h.2.2 1).le.trans (outer_degree p)⟩)
  refine ⟨fun i => if Good i then M.poly P i else X 0,fun i => ?_,hg.mono (fun _ h => if_pos h)⟩
  dsimp only
  split_ifs with h
  · exact h
  · exact ⟨(X_prime ..).irreducible,by simp,by simp [degreeOf_X_of_ne (show (1:Fin 2) ≠0 by decide)]⟩

theorem carrier_degree {I k : Type*} [Field k] (U : Ultrafilter I)
    (p : (Germ (U:Filter I) k)[X][Y]) (hp : Irreducible p) :
    ∃ (D : ℕ) (Q : I → MvPolynomial (Fin 2) k),
      (∀ i, Irreducible (Q i) ∧ (Q i).totalDegree ≤ D ∧ (Q i).degreeOf 1 ≤ p.natDegree) ∧
      ∀ {J l : Type*} [Field l] (V : Ultrafilter J) (r : J → I) (hr : Tendsto r V U)
          (e : k →+* l) (x y : J → l),
        Polynomial.eval₂ (Polynomial.eval₂RingHom (pull r hr e) (Germ.ofFun x)) (Germ.ofFun y) p = 0 ↔
          ∀ᶠ j in V, MvPolynomial.eval₂ e ![x j,y j] (Q (r j)) = 0 := by
  classical
  let M := Rows.germ U k
  let P := Polynomial.Bivariate.equivMvPolynomial _ p
  obtain ⟨Q,hQ,hrep⟩ := M.roster_degree p hp
  refine ⟨_,Q,hQ,?_⟩
  intro J l _ V r hr e x y
  let N := Rows.germ V l
  have hC : ∀ a, N.mk' (fun j => e (a (r j))) = pull r hr e (M.mk' a) := fun _ => rfl
  have h := M.evaluate_zero_iff N r (fun _ => e) (pull r hr e) hC P (fun j => ![x j,y j])
  have hvec : (fun s => N.mk' (fun j => ![x j,y j] s)) = ![Germ.ofFun x,Germ.ofFun y] := by
    funext s; fin_cases s <;> rfl
  rw [hvec,show P = Polynomial.Bivariate.equivMvPolynomial _ p from rfl,eval₂_equivMvPolynomial] at h
  apply h.trans
  apply Filter.eventually_congr
  filter_upwards [hr.eventually hrep] with j hj
  rw [hj]

end Erdos104.PolynomialSpread
