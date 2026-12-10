import Submission.E101.Field.GaugePoly

/-! # The six lab coefficients are exactly bivariate polynomials of total degree ≤ 2 -/

namespace E101.Gauge.QPoly
open MvPolynomial Matrix
noncomputable section

variable {b : ℕ}
abbrev Bivariate := MvPolynomial (Fin 2) ℝ

private def powers : Fin 6 → ℕ × ℕ := ![(0,0),(1,0),(0,1),(2,0),(1,1),(0,2)]
private def exponent (k : Fin 6) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![(powers k).1,(powers k).2]
private theorem exponent_injective : Function.Injective exponent := by
  intro i j h
  have hp : powers i = powers j := Prod.ext (DFunLike.congr_fun h 0) (DFunLike.congr_fun h 1)
  exact (show Function.Injective powers by decide) hp

/-- Assemble a vector of ordinary `MvPolynomial`s. -/
def toMv (P : QPoly b) (j : Fin b) : Bivariate := ∑ k, monomial (exponent k) (P k j)

/-- Read the six coefficients (discarding higher-degree terms if any). -/
def ofMv (f : Fin b → Bivariate) : QPoly b := fun k j => coeff (exponent k) (f j)

private theorem expSum (m : Fin 2 →₀ ℕ) : (m.sum fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_two]

theorem totalDegree_toMv (P : QPoly b) (j : Fin b) : (toMv P j).totalDegree ≤ 2 := by
  apply totalDegree_finsetSum_le
  intro k _
  apply (totalDegree_monomial_le ..).trans
  change (exponent k).sum (fun _ e => e) ≤ 2
  rw [expSum]; change (powers k).1 + (powers k).2 ≤ 2
  fin_cases k <;> decide

@[simp] theorem ofMv_toMv (P : QPoly b) : ofMv (toMv P) = P := by
  funext k j; simp [ofMv,toMv,coeff_sum,coeff_monomial,exponent_injective.eq_iff]

private theorem exponent_cases (m : Fin 2 →₀ ℕ) (hm : m 0 + m 1 ≤ 2) : ∃ k, exponent k = m := by
  have H (k : Fin 6) (h : powers k = (m 0,m 1)) : exponent k = m := by
    ext i; fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  suffices ∃ k, powers k = (m 0,m 1) by exact this.imp H
  generalize ha : m 0 = a at hm ⊢; generalize hb : m 1 = d at hm ⊢
  have : a ≤ 2 := by omega
  have : d ≤ 2 := by omega
  interval_cases a <;> interval_cases d <;> first | decide | omega

@[simp] theorem toMv_ofMv {f : Fin b → Bivariate} (hf : ∀ j, (f j).totalDegree ≤ 2) :
    toMv (ofMv f) = f := by
  funext j; apply MvPolynomial.ext; intro m
  by_cases hm : m 0 + m 1 ≤ 2
  · obtain ⟨k,rfl⟩ := exponent_cases m hm
    exact congrFun (congrFun (ofMv_toMv (ofMv f)) k) j
  · have hout : m ∉ (f j).support := fun h => hm ((expSum m) ▸ ((le_totalDegree h).trans (hf j)))
    have he (k : Fin 6) : exponent k ≠ m := by
      rintro rfl; apply hm; change (powers k).1 + (powers k).2 ≤ 2; fin_cases k <;> decide
    simp [toMv, coeff_sum, coeff_monomial, he, notMem_support_iff.mp hout]

/-- Coefficient equivalence, without quotienting by equality almost everywhere. -/
def mvEquiv (b : ℕ) : QPoly b ≃ {f : Fin b → Bivariate // ∀ j, (f j).totalDegree ≤ 2} where
  toFun P := ⟨toMv P,totalDegree_toMv P⟩
  invFun f := ofMv f.val
  left_inv := ofMv_toMv
  right_inv f := Subtype.ext (toMv_ofMv f.property)

/-- The variable order for Ridge is `[time,height]`. -/
@[simp] theorem eval_toMv (P : QPoly b) (q : Plane) (j : Fin b) :
    MvPolynomial.eval ![q.1,q.2] (toMv P j) = P.eval q j := by
  simp only [toMv,map_add,eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two,Fin.sum_univ_six]
  change P 0 j * (q.1^0 * q.2^0) + P 1 j * (q.1^1 * q.2^0) + P 2 j * (q.1^0 * q.2^1) +
    P 3 j * (q.1^2 * q.2^0) + P 4 j * (q.1^1 * q.2^1) + P 5 j * (q.1^0 * q.2^2) = _
  dsimp [eval,quad]; ring

theorem eval_ofMv {f : Fin b → Bivariate} (hf : ∀ j, (f j).totalDegree ≤ 2) (q : Plane) (j : Fin b) :
    (ofMv f).eval q j = MvPolynomial.eval ![q.1,q.2] (f j) := by
  rw [← eval_toMv,toMv_ofMv hf]

end
end E101.Gauge.QPoly
