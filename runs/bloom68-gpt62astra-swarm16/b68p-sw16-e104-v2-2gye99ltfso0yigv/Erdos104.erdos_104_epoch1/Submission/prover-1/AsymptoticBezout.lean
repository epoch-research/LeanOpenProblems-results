import Mathlib
namespace Erdos104.AsymptoticBezout
open Polynomial
variable {k : Type*} [Field k]
theorem natDegree_resultant_le (f g : k[X][X]) (m n D : ℕ)
    (hf : ∀ i, (f.coeff i).natDegree ≤ D) (hg : ∀ i, (g.coeff i).natDegree ≤ D) :
    (f.resultant g m n).natDegree ≤ (m + n) * D := by
  classical
  have entry (i j : Fin (m + n)) : ((f.sylvester g m n) i j).natDegree ≤ D := by
    induction j using Fin.addCases <;>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right] <;>
      split <;> first | exact hf _ | exact hg _ | simp
  rw [resultant, Matrix.det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  apply natDegree_mul_le.trans
  rw [natDegree_intCast, zero_add]
  apply (natDegree_prod_le ..).trans
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ entry (σ i) i)
theorem resultant_ne_zero_of_not_dvd {f g : k[X][X]} (hf : Irreducible f)
    (hW : f.natDegree ≠ 0) (hfg : ¬ f ∣ g) : f.resultant g ≠ 0 := by
  let φ := algebraMap k[X] (FractionRing k[X])
  have hinj : Function.Injective φ := IsFractionRing.injective ..
  have hp := hf.isPrimitive hW
  have hirr : Irreducible (f.map φ) := hp.irreducible_iff_irreducible_map_fraction_map.mp hf
  have hc : IsCoprime (f.map φ) (g.map φ) := hirr.coprime_iff_not_dvd.mpr fun h ↦
    hfg (hp.dvd_of_fraction_map_dvd_fraction_map h)
  intro h
  apply resultant_ne_zero _ _ hc
  simp only [natDegree_map_eq_of_injective hinj, resultant_map_map, h, map_zero]
theorem isRoot_resultant {f g : k[X][X]} (hW : f.natDegree ≠ 0 ∨ g.natDegree ≠ 0)
    {z w : k} (hf : f.eval₂ (aeval z).toRingHom w = 0)
    (hg : g.eval₂ (aeval z).toRingHom w = 0) : (f.resultant g).IsRoot z := by
  obtain ⟨p, q, -, -, h⟩ := exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl hW
  have he := (congrArg (eval₂ (aeval z).toRingHom w) h).symm
  simp only [eval₂_C, eval₂_add, eval₂_mul, hf, hg, zero_mul, add_zero] at he
  simpa [IsRoot.def] using he
theorem exists_abscissae_of_bidegrees {f g : k[X][X]} {D : ℕ}
    (hf : Irreducible f) (hg : Irreducible g) (hne : ¬ Associated f g)
    (hfW : f.natDegree ≤ D) (hgW : g.natDegree ≤ D)
    (hfZ : ∀ i, (f.coeff i).natDegree ≤ D) (hgZ : ∀ i, (g.coeff i).natDegree ≤ D) :
    ∃ B : Finset k, B.card ≤ 2 * D^2 ∧ ∀ z w : k,
      f.eval₂ (aeval z).toRingHom w = 0 → g.eval₂ (aeval z).toRingHom w = 0 → z ∈ B := by
  classical
  by_cases hW : f.natDegree = 0
  · obtain ⟨p, rfl⟩ := natDegree_eq_zero.mp hW
    have hp : p ≠ 0 := fun h ↦ hf.ne_zero (by simp [h])
    refine ⟨p.roots.toFinset, (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_), ?_⟩
    · calc
        p.natDegree ≤ D := by simpa using hfZ 0
        _ ≤ D * D := Nat.le_mul_self D
        _ ≤ 2 * D^2 := by rw [pow_two]; omega
    · intro z w hz _
      exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (by simpa [IsRoot.def] using hz))
  · have hres := resultant_ne_zero_of_not_dvd hf hW fun h ↦ hne (hf.associated_of_dvd hg h)
    refine ⟨(f.resultant g).roots.toFinset,
      (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_), ?_⟩
    · calc
        _ ≤ (f.natDegree + g.natDegree) * D := natDegree_resultant_le _ _ _ _ _ hfZ hgZ
        _ ≤ (D + D) * D := Nat.mul_le_mul_right D (Nat.add_le_add hfW hgW)
        _ = 2 * D^2 := by ring
    · intro z w hz hw
      exact Multiset.mem_toFinset.mpr ((mem_roots hres).mpr (isRoot_resultant (.inl hW) hz hw))
private theorem coeff_natDegree_le_swap (f : k[X][X]) (j : ℕ) :
    (f.coeff j).natDegree ≤ (Bivariate.swap f).natDegree := by
  have hc (p : k[X][X]) (i j : ℕ) : ((Bivariate.swap p).coeff i).coeff j = (p.coeff j).coeff i := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial n a =>
      rw [Bivariate.swap_monomial, coeff_mul_C, coeff_map, coeff_C_mul, coeff_X_pow, coeff_monomial]
      split <;> simp_all [eq_comm]
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [← hc, coeff_eq_zero_of_natDegree_lt hi, coeff_zero]
theorem bidegrees_le_totalDegree (f : k[X][X]) :
    f.natDegree ≤ (Bivariate.equivMvPolynomial k f).totalDegree ∧
    ∀ i, (f.coeff i).natDegree ≤ (Bivariate.equivMvPolynomial k f).totalDegree := by
  let p := Bivariate.equivMvPolynomial k f
  have linear (v : Fin 2 → k[X][X]) (hv : ∀ i, (v i).natDegree ≤ 1) :
      (MvPolynomial.aeval v p).natDegree ≤ p.totalDegree := by
    have ht : (MvPolynomial.map (C : k →+* k[X]) p).totalDegree ≤ p.totalDegree :=
      Finset.sup_mono (MvPolynomial.support_map_subset _ _)
    have tower : (algebraMap k[X] k[X][X]).comp (C : k →+* k[X]) = algebraMap k k[X][X] :=
      (IsScalarTower.algebraMap_eq k k[X] k[X][X]).symm
    simpa only [mul_one, MvPolynomial.aeval_def, MvPolynomial.eval₂_map, tower] using
      MvPolynomial.aeval_natDegree_le _ ht v hv
  have h₁ : MvPolynomial.aeval ![(C X : k[X][X]), X] p = f :=
    (Bivariate.equivMvPolynomial k).symm_apply_apply f
  have h₂ : MvPolynomial.aeval ![(X : k[X][X]), C X] p = Bivariate.swap f := by
    have h : (MvPolynomial.aeval ![(X : k[X][X]), C X]).comp (Bivariate.equivMvPolynomial k).toAlgHom =
        Bivariate.swap.toAlgHom := by ext <;> simp [Bivariate.swap_X, Bivariate.swap_Y]
    exact DFunLike.congr_fun h f
  have d₁ := linear ![C X, X] (fun i ↦ by fin_cases i <;> simp)
  have d₂ := linear ![X, C X] (fun i ↦ by fin_cases i <;> simp)
  rw [h₁] at d₁
  rw [h₂] at d₂
  exact ⟨d₁, fun i ↦ (coeff_natDegree_le_swap f i).trans d₂⟩
end Erdos104.AsymptoticBezout
