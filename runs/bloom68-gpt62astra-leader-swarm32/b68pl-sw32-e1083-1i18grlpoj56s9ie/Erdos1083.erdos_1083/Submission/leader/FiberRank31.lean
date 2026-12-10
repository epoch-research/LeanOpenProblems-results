import FormalConjecturesUtil

/-! # Lower bound for polynomial-image Hilbert functions from independent generic-fiber jets

The jet map need only be linear over the constant field; the hypotheses on the base coordinates
allow arbitrary transverse (fiber-direction) jet evaluations and not just ring maps.
-/

open MvPolynomial

namespace Erdos1083.FiberRank

noncomputable section

variable {K L A W σ τ ι : Type*} [Field K] [Field L] [Algebra K L]
  [CommRing A] [Algebra K A] [AddCommGroup W] [Module K W] [Module L W] [IsScalarTower K L W]

lemma subst_totalDegree_le (b : τ → MvPolynomial σ K) (hb : ∀ j, (b j).totalDegree ≤ 1)
    (f : MvPolynomial τ K) : ((MvPolynomial.aeval b) f).totalDegree ≤ f.totalDegree := by
  classical
  have mon (a : τ →₀ ℕ) (c : K) : ((aeval b) (monomial a c)).totalDegree ≤ a.sum (fun _ x => x) := by
    change ((bind₁ b) (monomial a c)).totalDegree ≤ _
    rw [bind₁_monomial]
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, zero_add]
    apply (totalDegree_finsetProd _ _).trans
    exact Finset.sum_le_sum fun j _ => (totalDegree_pow _ _).trans <| by
      have := Nat.mul_le_mul_left (a j) (hb j)
      simpa [mul_comm] using this
  conv_lhs => rw [as_sum f, map_sum]
  apply (totalDegree_finsetSum _ _).trans
  exact Finset.sup_le fun j hj => (mon j _).trans (le_totalDegree hj)

lemma eval_with_base (φ : MvPolynomial σ K →ₐ[K] A) (J : A →ₗ[K] W)
    (b : τ → MvPolynomial σ K) (u : τ → L)
    (hcomm : ∀ j x, J (φ (b j) * x) = u j • J x)
    (f : MvPolynomial τ K) (x : A) : J (φ (aeval b f) * x) = (aeval u f) • J x := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [← Algebra.smul_def, algebraMap_smul]
  | add f g hf hg => simp only [map_add, add_mul, hf, hg, add_smul]
  | mul_X f j hf =>
    simp only [map_mul, aeval_X]
    rw [mul_comm (φ _) (φ (b j)), mul_assoc, hcomm, hf, mul_smul, smul_comm]

/-- A family of `s`-bounded polynomials with independent jet images over the base
function field yields independent products with a complete `t`-bounded space of base
polynomials. The base coordinates can be any affine-linear combinations of ambient ones. -/
theorem finrank_slice_lower [Finite σ] [Fintype ι] [Finite τ]
    (φ : MvPolynomial σ K →ₐ[K] A) (J : A →ₗ[K] W)
    (b : τ → MvPolynomial σ K) (hb : ∀ j, (b j).totalDegree ≤ 1)
    (u : τ → L) (hu : AlgebraicIndependent K u)
    (hcomm : ∀ j x, J (φ (b j) * x) = u j • J x)
    (v : ι → MvPolynomial σ K) (s t : ℕ) (hv : ∀ i, (v i).totalDegree ≤ s)
    (hi : LinearIndependent L (fun i => J (φ (v i)))) :
    Fintype.card ι * Module.finrank K (restrictTotalDegree τ K t) ≤
      Module.finrank K ((restrictTotalDegree σ K (s+t)).map φ.toLinearMap) := by
  classical
  let F : (ι → restrictTotalDegree τ K t) →ₗ[K] A :=
    { toFun := fun p => ∑ i, φ (aeval b (p i).1) * φ (v i)
      map_add' := by intro p q; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intro c p; simp [Finset.smul_sum] }
  have hm (p : ι → restrictTotalDegree τ K t) :
      F p ∈ (restrictTotalDegree σ K (s+t)).map φ.toLinearMap := by
    change ∑ i, _ ∈ _
    apply Submodule.sum_mem
    intro i _
    refine ⟨(aeval b (p i).1) * v i, (mem_restrictTotalDegree _ _ _).mpr ?_, map_mul φ _ _⟩
    exact (totalDegree_mul _ _).trans <| by
      have h1 := (subst_totalDegree_le b hb (p i).1).trans ((mem_restrictTotalDegree _ _ _).mp (p i).2)
      exact (Nat.add_le_add h1 (hv i)).trans_eq (Nat.add_comm _ _)
  have hF : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro p hp
    have hj := congrArg J hp
    change J (∑ i, φ (aeval b (p i).1) * φ (v i)) = J 0 at hj
    simp only [map_sum, map_zero, eval_with_base φ J b u hcomm] at hj
    funext i
    apply Subtype.ext
    change (p i).1 = 0
    exact (algebraicIndependent_iff_injective_aeval.mp hu) <|
      (Fintype.linearIndependent_iff.mp hi _ hj i).trans (map_zero (aeval u)).symm
  let F' := F.codRestrict ((restrictTotalDegree σ K (s+t)).map φ.toLinearMap) hm
  have hF' : Function.Injective F' := fun _ _ h => hF (congrArg Subtype.val h)
  simpa only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul] using
    LinearMap.finrank_le_finrank_of_injective hF'

private lemma some_sum_nat (e : Option τ →₀ ℕ) :
    (e.sum fun _ a => a) = e none + e.some.sum (fun _ a => a) :=
  Finsupp.sum_option_index _ _ (by simp) (by simp)

private def exponentsEquiv (τ : Type*) [DecidableEq τ] (t : ℕ) :
    {m : τ →₀ ℕ // m.sum (fun _ x => x) ≤ t} ≃ Sym (Option τ) t where
  toFun m :=
    ⟨(m.1.optionElim (t - m.1.sum (fun _ a => a))).toMultiset, by
      rw [Finsupp.card_toMultiset]
      change (m.1.optionElim (t - m.1.sum (fun _ a => a))).sum (fun _ a => a) = t
      rw [some_sum_nat, Finsupp.optionElim_apply_none, Finsupp.some_optionElim]
      exact Nat.sub_add_cancel m.2⟩
  invFun m := ⟨m.1.toFinsupp.some, by
    calc
      _ ≤ m.1.toFinsupp none + m.1.toFinsupp.some.sum (fun _ a => a) := Nat.le_add_left _ _
      _ = m.1.toFinsupp.sum (fun _ a => a) := (some_sum_nat _).symm
      _ = m.1.card := Multiset.toFinsupp_sum_eq _
      _ = t := m.2⟩
  left_inv m := by simp
  right_inv m := by
    apply Subtype.ext
    change (m.1.toFinsupp.some.optionElim (t - _)).toMultiset = m.1
    have ht : t = m.1.toFinsupp none + m.1.toFinsupp.some.sum (fun _ a => a) := by
      calc
        t = m.1.card := m.2.symm
        _ = m.1.toFinsupp.sum (fun _ a => a) := (Multiset.toFinsupp_sum_eq _).symm
        _ = _ := some_sum_nat _
    have hsl : t - m.1.toFinsupp.some.sum (fun _ a => a) = m.1.toFinsupp none := by omega
    rw [hsl, Finsupp.optionElim_some, Multiset.toFinsupp_toMultiset]

/-- The number of monomials of total degree at most `t`, by adjoining a slack exponent. -/
theorem finrank_restrictTotalDegree (K τ : Type*) [Field K] [Fintype τ] (t : ℕ) :
    Module.finrank K (restrictTotalDegree τ K t) = (Fintype.card τ + t).choose t := by
  classical
  let S : Set (τ →₀ ℕ) := {m | m.sum (fun _ a => a) ≤ t}
  let e : S ≃ Sym (Option τ) t := exponentsEquiv τ t
  let : Fintype S := Fintype.ofEquiv (Sym (Option τ) t) e.symm
  change Module.finrank K (restrictSupport K S) = _
  rw [Module.finrank_eq_card_basis (basisRestrictSupport K S), Fintype.card_congr e,
    Sym.card_sym_eq_choose, Fintype.card_option, Nat.succ_add_sub_one]

/-- Binomial-coefficient form of the generic fiber rank bound. -/
theorem choose_slice_lower [Finite σ] [Fintype ι] [Fintype τ]
    (φ : MvPolynomial σ K →ₐ[K] A) (J : A →ₗ[K] W)
    (b : τ → MvPolynomial σ K) (hb : ∀ j, (b j).totalDegree ≤ 1)
    (u : τ → L) (hu : AlgebraicIndependent K u)
    (hcomm : ∀ j x, J (φ (b j) * x) = u j • J x)
    (v : ι → MvPolynomial σ K) (s t : ℕ) (hv : ∀ i, (v i).totalDegree ≤ s)
    (hi : LinearIndependent L (fun i => J (φ (v i)))) :
    Fintype.card ι * (Fintype.card τ + t).choose t ≤
      Module.finrank K ((restrictTotalDegree σ K (s+t)).map φ.toLinearMap) := by
  rw [← finrank_restrictTotalDegree K τ]
  exact finrank_slice_lower φ J b hb u hu hcomm v s t hv hi

end
end Erdos1083.FiberRank

#print axioms Erdos1083.FiberRank.choose_slice_lower
