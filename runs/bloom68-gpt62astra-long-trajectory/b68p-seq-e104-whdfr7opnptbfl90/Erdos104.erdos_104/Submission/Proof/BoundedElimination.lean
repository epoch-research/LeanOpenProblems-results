import Mathlib

/-!
# A degree bound for critical elimination

Under the equations `x i ^ d = s * aeval x (g i)`, reducing a monomial lowers
its total `x`-degree and preserves the bound on its combined `s`- and `x`-degree.
There are only `D = d ^ Fintype.card ι` reduced `x`-monomials. Allowing many
powers of `s`, but only the powers `0, …, D` of `aeval x p`, gives a linear
dependence and hence a relation of degree at most `D` in the latter variable.
-/

namespace Audit104.QuantTransfer

noncomputable section

open scoped BigOperators

variable {K ι A : Type*}

private def powerProduct [CommMonoid A] (x : ι → A) (a : ι →₀ ℕ) : A :=
  a.prod fun j n ↦ x j ^ n

private theorem powerProduct_add [CommMonoid A] (x : ι → A) (a k : ι →₀ ℕ) :
    powerProduct x (a + k) = powerProduct x a * powerProduct x k :=
  Finsupp.prod_add_index' (fun j ↦ pow_zero (x j)) (fun j m n ↦ pow_add (x j) m n)

private theorem powerProduct_single [CommMonoid A] (x : ι → A) (j : ι) (n : ℕ) :
    powerProduct x (Finsupp.single j n) = x j ^ n :=
  Finsupp.prod_single_index (pow_zero (x j))

section Reduction

variable [Field K] [CommRing A] [Algebra K A]

private theorem aeval_eq_terms (x : ι → A) (p : MvPolynomial ι K) :
    MvPolynomial.aeval x p =
      ∑ k ∈ p.support, algebraMap K A (p.coeff k) * powerProduct x k := rfl

private theorem reduction_step (s : A) (x : ι → A) (j : ι) (d : ℕ)
    (p : MvPolynomial ι K) (hx : x j ^ d = s * MvPolynomial.aeval x p)
    (r : ι →₀ ℕ) (b : ℕ) :
    s ^ b * powerProduct x (r + Finsupp.single j d) =
      ∑ k ∈ p.support, p.coeff k • (s ^ (b + 1) * powerProduct x (r + k)) := by
  rw [powerProduct_add, powerProduct_single, hx, aeval_eq_terms]
  simp only [Finset.mul_sum, Algebra.smul_def, powerProduct_add, pow_succ]
  exact Finset.sum_congr rfl fun _ _ ↦ by ac_rfl

variable [Fintype ι]

private def boundedFamily (s : A) (x : ι → A) (d M : ℕ)
    (v : Fin (M + 1) × (ι → Fin d)) : A :=
  s ^ (v.1 : ℕ) * ∏ j, x j ^ (v.2 j : ℕ)

private theorem mem_bounded_span (s : A) (x : ι → A) (d M : ℕ)
    (g : ι → MvPolynomial ι K) (hg : ∀ j, (g j).totalDegree < d)
    (hx : ∀ j, x j ^ d = s * MvPolynomial.aeval x (g j))
    (a : ι →₀ ℕ) (b : ℕ) (hw : b + a.degree ≤ M) :
    s ^ b * powerProduct x a ∈ Submodule.span K (Set.range (boundedFamily s x d M)) := by
  classical
  by_cases hsmall : ∀ j, a j < d
  · refine Submodule.subset_span ⟨(⟨b, by omega⟩, fun j ↦ ⟨a j, hsmall j⟩), ?_⟩
    simp only [boundedFamily, powerProduct, Finsupp.prod_pow]
  · obtain ⟨j, hj⟩ : ∃ j, d ≤ a j := by simpa only [not_forall, not_lt] using hsmall
    let r := a - Finsupp.single j d
    have hr : r + Finsupp.single j d = a := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hj)
    have hdeg : r.degree + d = a.degree := by
      simpa only [map_add, Finsupp.degree_single] using congrArg Finsupp.degree hr
    rw [← hr, reduction_step s x j d (g j) (hx j)]
    apply Submodule.sum_mem
    intro k hk
    have hkdeg : k.degree < d := lt_of_le_of_lt (MvPolynomial.le_totalDegree hk) (hg j)
    apply Submodule.smul_mem
    exact mem_bounded_span s x d M g hg hx (r + k) (b + 1) (by rw [map_add]; omega)
termination_by a.degree
decreasing_by
  change (r + k).degree < a.degree
  rw [map_add]
  omega

private theorem mem_aeval_span (s : A) (x : ι → A) (d M : ℕ)
    (g : ι → MvPolynomial ι K) (hg : ∀ j, (g j).totalDegree < d)
    (hx : ∀ j, x j ^ d = s * MvPolynomial.aeval x (g j))
    (p : MvPolynomial ι K) (b : ℕ) (hw : b + p.totalDegree ≤ M) :
    s ^ b * MvPolynomial.aeval x p ∈ Submodule.span K (Set.range (boundedFamily s x d M)) := by
  rw [aeval_eq_terms, Finset.mul_sum]
  apply Submodule.sum_mem
  intro a ha
  rw [mul_left_comm, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (mem_bounded_span s x d M g hg hx a b
    ((Nat.add_le_add_left (MvPolynomial.le_totalDegree ha) b).trans hw))

private theorem grid_relation (s : A) (x : ι → A) (d : ℕ) (hd : 0 < d)
    (g : ι → MvPolynomial ι K) (hg : ∀ j, (g j).totalDegree < d)
    (hx : ∀ j, x j ^ d = s * MvPolynomial.aeval x (g j)) (p : MvPolynomial ι K) :
    ∃ (N : ℕ) (c : Fin N × Fin (d ^ Fintype.card ι + 1) → K),
      ∑ q, c q • (s ^ (q.1 : ℕ) * MvPolynomial.aeval x p ^ (q.2 : ℕ)) = 0 ∧
        ∃ q, c q ≠ 0 := by
  classical
  let D := d ^ Fintype.card ι
  let B := D * p.totalDegree
  let N := (B + 2) * D
  let w := boundedFamily s x d (N + B)
  let v (q : Fin N × Fin (D + 1)) := s ^ (q.1 : ℕ) * MvPolynomial.aeval x p ^ (q.2 : ℕ)
  have hsub : Submodule.span K (Set.range v) ≤ Submodule.span K (Set.range w) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨q, rfl⟩
    change s ^ (q.1 : ℕ) * MvPolynomial.aeval x p ^ (q.2 : ℕ) ∈ _
    rw [← map_pow (MvPolynomial.aeval x)]
    apply mem_aeval_span s x d (N + B) g hg hx
    exact Nat.add_le_add q.1.isLt.le ((MvPolynomial.totalDegree_pow p _).trans
      (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ q.2.isLt)))
  have : Module.Finite K (Submodule.span K (Set.range w)) :=
    Module.Finite.span_of_finite K (Set.finite_range w)
  have hdim : (Set.range v).finrank K ≤ (N + B + 1) * D := calc
    _ ≤ (Set.range w).finrank K := Submodule.finrank_mono hsub
    _ ≤ Fintype.card (Fin (N + B + 1) × (ι → Fin d)) := finrank_range_le_card w
    _ = _ := by simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, D]
  have hstrict : (N + B + 1) * D < N * (D + 1) := by
    have hD : 0 < D := pow_pos hd _
    dsimp only [N]
    nlinarith only [hD]
  refine ⟨N, (Fintype.not_linearIndependent_iff (v := v)).mp ?_⟩
  intro hv
  apply hstrict.not_ge
  simpa only [Fintype.card_prod, Fintype.card_fin] using
    (linearIndependent_iff_card_le_finrank_span.mp hv).trans hdim

end Reduction

section GridPolynomial

variable [Field K] {N D : ℕ}

private def gridPolynomial (c : Fin N × Fin (D + 1) → K) : Polynomial (Polynomial K) :=
  ∑ j : Fin N, Polynomial.monomial (j : ℕ)
    (∑ k : Fin (D + 1), Polynomial.monomial (k : ℕ) (c (j, k)))

private theorem coeff_gridPolynomial (c : Fin N × Fin (D + 1) → K) (j : Fin N) (k : Fin (D + 1)) :
    ((gridPolynomial c).coeff j).coeff k = c (j, k) := by
  classical
  simp [gridPolynomial, Polynomial.coeff_monomial, Fin.val_inj]

private theorem natDegree_coeff_gridPolynomial (c : Fin N × Fin (D + 1) → K) (n : ℕ) :
    ((gridPolynomial c).coeff n).natDegree ≤ D := by
  simp only [gridPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j _
  split
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro k _
    exact (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ k.isLt)
  · simp

private theorem eval_gridPolynomial [Algebra K ℝ] (c : Fin N × Fin (D + 1) → K) (z s : ℝ) :
    (gridPolynomial c).eval₂ (Polynomial.eval₂RingHom (algebraMap K ℝ) z) s =
      ∑ q, c q • (s ^ (q.1 : ℕ) * z ^ (q.2 : ℕ)) := by
  simp only [gridPolynomial, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial,
    Polynomial.coe_eval₂RingHom, Finset.sum_mul, Fintype.sum_prod_type, Algebra.smul_def]
  apply Finset.sum_congr rfl
  intro j _
  exact Finset.sum_congr rfl fun _ _ ↦ by ac_rfl

end GridPolynomial

/-- One relation holds between the parameter `s` and the values of `p` on the
entire sequence `u`. Its leading coefficient in `s` has degree at most
`d ^ Fintype.card ι` in the value of `p`. -/
theorem critical_relation_bounded {K ι : Type} [Field K] [Algebra K ℝ] [Fintype ι] [DecidableEq ι]
    (d : ℕ) (hd : 0 < d) (g : ι → MvPolynomial ι K) (hg : ∀ i, (g i).totalDegree < d)
    (s : ℕ → ℝ) (u : ℕ → ι → ℝ)
    (hu : ∀ t i, u t i ^ d = s t * MvPolynomial.aeval (u t) (g i)) (p : MvPolynomial ι K) :
    ∃ R : Polynomial (Polynomial K), R ≠ 0 ∧ R.leadingCoeff.natDegree ≤ d ^ Fintype.card ι ∧
      ∀ t, Polynomial.eval₂ (Polynomial.eval₂RingHom (algebraMap K ℝ) (MvPolynomial.aeval (u t) p))
        (s t) R = 0 := by
  classical
  let x (i : ι) (t : ℕ) := u t i
  have eval_at (t : ℕ) (f : MvPolynomial ι K) :
      (MvPolynomial.aeval x f) t = MvPolynomial.aeval (u t) f :=
    MvPolynomial.comp_aeval_apply x (Pi.evalAlgHom K (fun _ : ℕ ↦ ℝ) t) f
  have hx (i : ι) : x i ^ d = s * MvPolynomial.aeval x (g i) := by
    funext t
    exact (hu t i).trans (congrArg (s t * ·) (eval_at t (g i)).symm)
  obtain ⟨N, c, hzero, q, hne⟩ := grid_relation s x d hd g hg hx p
  refine ⟨gridPolynomial c, ?_, natDegree_coeff_gridPolynomial c _, fun t ↦ ?_⟩
  · intro h
    apply hne
    calc
      c q = ((gridPolynomial c).coeff q.1).coeff q.2 := (coeff_gridPolynomial c q.1 q.2).symm
      _ = 0 := by simp [h]
  · rw [eval_gridPolynomial]
    simpa only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, Pi.zero_apply, eval_at]
      using congrFun hzero t

end

end Audit104.QuantTransfer
