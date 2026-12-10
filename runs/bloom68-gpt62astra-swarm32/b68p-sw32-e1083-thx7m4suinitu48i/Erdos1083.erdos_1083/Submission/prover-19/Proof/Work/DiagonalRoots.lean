import FormalConjecturesUtil

/-!
# Counting roots of diagonal leading terms

Restrict polynomials to a finite set of common solutions of `X i ^ D = g i`.
Interpolation gives every function on the set, while degree reduction shows that
its function space is spanned by the monomials of exponent less than `D` in every variable.
-/

namespace Erdos1083.Partition

open MvPolynomial

variable {d D : ℕ}

private noncomputable def evalOn (S : Finset (Fin d → ℝ)) :
    MvPolynomial (Fin d) ℝ →ₐ[ℝ] (S → ℝ) :=
  AlgHom.pi fun x : S => aeval x.val

/-- Separate pairs of distinct points, then multiply the separators to interpolate on `S`. -/
private theorem evalOn_surjective (S : Finset (Fin d → ℝ)) :
    Function.Surjective (evalOn S) := by
  classical
  have separate (x y : S) : ∃ p : MvPolynomial (Fin d) ℝ,
      eval x.val p = 1 ∧ (x ≠ y → eval y.val p = 0) := by
    by_cases h : x = y
    · exact ⟨1, map_one _, fun hne => (hne h).elim⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp (Subtype.coe_injective.ne h)
      refine ⟨C ((x.val i - y.val i)⁻¹) * (X i - C (y.val i)), ?_, ?_⟩
      · simp [sub_ne_zero.mpr hi]
      · simp
  choose sep hone hzero using separate
  let delta (x : S) := ∏ z : S, sep x z
  have hdelta (x y : S) : eval y.val (delta x) = if x = y then 1 else 0 := by
    rw [show delta x = ∏ z : S, sep x z from rfl, map_prod]
    split_ifs with h
    · subst y
      simp [hone]
    · exact Finset.prod_eq_zero (Finset.mem_univ y) (hzero x y h)
  intro f
  refine ⟨∑ x : S, C (f x) * delta x, ?_⟩
  funext y
  change eval y.val _ = f y
  simp [hdelta, mul_ite]

/-- If a subspace contains the bounded monomials on `S`, it contains every polynomial on `S`. -/
private theorem evalOn_mem (g : Fin d → MvPolynomial (Fin d) ℝ)
    (hg : ∀ i, (g i).totalDegree < D) (S : Finset (Fin d → ℝ))
    (hS : ∀ x ∈ S, ∀ i, (x i) ^ D = eval x (g i))
    (V : Submodule ℝ (S → ℝ))
    (hV : ∀ m : Fin d →₀ ℕ, (∀ i, m i < D) → evalOn S (monomial m 1) ∈ V)
    (p : MvPolynomial (Fin d) ℝ) : evalOn S p ∈ V := by
  classical
  induction hn : p.totalDegree using Nat.strong_induction_on generalizing p with
  | h n ih =>
    rw [p.as_sum, map_sum]
    refine V.sum_mem fun m hm => ?_
    by_cases h : ∀ i, m i < D
    · have hscale : p.coeff m • (monomial m 1 : MvPolynomial (Fin d) ℝ) =
          monomial m (p.coeff m) := by rw [smul_monomial, smul_eq_mul, mul_one]
      rw [← hscale, map_smul]
      exact V.smul_mem _ (hV m h)
    · obtain ⟨i, hi⟩ := not_forall.mp h
      let r := m - Finsupp.single i D
      have hsplit : r + Finsupp.single i D = m :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (le_of_not_gt hi))
      let q := monomial r (p.coeff m) * g i
      have hsmall : q.totalDegree < n := calc
        q.totalDegree ≤ (monomial r (p.coeff m)).totalDegree + (g i).totalDegree :=
          totalDegree_mul _ _
        _ < r.degree + D :=
          Nat.add_lt_add_of_le_of_lt (totalDegree_monomial_le _ _) (hg i)
        _ = m.degree := by simpa only [map_add, Finsupp.degree_single] using
                              congrArg Finsupp.degree hsplit
        _ ≤ p.totalDegree := le_totalDegree hm
        _ = n := hn
      have hfac : monomial m (p.coeff m) = monomial r (p.coeff m) * X i ^ D := by
        rw [← monomial_add_single, hsplit]
      have heq : evalOn S (monomial m (p.coeff m)) = evalOn S q := by
        funext x
        change eval x.val (monomial m (p.coeff m)) = eval x.val (monomial r (p.coeff m) * g i)
        simp only [hfac, map_mul, map_pow, eval_X, hS x.val x.property i]
      rw [heq]
      exact ih _ hsmall q rfl

/-- A finite set of common roots of `X i ^ D - g i`, where every `g i` has total degree
strictly less than `D`, has at most `D ^ d` points. -/
theorem card_diagonal_roots {d D : ℕ} (g : Fin d → MvPolynomial (Fin d) ℝ)
    (hg : ∀ i, (g i).totalDegree < D) (S : Finset (Fin d → ℝ))
    (hS : ∀ x ∈ S, ∀ i, (x i) ^ D = MvPolynomial.eval x (g i)) : S.card ≤ D ^ d := by
  classical
  let v (e : Fin d → Fin D) : S → ℝ :=
    evalOn S (monomial (Finsupp.equivFunOnFinite.symm (fun i => (e i : ℕ))) 1)
  have hb (m : Fin d →₀ ℕ) (hm : ∀ i, m i < D) :
      evalOn S (monomial m 1) ∈ Submodule.span ℝ (Set.range v) := by
    apply Submodule.subset_span
    exact ⟨fun i => ⟨m i, hm i⟩, by simp [v]⟩
  have htop : Submodule.span ℝ (Set.range v) = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun f => ?_
    obtain ⟨p, rfl⟩ := evalOn_surjective S f
    exact evalOn_mem g hg S hS _ hb p
  simpa [Module.finrank_pi, Fintype.card_fun] using finrank_le_of_span_eq_top htop

end Erdos1083.Partition
