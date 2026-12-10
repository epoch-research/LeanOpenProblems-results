import Mathlib

/-! A Bézout-type counting lemma for systems with pure diagonal leading powers.
The proof is finite linear algebra on evaluations, over an arbitrary field. -/

noncomputable section
open Finset MvPolynomial
open scoped BigOperators

namespace PowerCount

variable {K σ α : Type*} [Field K] [Fintype σ]

private def mon (z : α → σ → K) (d : σ → ℕ) (u : α) : K := ∏ i, z u i ^ d i

private lemma mon_add (z : α → σ → K) (e d : σ → ℕ) (u : α) :
    mon z (e+d) u = mon z e u * mon z d u := by
  simp only [mon, Pi.add_apply, pow_add, prod_mul_distrib]

private lemma mon_single [DecidableEq σ] (z : α → σ → K) (i : σ) (M : ℕ) (u : α) :
    mon z (Pi.single i M) u = z u i ^ M := by
  unfold mon
  rw [Fintype.prod_eq_single i]
  · simp
  · intro j h
    simp [Pi.single_eq_of_ne h]

private lemma eval_expand (f : MvPolynomial σ K) (a : σ → K) :
    eval a f = ∑ s ∈ f.support, coeff s f * ∏ j, a j ^ s j := by
  conv_lhs => rw [f.as_sum, map_sum]
  simp only [eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero (a i))]

private def boxSpan (z : α → σ → K) (M : ℕ) : Submodule K (α → K) :=
  Submodule.span K (Set.range fun e : σ → Fin M => mon z (fun i => (e i).val))

private lemma mon_mem (z : α → σ → K) (M : ℕ) (g : σ → MvPolynomial σ K)
    (hdeg : ∀ i, (g i).totalDegree < M) (heq : ∀ u i, z u i ^ M = eval (z u) (g i))
    (d : σ → ℕ) : mon z d ∈ boxSpan z M := by
  classical
  induction h : ∑ i, d i using Nat.strong_induction_on generalizing d with
  | h w ih =>
    by_cases hb : ∀ i, d i < M
    · exact Submodule.subset_span ⟨(fun i => ⟨d i, hb i⟩), rfl⟩
    push Not at hb
    obtain ⟨j, hj⟩ := hb
    let e := Function.update d j (d j - M)
    have hd : e + Pi.single j M = d := by
      funext i
      by_cases hh : i = j
      · subst i; simp [e, Nat.sub_add_cancel hj]
      · simp [e, Function.update_of_ne hh, Pi.single_eq_of_ne hh]
    have hw : (∑ i, e i) + M = w := by
      rw [← h, ← hd]
      simp only [Pi.add_apply, sum_add_distrib]
      congr 1
      rw [Fintype.sum_eq_single j] <;> simp_all
    have hrep : mon z d = ∑ s ∈ (g j).support, (coeff s (g j)) • mon z (e + s) := by
      ext u
      rw [← hd, mon_add, mon_single, heq, eval_expand, mul_sum]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mon, Pi.add_apply, pow_add, prod_mul_distrib]
      exact sum_congr rfl fun s _ => by ring
    rw [hrep]
    refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ ?_
    have hsd : (∑ i, s i) < M := by
      simpa only [Finsupp.sum_fintype s (fun (_ : σ) (e : ℕ) => e) (fun _ => rfl)] using (le_totalDegree hs).trans_lt (hdeg j)
    have hlt : (∑ i, (e + s) i) < w := by
      simp only [Pi.add_apply, sum_add_distrib]
      omega
    exact ih _ hlt _ rfl

private lemma eval_mem (z : α → σ → K) (M : ℕ) (g : σ → MvPolynomial σ K)
    (hdeg : ∀ i, (g i).totalDegree < M) (heq : ∀ u i, z u i ^ M = eval (z u) (g i))
    (p : MvPolynomial σ K) : (fun u => eval (z u) p) ∈ boxSpan z M := by
  have hr : (fun u => eval (z u) p) = ∑ s ∈ p.support, coeff s p • mon z s := by
    ext u
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mon]
    exact eval_expand _ _
  rw [hr]
  exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (mon_mem z M g hdeg heq s)

private lemma delta_eval [Fintype α] [DecidableEq α] (z : α → σ → K) (hz : Function.Injective z)
    (a : α) : ∃ p : MvPolynomial σ K, ∀ b, eval (z b) p = (Pi.single a (1 : K) : α → K) b := by
  classical
  have hd (b : α) (hb : b ≠ a) : ∃ i, z a i ≠ z b i := by
    by_contra! hc
    exact hb (hz (funext hc)).symm
  let fac (b : α) : MvPolynomial σ K := if hb : b ≠ a then
    let i := (hd b hb).choose
    C (z a i - z b i)⁻¹ * (X i - C (z b i)) else 1
  have h1 (b : α) : eval (z a) (fac b) = 1 := by
    by_cases hb : b ≠ a
    · simp [fac, hb, sub_ne_zero.mpr (hd b hb).choose_spec]
    · simp [fac, not_ne_iff.mp hb]
  have h0 (b : α) (hb : b ≠ a) : eval (z b) (fac b) = 0 := by simp [fac, hb]
  refine ⟨∏ b, fac b, fun b => ?_⟩
  rw [map_prod]
  by_cases hb : b = a
  · subst b; simp [h1]
  · rw [prod_eq_zero (mem_univ b) (h0 b hb), Pi.single_eq_of_ne hb]

/-- Actual geometric point counting: over any field, a finite injectively indexed family
satisfying `Xᵢ^M = gᵢ(X)` with every right side of total degree `< M` has at most `M^k`
members in `k` variables. Neither algebraic independence nor simplicity of the roots is needed. -/
theorem card_le_of_leading_powers [Fintype α] (z : α → σ → K) (hz : Function.Injective z)
    (M : ℕ) (g : σ → MvPolynomial σ K) (hdeg : ∀ i, (g i).totalDegree < M)
    (heq : ∀ u i, z u i ^ M = eval (z u) (g i)) : Fintype.card α ≤ M ^ Fintype.card σ := by
  classical
  have top : boxSpan z M = ⊤ := by
    refine eq_top_iff.mpr fun v _ => ?_
    rw [← univ_sum_single v]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨p, hp⟩ := delta_eval z hz i
    have hv : Pi.single i (v i) = v i • (fun j => eval (z j) p) := by
      ext j; simp only [Pi.smul_apply, hp, smul_eq_mul]; by_cases hj : j = i
      · subst j; simp
      · simp [Pi.single_eq_of_ne hj]
    rw [hv]
    exact Submodule.smul_mem _ _ (eval_mem z M g hdeg heq p)
  simpa using finrank_le_of_span_eq_top (R := K) top

end PowerCount
#print axioms PowerCount.card_le_of_leading_powers
