import Submission.Algebraic.BCElimination
import Submission.Algebraic.BCCounting

/-! # Uniform specialization and marked fibers

All the chart polynomials have integer coefficients. A *single* integer
coefficient vector works modulo all sufficiently large primes. The bound on
the size of a marked fiber is independent of the field and the base point.
-/

namespace BC
open MvPolynomial Finset

/-- Substitute the first block of variables in an integral eliminant. -/
noncomputable def fixParameters {C Z : Type} (c : C → ℤ) :
    MvPolynomial (C ⊕ Z) ℤ →ₐ[ℤ] MvPolynomial Z ℤ :=
  aeval (Sum.elim (MvPolynomial.C ∘ c) X)

theorem aeval_fixParameters {C Z K : Type} [CommRing K] (c : C → ℤ) (z : Z → K)
    (P : MvPolynomial (C ⊕ Z) ℤ) :
    aeval z (fixParameters c P) = aeval (Sum.elim (fun i ↦ (c i : K)) z) P := by
  rw [fixParameters, comp_aeval_apply]
  congr 2
  funext i
  cases i <;> simp

/-- The degree of any coefficient reduction is at most the original degree. -/
theorem totalDegree_map_le {I R S : Type*} [CommSemiring R] [CommSemiring S]
    (h : R →+* S) (P : MvPolynomial I R) : (map h P).totalDegree ≤ P.totalDegree := by
  classical exact Finset.sup_mono (support_map_subset ..)

/-- Fix *one* integer parameter point and a single degree bound. For every
large modulus the residual polynomial in the marker variables is nonzero and
detects evaluations of the original eliminant at those parameters. -/
theorem freeze_eliminant {C Z : Type} {P : MvPolynomial (C ⊕ Z) ℤ} (hn : P ≠ 0) :
    ∃ c : C → ℤ, ∃ D N : ℕ, ∀ n > N, ∃ Q : MvPolynomial Z (ZMod n),
      Q ≠ 0 ∧ Q.totalDegree ≤ D ∧ ∀ z : Z → ZMod n,
        eval z Q = aeval (Sum.elim (fun i ↦ (c i : ZMod n)) z) P := by
  obtain ⟨x, hx⟩ := exists_integer_point hn
  let c := x ∘ Sum.inl
  let z := x ∘ Sum.inr
  let q := fixParameters c P
  have hq : eval z q ≠ 0 := by
    have e := aeval_fixParameters c z P
    have ex : Sum.elim (fun i ↦ (c i : ℤ)) z = x := by funext i; cases i <;> rfl
    simp only [Int.cast_id] at e
    rw [ex] at e
    change eval z (fixParameters c P) ≠ 0
    rw [show eval z (fixParameters c P) = eval x P from e]
    exact hx
  refine ⟨c, q.totalDegree, (eval z q).natAbs, ?_⟩
  intro n hlarge
  let g := Int.castRingHom (ZMod n)
  refine ⟨map g q, ?_, totalDegree_map_le .., ?_⟩
  · intro zero
    have H := MvPolynomial.map_eval g z q
    rw [zero, map_zero] at H
    exact intCast_ne_zero_large hq hlarge H
  · intro y
    rw [← aeval_fixParameters, eval_map]
    rfl

/-- **Marked-fiber lemma** for a finite family of small-dimensional integral
charts. If `S^s` with a common coefficient vector is covered by these charts,
then `S` has uniformly bounded cardinality at our specialization. Other
parameters (roots and edge levels) need not be fixed in the chart family. -/
theorem uniform_chart_grid {C J : Type} [Fintype C] [Fintype J] {s : ℕ}
    {I : J → Type} [∀ j, Fintype (I j)] (f : ∀ j, (C ⊕ Fin s) → MvPolynomial (I j) ℤ)
    (hd : ∀ j, Fintype.card (I j) < Fintype.card C + s) :
    ∃ c : C → ℤ, ∃ D N : ℕ, ∀ p > N, [Fact p.Prime] → ∀ S : Finset (ZMod p),
      (∀ z : Fin s → ZMod p, (∀ i, z i ∈ S) → ∃ j, ∃ x : I j → ZMod p,
        ∀ o, aeval x (f j o) = Sum.elim (fun i ↦ (c i : ZMod p)) z o) → S.card ≤ D := by
  obtain ⟨P, hn, he⟩ := charts_relation f (fun j ↦ by simpa using hd j)
  obtain ⟨c, D, N, h⟩ := freeze_eliminant hn
  refine ⟨c, D, N, ?_⟩
  intro p hp _ S cover
  obtain ⟨Q, hQ, hQD, hz⟩ := h p hp
  refine (grid_side_le S hQ ?_).trans hQD
  intro z hmem
  obtain ⟨j, x, hx⟩ := cover z hmem
  rw [hz, ← funext hx]
  exact chart_specialize (he j) x

end BC
