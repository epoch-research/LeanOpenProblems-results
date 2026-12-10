import Submission.E571.LowerInterpolation

/-! # A polynomial identity uniform in all graph realizations

`V` indexes the scalar coordinates of all vertices of a small glued power. The maps
`xi`, `yi`, `zi` specify which coordinates are used by each input, output, and
observed variable. For each of the finitely many patterns of such indices and pivot
forms we parametrize the solutions polynomially, and multiply their dependence relations.
-/

namespace E571.Lower
open MvPolynomial Finset Function Matrix
noncomputable section

private theorem polynomial_dependence {k T N : Type} [Field k] [Fintype T] [Fintype N]
    (hlt : Fintype.card T < Fintype.card N) (f : N → MvPolynomial T k) :
    ∃ P : MvPolynomial N k, P ≠ 0 ∧ aeval f P = 0 := by
  by_contra! hn
  have ha : AlgebraicIndependent k f := algebraicIndependent_iff.mpr fun P h => by
    by_contra h'; exact hn P h' h
  have hh := ha.cardinalMk_le_trdeg
  simp only [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id, Cardinal.mk_fintype,
    Nat.cast_le] at hh
  omega

section Chart
variable {k D A H V : Type} [Field k] [Fintype k] [Fintype D] {r : ℕ}
variable (j : k) (xi : Fin r → D → V) (yi : Fin r → A → V) (zi : H → V)

private abbrev Other (j : k) (A : Type) (r : ℕ) := {j' : k // j' ≠ j} × A × Fin r
private abbrev Params (j : k) (A V : Type) (r : ℕ) := V ⊕ Other j A r ⊕ Unit

/-- The same formula takes values either in a polynomial ring or at a field point. -/
private def chart {B : Type} [CommRing B] [Algebra k B] (v : V → B)
    (o : Other j A r → B) (d : B) : H ⊕ Coeff k A r → B := by
  classical
  let x e u := v (xi e u)
  let residual a e := v (yi e a) - ∑ j' : {j' : k // j' ≠ j},
    block (fun i => o (j',a,i)) (form j'.val (x e))
  exact Sum.elim (fun i => v (zi i)) fun ⟨j',a,i⟩ => if he : j' = j then
    recover (fun e => form j (x e)) (residual a) d i else o (⟨j',he⟩,a,i)

private theorem chart_map {B C : Type} [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]
    (φ : B →ₐ[k] C) (v : V → B) (o : Other j A r → B) (d : B) (i : H ⊕ Coeff k A r) :
    φ (chart j xi yi zi v o d i) =
      chart j xi yi zi (fun u => φ (v u)) (fun c => φ (o c)) (φ d) i := by
  classical
  rcases i with i|⟨j',a,i⟩
  · rfl
  · by_cases he : j' = j
    · simp only [chart, Sum.elim_inr, dif_pos he]
      rw [show φ (recover _ _ _ _) = _ from map_recover φ.toRingHom _ _ _ _]
      simp [block]
    · simp [chart, he]

private theorem chart_hits {K : Type} [Field K] [Algebra k K]
    (θ : Coeff k A r → K) (v : V → K)
    (hs : Injective fun e => form j (fun d => v (xi e d)))
    (hy : ∀ e a, v (yi e a) = output θ (fun d => v (xi e d)) a) :
    ∃ par : Params j A V r → K,
      chart j xi yi zi (fun u => par (.inl u)) (fun c => par (.inr (.inl c)))
        (par (.inr (.inr ()))) = Sum.elim (fun i => v (zi i)) θ := by
  classical
  let s e := form j (fun d => v (xi e d))
  let o (c : Other j A r) := θ (c.1.val, c.2)
  let d := (vandermonde s).det⁻¹
  refine ⟨Sum.elim v (Sum.elim o (fun _ => d)), ?_⟩
  have hres (a : A) (e : Fin r) : v (yi e a) - ∑ j' : {j' : k // j' ≠ j},
      block (fun i => o (j',a,i)) (form j'.val (fun d => v (xi e d))) =
        block (fun i => θ (j,a,i)) (s e) := by
    rw [hy, output, Fintype.sum_eq_add_sum_subtype_ne _ j]; simp [o, s]
  funext i
  rcases i with i|⟨j',a,i⟩
  · rfl
  · by_cases he : j' = j
    · subst j'
      simpa only [chart, ↓reduceDIte, Sum.elim_inr, Sum.elim_inl, hres] using
        (recover_block s (fun i => θ (j,a,i)) hs i)
    · simp [chart, he, o]

set_option maxHeartbeats 1200000 in
private theorem chart_relation [Fintype A] [Fintype H] [Fintype V]
    (hv : Fintype.card V + 1 < Fintype.card H + Fintype.card A * r) :
    ∃ P : MvPolynomial (H ⊕ Coeff k A r) k, P ≠ 0 ∧
      ∀ (K : Type) [Field K] [Algebra k K] (θ : Coeff k A r → K) (v : V → K),
      Injective (fun e => form j (fun d => v (xi e d))) →
      (∀ e a, v (yi e a) = output θ (fun d => v (xi e d)) a) →
      aeval (Sum.elim (fun i => v (zi i)) θ) P = 0 := by
  classical
  have hj : Fintype.card {j' : k // j' ≠ j} + 1 = Fintype.card k := by
    rw [Fintype.card_subtype_compl (fun j' : k => j' = j), Fintype.card_subtype_eq]
    have := Fintype.card_pos (α := k); omega
  have hc : Fintype.card (Params j A V r) < Fintype.card (H ⊕ Coeff k A r) := by
    simp only [Params, Other, Coeff, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_unit]
    rw [← hj, add_mul, one_mul]; omega
  let v : V → MvPolynomial (Params j A V r) k := fun u => X (.inl u)
  let o : Other j A r → MvPolynomial (Params j A V r) k := fun c => X (.inr (.inl c))
  let d : MvPolynomial (Params j A V r) k := X (.inr (.inr ()))
  obtain ⟨P, hP, hp⟩ := polynomial_dependence hc (chart j xi yi zi v o d)
  refine ⟨P, hP, ?_⟩
  intro K _ _ θ v' hs hy
  obtain ⟨par, he⟩ := chart_hits j xi yi zi θ v' hs hy
  let φ := (aeval par : MvPolynomial (Params j A V r) k →ₐ[k] K)
  have he' : (fun i => φ (chart j xi yi zi v o d i)) = Sum.elim (fun i => v' (zi i)) θ := by
    simp only [chart_map, φ, v, o, d, aeval_X]; exact he
  rw [← he', ← comp_aeval_apply, hp, map_zero]

end Chart

set_option maxHeartbeats 1000000 in
/-- All finite indexing choices, and all field extensions, satisfy a *single* dependence.
Only the number of available vertex coordinates enters the dimension inequality. -/
theorem uniform_relation (k D A H V : Type) [Field k] [Fintype k] [Fintype D] [Fintype A]
    [Fintype H] [Fintype V] (r : ℕ) (hk : r * r * Fintype.card D < Fintype.card k)
    (hv : Fintype.card V + 1 < Fintype.card H + Fintype.card A * r) :
    ∃ P : MvPolynomial (H ⊕ Coeff k A r) k, P ≠ 0 ∧
      ∀ (K : Type) [Field K] [Algebra k K] (θ : Coeff k A r → K) (v : V → K)
        (xi : Fin r → D → V) (yi : Fin r → A → V) (zi : H → V),
      Injective (fun e d => v (xi e d)) →
      (∀ e a, v (yi e a) = output θ (fun d => v (xi e d)) a) →
      aeval (Sum.elim (fun i => v (zi i)) θ) P = 0 := by
  classical
  let Choices := k × (Fin r → D → V) × (Fin r → A → V) × (H → V)
  let poly (t : Choices) := (chart_relation t.1 t.2.1 t.2.2.1 t.2.2.2 hv).choose
  have spec (t : Choices) := (chart_relation t.1 t.2.1 t.2.2.1 t.2.2.2 hv).choose_spec
  refine ⟨∏ t, poly t, prod_ne_zero_iff.mpr (fun t _ => (spec t).1), ?_⟩
  intro K _ _ θ v xi yi zi hx hy
  obtain ⟨j, hj⟩ := exists_separating_form hk _ hx
  rw [map_prod]
  exact prod_eq_zero (i := (⟨j,xi,yi,zi⟩ : Choices)) (mem_univ _) ((spec (⟨j,xi,yi,zi⟩ : Choices)).2 K θ v hj hy)

end
end E571.Lower
