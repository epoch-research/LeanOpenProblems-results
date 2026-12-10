import Mathlib

/-! Polynomial elimination on interpolation charts. The inverse of the Vandermonde
 determinant is treated as one extra parameter, so no specialization of fractions is needed. -/

noncomputable section
namespace ET.LowerBound
open MvPolynomial

variable {K : Type} [Field K]

/-- More polynomial observables than parameters satisfy a nontrivial polynomial identity. -/
theorem polynomial_relation {U O : Type} [Fintype U] [Fintype O]
    (h : Fintype.card U < Fintype.card O) (f : O → MvPolynomial U K) :
    ∃ p : MvPolynomial O K, p ≠ 0 ∧ ∀ w : U → K, eval (fun i => eval w (f i)) p = 0 := by
  have hd : ¬ AlgebraicIndependent K f := by
    intro hi
    have := hi.cardinalMk_le_trdeg
    rw [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id, Cardinal.mk_fintype, Cardinal.mk_fintype] at this
    exact h.not_ge (by exact_mod_cast this)
  rw [algebraicIndependent_iff] at hd
  push Not at hd
  obtain ⟨p, hp, hn⟩ := hd
  refine ⟨p, hn, fun w => ?_⟩
  have he := congrArg (eval w) hp
  change eval w (bind₁ f p) = _ at he
  change aeval w (bind₁ f p) = _ at he
  rw [aeval_bind₁, map_zero] at he
  exact he

/-- Specialize the coefficient parameters, leaving a nonzero polynomial in the observables. -/
theorem specialize_relation [Infinite K] {C₀ S : Type} {p : MvPolynomial (C₀ ⊕ S) K} (hp : p ≠ 0) :
    ∃ (c : C₀ → K) (q : MvPolynomial S K), q ≠ 0 ∧
      ∀ z : S → K, eval z q = eval (Sum.elim c z) p := by
  classical
  obtain ⟨w, hw⟩ : ∃ w, eval w p ≠ 0 := by
    by_contra! hh
    exact hp (MvPolynomial.funext (by simpa using hh))
  let c := w ∘ Sum.inl
  let f := Sum.elim (C ∘ c) (X : S → MvPolynomial S K)
  have he (z : S → K) : eval z (bind₁ f p) = eval (Sum.elim c z) p := by
    change aeval z (bind₁ f p) = _
    rw [aeval_bind₁]
    have : (fun i => aeval z (f i)) = Sum.elim c z := by funext i; cases i <;> simp [f]
    rw [this]; rfl
  refine ⟨c, bind₁ f p, ?_, he⟩
  intro hz
  apply hw
  have := he (w ∘ Sum.inr)
  rw [hz, map_zero] at this
  rwa [show Sum.elim c (w ∘ Sum.inr) = w by funext i; cases i <;> rfl, eq_comm] at this

abbrev Coeff (L A : Type) (m : ℕ) := L × A × Fin m

/-- The evaluation law, shared by the graph generator and the interpolation system. -/
def generator {T L A : Type} [CommSemiring T] [Fintype L] {m : ℕ}
    (c : Coeff L A m → T) (p : L → T) (a : A) : T :=
  ∑ l, ∑ j : Fin m, p l ^ (j : ℕ) * c (l, a, j)

/-- A generic interpolation chart. The projected inputs, requested outputs, and
 observed coordinates are arbitrary polynomials in the original vertex parameters. -/
theorem interpolation_relation {V S A L : Type} [Fintype V] [Fintype S] [Fintype A] [Fintype L]
    {m : ℕ} (l : L) (p : L → Fin m → MvPolynomial V K)
    (y : A → Fin m → MvPolynomial V K) (z : S → MvPolynomial V K)
    (hdim : Fintype.card V + 1 < Fintype.card A * m + Fintype.card S) :
    ∃ q : MvPolynomial (Coeff L A m ⊕ S) K, q ≠ 0 ∧
    ∀ (w : V → K) (c : Coeff L A m → K), Function.Injective (fun i => eval w (p l i)) →
      (∀ a i, eval w (y a i) = generator c (fun k => eval w (p k i)) a) →
      eval (Sum.elim c (fun i => eval w (z i))) q = 0 := by
  classical
  let Rest := {k : L // k ≠ l}
  let U := V ⊕ Unit ⊕ Coeff Rest A m
  let liftP : MvPolynomial V K →ₐ[K] MvPolynomial U K := rename Sum.inl
  let free (k : Rest) (a : A) (j : Fin m) : MvPolynomial U K := X (.inr (.inr (k, a, j)))
  let mat := Matrix.vandermonde (fun i => liftP (p l i))
  let rhs (a : A) (i : Fin m) := liftP (y a i) -
    ∑ k : Rest, ∑ j : Fin m, liftP (p k.1 i) ^ (j : ℕ) * free k a j
  let coef : Coeff L A m → MvPolynomial U K := fun (k,a,j) =>
    if h : k = l then X (.inr (.inl ())) * (mat.adjugate.mulVec (rhs a)) j else free ⟨k,h⟩ a j
  have hrest : Fintype.card Rest + 1 = Fintype.card L := by
    have : 0 < Fintype.card L := Fintype.card_pos_iff.mpr ⟨l⟩
    simp [Rest, Fintype.card_subtype_compl, Nat.sub_add_cancel (by omega : 1 ≤ Fintype.card L)]
  have hc : Fintype.card U < Fintype.card (Coeff L A m ⊕ S) := by
    simp only [U, Coeff, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    rw [← hrest, add_mul, one_mul]; omega
  obtain ⟨q, hq, he⟩ := polynomial_relation hc (Sum.elim coef (fun i => liftP (z i)))
  refine ⟨q, hq, fun w c hinj hy => ?_⟩
  let M := Matrix.vandermonde (fun i => eval w (p l i))
  have hdet : M.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hinj
  let u : U → K := Sum.elim w (Sum.elim (fun _ => M.det⁻¹) (fun (k,a,j) => c (k.1,a,j)))
  have hl (f : MvPolynomial V K) : eval u (liftP f) = eval w f := eval_rename ..
  have hm : (eval u).mapMatrix mat = M := by ext i j; simp [RingHom.mapMatrix_apply, mat, M, Matrix.vandermonde_apply, hl]
  have hr (a : A) : (eval u) ∘ rhs a = M.mulVec (fun j => c (l,a,j)) := by
    funext i
    have hi := hy a i
    unfold generator at hi
    rw [Fintype.sum_eq_add_sum_subtype_ne _ l] at hi
    simp only [Function.comp_apply, rhs, map_sub, map_sum, map_mul, map_pow, hl, free, eval_X]
    exact sub_eq_of_eq_add hi
  have hcoe (v : Coeff L A m) : eval u (coef v) = c v := by
    rcases v with ⟨k,a,j⟩
    by_cases h : k = l
    · subst k
      simp only [coef, dif_pos rfl, map_mul, eval_X, RingHom.map_mulVec, hr]
      change M.det⁻¹ * (((eval u).mapMatrix mat.adjugate).mulVec (M.mulVec (fun j => c (l,a,j)))) j = _
      rw [RingHom.map_adjugate, hm, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      simp [Pi.smul_apply, hdet]
    · simp [coef, h, free, u]
  have hout : (fun i => eval u (Sum.elim coef (fun i => liftP (z i)) i)) =
      Sum.elim c (fun i => eval w (z i)) := by funext i; cases i <;> simp [hcoe, hl]
  simpa only [hout] using he u

end ET.LowerBound
