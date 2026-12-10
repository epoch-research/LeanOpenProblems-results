import Submission.P21FrameSamples

/-! # Horizontal samples consisting of entire parametrized sets

Evaluate the intrinsic coordinates at polynomials over the constant field, keeping
parameter variables formal. This gives prime kernels even over finite fields and
includes whole affine lines. No derivation on a function field needs to be assumed.
-/
namespace Erdos1083.P21FrameSamples

open MvPolynomial TranslationFrame FrameDerivation WeightedDescent

noncomputable section

variable {k K H V ι τ ρ : Type*} [Field k] [Field K] [Algebra k K] [Fintype H]

/-- Coefficient differentiation kills polynomials defined over the constant field. -/
lemma lift_map_constants (d : Derivation k K K) (p : MvPolynomial ρ k) :
    lift d 0 (MvPolynomial.map (algebraMap k K) p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [Derivation.leibniz, hp]

/-- Polynomial parametrizations over constants commute with frame coefficient derivatives. -/
lemma aeval_lift_constants {σ : Type*} (d : Derivation k K K) (x : σ → MvPolynomial ρ k)
    (p : MvPolynomial σ K) :
    aeval (MvPolynomial.map (algebraMap k K) ∘ x) (lift d 0 p) =
      lift d 0 (aeval (MvPolynomial.map (algebraMap k K) ∘ x) p) := by
  induction p using MvPolynomial.induction_on with
  | C => simp [MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp_all [Derivation.leibniz, smul_eq_mul, lift_map_constants]

/-- Undoing the moving chart turns its derivation back into coefficient differentiation. -/
lemma undo_lift (d : Derivation k K K) (M : V → H → K) (p : Pol H V K) :
    shear (-M) (lift d (velocity d M) p) = lift d 0 (shear (-M) p) := by
  have canc (q : Pol H V K) : shear M (shear (-M) q) = q := DFunLike.congr_fun (shear_neg_comp M) q
  apply (equi M).injective
  change shear M (shear (-M) _) = shear M (lift d 0 _)
  rw [canc, ← commute_shear, canc]

/-- Undo the chart and substitute all physical coordinates by their parametrizations. -/
def paramEval (M : V → H → K) (x : V ⊕ H → MvPolynomial ρ k) :
    Pol H V K →ₐ[K] MvPolynomial ρ K :=
  (aeval (MvPolynomial.map (algebraMap k K) ∘ x)).comp (shear (-M))

@[simp] theorem paramEval_hidden (M : V → H → K) (x : V ⊕ H → MvPolynomial ρ k) (j : H) :
    paramEval M x (X (.inr j)) = MvPolynomial.map (algebraMap k K) (x (.inr j)) := by
  simp [paramEval]

theorem paramEval_visible (M : V → H → K) (x : V ⊕ H → MvPolynomial ρ k) (i : V) :
    paramEval M x (X (.inl i)) = MvPolynomial.map (algebraMap k K) (x (.inl i)) -
      ∑ j, C (M i j) * MvPolynomial.map (algebraMap k K) (x (.inr j)) := by
  simp [paramEval, hiddenLinear, sub_eq_add_neg, MvPolynomial.algebraMap_eq]

theorem paramEval_frame (d : Derivation k K K) (M : V → H → K) (x : V ⊕ H → MvPolynomial ρ k)
    (p : Pol H V K) : paramEval M x (lift d (velocity d M) p) = lift d 0 (paramEval M x p) := by
  simp only [paramEval, AlgHom.comp_apply, undo_lift, aeval_lift_constants]

/-- Genuine horizontal prime samples carrying all parameter values at once. -/
def paramSamples (ders : ι → Derivation k K K) (M : V → H → K) (x : τ → V ⊕ H → MvPolynomial ρ k) :
    Samples (Pol H V K) τ where
  ideal z := RingHom.ker (paramEval M (x z))
  prime _ := RingHom.ker_isPrime _
  horizontal := Horizontal ders M
  fixed z i p hp := by
    change paramEval M (x z) (lift (ders i) (velocity (ders i) M) p) = 0
    rw [paramEval_frame, (show paramEval M (x z) p = 0 from hp), map_zero]

/-- Exact projected-kernel input for a product of positive-dimensional samples. -/
theorem param_hker (ders : ι → Derivation k K K) (M : V → H → K) (x : τ → V ⊕ H → MvPolynomial ρ k)
    (E : Finset τ) : ∀ z ∈ E,
    RingHom.ker (visibleProduct (fun z => paramEval M (x z)) (rename (Sum.inl : V → V ⊕ H)) E) ≤
      ((paramSamples ders M x).ideal z).comap (rename (Sum.inl : V → V ⊕ H)) :=
  visibleProduct_hker _ _ _

/-- Full affine line `o + t*u` in the intrinsic coordinates; the variable `t`
is not specialized when testing for membership in the sample ideal. -/
def lineParams (o u : V ⊕ H → k) (j : V ⊕ H) : MvPolynomial Unit k := C (o j) + C (u j) * X ()

/-- One prime for each entire line, not one prime per closed point. -/
abbrev lineSamples (ders : ι → Derivation k K K) (M : V → H → K) (o u : τ → V ⊕ H → k) :
    Samples (Pol H V K) τ := paramSamples ders M (fun z => lineParams (o z) (u z))

/-- The intrinsic `t`-point of the line, viewed over `K`. -/
def linePoint (o u : V ⊕ H → k) (t : K) (j : V ⊕ H) : K :=
  algebraMap k K (o j) + algebraMap k K (u j) * t

/-- Substituting the radial parameter agrees with the original `TranslationFrame.sample`
at that physical point. In particular the shear has the correct sign. -/
theorem eval_line (M : V → H → K) (o u : V ⊕ H → k) (r : Unit → K) (p : Pol H V K) :
    aeval r (paramEval M (lineParams o u) p) = aeval (sample M
      (linePoint o u (r ()) ∘ Sum.inr) (linePoint o u (r ()) ∘ Sum.inl)) p := by
  have e : (aeval (R := K) r).comp (paramEval M (lineParams o u)) =
      aeval (sample M (linePoint o u (r ()) ∘ Sum.inr) (linePoint o u (r ()) ∘ Sum.inl)) := by
    apply MvPolynomial.algHom_ext
    rintro (i | j)
    · simp [paramEval_visible, sample, linePoint, lineParams]
    · simp [sample, linePoint, lineParams]
  exact DFunLike.congr_fun e p

/-- Over an infinite frame field, membership means vanishing at *every* point on the line. -/
theorem mem_lineSamples_iff [Infinite K] (ders : ι → Derivation k K K) (M : V → H → K)
    (o u : τ → V ⊕ H → k) (z : τ) (p : Pol H V K) :
    p ∈ (lineSamples ders M o u).ideal z ↔ ∀ t : K, aeval (sample M
      (linePoint (o z) (u z) t ∘ Sum.inr) (linePoint (o z) (u z) t ∘ Sum.inl)) p = 0 := by
  change paramEval M (lineParams (o z) (u z)) p = 0 ↔ _
  constructor
  · intro h t
    rw [← eval_line M (o z) (u z) (fun _ => t) p, h, map_zero]
  · intro h
    apply MvPolynomial.funext
    intro r
    change aeval r (paramEval M (lineParams (o z) (u z)) p) = aeval r (0 : MvPolynomial Unit K)
    rw [eval_line, map_zero]
    exact h (r ())

end
end Erdos1083.P21FrameSamples
