import Submission.Erdos571.Interface

/-! # Finite interpolation charts for the monomial-box coefficient space

Each choice of pivot columns gives a polynomial chart. Its parameters are the
original variables, the coefficients off the pivots, and one shared inverse
determinant. The inverse is only prescribed when lifting an actual solution.
-/

namespace E571Work

open CleanPowerAudit MvPolynomial

noncomputable section

open scoped Classical

private abbrev Poly (W : Type) := MvPolynomial W (ZMod 2)
private abbrev Nonpivot {E M : Type} (p : E ↪ M) := {m : M // m ∉ Set.range p}

private def splitPivots {E M : Type} (p : E ↪ M) : E ⊕ Nonpivot p ≃ M :=
  (Equiv.sumCongr (Equiv.ofInjective p p.injective) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range p))

private lemma splitPivots_inl {E M : Type} (p : E ↪ M) (e : E) :
    splitPivots p (.inl e) = p e := rfl

private lemma splitPivots_inr {E M : Type} (p : E ↪ M) (q : Nonpivot p) :
    splitPivots p (.inr q) = q.val := rfl

private abbrev ChartVars (W : Type) (a : ℕ) {E M : Type} (p : E ↪ M) :=
  W ⊕ ((Fin a × Nonpivot p) ⊕ Unit)

private lemma chartSmall {a c n k : ℕ} {W E : Type} [Fintype W] [Fintype E]
    (p : E ↪ Box (Input a c) n) (hcod : Fintype.card W + 1 < k + a * Fintype.card E) :
    Fintype.card (ChartVars W a p) < Fintype.card (Fin k ⊕ Coeff a c n) := by
  have h := Fintype.card_congr (splitPivots p)
  rw [Fintype.card_sum] at h
  simp only [ChartVars, Coeff, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_unit]
  nlinarith only [hcod, congrArg (fun s : ℕ ↦ a * s) h]

/-- Split a row sum along the same column equivalence that indexes the chart outputs. -/
private lemma split_mulVec {E M K : Type} [Fintype E] [Fintype M] [CommSemiring K]
    (p : E ↪ M) [Fintype (Nonpivot p)] (A : Matrix E M K) (v : M → K) :
    (A.submatrix id p).mulVec (v ∘ p) +
      (A.submatrix id (Subtype.val : Nonpivot p → M)).mulVec (v ∘ Subtype.val) = A.mulVec v := by
  funext e
  change (∑ i : E, A e (p i) * v (p i)) + (∑ q : Nonpivot p, A e q.val * v q.val) =
    ∑ m : M, A e m * v m
  simpa only [Fintype.sum_sum_type, splitPivots_inl, splitPivots_inr] using
    (splitPivots p).sum_comp (fun m ↦ A e m * v m)

private def liftPoly {W E M : Type} (a : ℕ) (p : E ↪ M) :
    Poly W →ₐ[ZMod 2] Poly (ChartVars W a p) := rename Sum.inl

private def chartMatrix {a c n : ℕ} {E W : Type} (p : E ↪ Box (Input a c) n)
    (Z : E → Input a c → Poly W) : Matrix E (Box (Input a c) n) (Poly (ChartVars W a p)) :=
  Matrix.of fun e m ↦ liftPoly a p (bind₁ (Z e) (monomial m.val 1))

private def chartOutput {a c n k : ℕ} {E W : Type} [Fintype E] (p : E ↪ Box (Input a c) n)
    (Z : E → Input a c → Poly W) (R : E → Fin a → Poly W) (Y : Fin k → Poly W) :
    Fin k ⊕ Coeff a c n → Poly (ChartVars W a p) :=
  let A := chartMatrix p Z
  Sum.elim (fun l ↦ liftPoly a p (Y l)) fun lm ↦
    blockFormula (X (.inr (.inr ()))) (A.submatrix id p)
      (A.submatrix id (Subtype.val : Nonpivot p → _)) (fun e ↦ liftPoly a p (R e lm.1))
      (fun q ↦ X (.inr (.inl (lm.1, q)))) ((splitPivots p).symm lm.2)

/-- At distinct interpolation inputs there is an invertible chart, and specializing
its inverse token and free coefficients recovers all coefficients, not just the outputs `Y`. -/
private lemma chartCovers {a c n k : ℕ} {E W : Type} [Fintype E]
    (hsize : Fintype.card E - 1 ≤ n) (Z : E → Input a c → Poly W)
    (R : E → Fin a → Poly W) (Y : Fin k → Poly W)
    {K : Type} [Field K] [Algebra (ZMod 2) K] (v : Coeff a c n → K) (w : W → K)
    (hz : Function.Injective (fun e : E ↦ fun t : Input a c ↦ aeval w (Z e t)))
    (hr : ∀ (e : E) (l : Fin a), aeval w (R e l) =
      polynomialValue v (fun t ↦ aeval w (Z e t)) l) :
    ∃ (p : E ↪ Box (Input a c) n) (s : ChartVars W a p → K),
      Sum.elim (fun j ↦ aeval w (Y j)) v = fun j ↦ aeval s (chartOutput p Z R Y j) := by
  let z (e : E) (t : Input a c) := aeval w (Z e t)
  let A : Matrix E (Box (Input a c) n) K := Matrix.of fun e m ↦ eval (z e) (monomial m.val 1)
  obtain ⟨p, hp⟩ := surj_minor A (box_surjective hsize z hz)
  let B := A.submatrix id p
  let N := A.submatrix id (Subtype.val : Nonpivot p → _)
  let s : ChartVars W a p → K :=
    Sum.elim w (Sum.elim (fun q ↦ v (q.1, q.2.val)) (fun _ ↦ B.det⁻¹))
  let f : Poly (ChartVars W a p) →+* K := (aeval s).toRingHom
  have hlift (P : Poly W) : f (liftPoly a p P) = aeval w P := by
    change aeval s (rename Sum.inl P) = _
    rw [aeval_rename]
    rfl
  have hA (e : E) (m : Box (Input a c) n) : f (chartMatrix p Z e m) = A e m := by
    change f (liftPoly a p (bind₁ (Z e) (monomial m.val 1))) = eval (z e) (monomial m.val 1)
    simp only [hlift, aeval_bind₁, aeval_monomial, eval_monomial, map_one, one_mul, z]
  let Bs := (chartMatrix p Z).submatrix id p
  let Ns := (chartMatrix p Z).submatrix id (Subtype.val : Nonpivot p → _)
  have hB : Bs.map f = B := Matrix.ext fun e i ↦ hA e (p i)
  have hN : Ns.map f = N := Matrix.ext fun e q ↦ hA e q.val
  refine ⟨p, s, ?_⟩
  funext j
  rcases j with j | ⟨l, m⟩
  · exact (hlift (Y j)).symm
  · let vec (m : Box (Input a c) n) := v (l, m)
    let d (e : E) := aeval w (R e l)
    have hrow : A.mulVec vec = d := by
      funext e
      change (∑ m, A e m * vec m) = aeval w (R e l)
      rw [hr, polynomialValue]
      exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
    let x (e : E) := vec (p e)
    let u (q : Nonpivot p) := vec q.val
    have he : B.mulVec x + N.mulVec u = d := (split_mulVec p A vec).trans hrow
    have hrec := blockFormula_recovers B N d x u hp he
    let token : Poly (ChartVars W a p) := X (.inr (.inr ()))
    let rhs (e : E) := liftPoly a p (R e l)
    let free (q : Nonpivot p) : Poly (ChartVars W a p) := X (.inr (.inl (l, q)))
    have ht : f token = B.det⁻¹ := aeval_X (R := ZMod 2) s (.inr (.inr ()))
    have hd : f ∘ rhs = d := funext fun e ↦ hlift (R e l)
    have hu : f ∘ free = u := funext fun q ↦ aeval_X (R := ZMod 2) s (.inr (.inl (l, q)))
    change vec m = f (blockFormula token Bs Ns rhs free ((splitPivots p).symm m))
    rw [map_blockFormula, ht, hB, hN, hd, hu, hrec]
    obtain ⟨j, rfl⟩ := (splitPivots p).surjective m
    rw [Equiv.symm_apply_apply]
    cases j <;> rfl

/-- Uniform packing for finite interpolation data. The coefficient condition and
bound are fixed before choosing the extension field, the coefficients, or the points. -/
theorem interpolationPacking (a c n k : ℕ) (J E W : Type) [Fintype J] [Fintype E] [Fintype W]
    (hsize : Fintype.card E - 1 ≤ n) (hcod : Fintype.card W + 1 < k + a * Fintype.card E)
    (Z : J → E → Input a c → MvPolynomial W (ZMod 2))
    (R : J → E → Fin a → MvPolynomial W (ZMod 2)) (Y : J → Fin k → MvPolynomial W (ZMod 2)) :
    ∃ (good : MvPolynomial (Coeff a c n) (ZMod 2)) (D : ℕ), good ≠ 0 ∧
      ∀ (K : Type) [Field K] [Algebra (ZMod 2) K] (v : Coeff a c n → K), aeval v good ≠ 0 →
      ∀ (T : Type) [Fintype T] (pt : T → Bool × (Fin (a+c) → K)), Function.Injective pt →
      (∀ (j : Fin (a+c)) (u : Fin k ↪ T), ∃ (i : J) (w : W → K),
        (∀ l : Fin k, (pt (u l)).2 j = aeval w (Y i l)) ∧
        Function.Injective (fun e : E ↦ fun t : Input a c ↦ aeval w (Z i e t)) ∧
        ∀ (e : E) (l : Fin a), aeval w (R i e l) =
          polynomialValue v (fun t ↦ aeval w (Z i e t)) l) → Fintype.card T ≤ 2 * D^(a+c) := by
  obtain ⟨good, D, hn, hpack⟩ := uniformPacking_of_charts (b := a+c) (k := k) (C := Coeff a c n)
    (fun q : J × (E ↪ Box (Input a c) n) ↦ ChartVars W a q.2) (fun q ↦ chartSmall q.2 hcod)
    (fun q ↦ chartOutput q.2 (Z q.1) (R q.1) (Y q.1))
  refine ⟨good, D, hn, ?_⟩
  intro K _ _ v hv T _ pt hinj cov
  apply hpack K v hv T pt hinj
  intro j u
  obtain ⟨i, w, hY, hz, hr⟩ := cov j u
  obtain ⟨p, s, hs⟩ := chartCovers hsize (Z i) (R i) (Y i) v w hz hr
  refine ⟨(i, p), s, ?_⟩
  rw [show (fun l : Fin k ↦ (pt (u l)).2 j) = (fun l ↦ aeval w (Y i l)) from funext hY]
  exact hs

end

end E571Work
