import Submission.RootedPowerCore

/-! # Scalar grids for families of polynomial edge equations

A finite collection of systems may use different coordinate projections (including different
orientations), but all use the *same* box of coefficients. Only injectively marked tuples
need be realized. No chart, pivot choice, or polynomial relation is an input to the main lemma.
-/

namespace PowerAlgebra

open MvPolynomial
open scoped Classical

/-- The exponent of each input coordinate is in `[0,d]`. -/
abbrev Box (H : Type) (d : ℕ) := H → Fin (d + 1)

/-- Evaluate one output of the coefficient array at the interpolation input `x`. -/
noncomputable def boxEval {H O K : Type} [Fintype H] [CommSemiring K] {d : ℕ}
    (c : O × Box H d → K) (x : H → K) (o : O) : K :=
  ∑ m : Box H d, (∏ j, x j ^ (m j : ℕ)) * c (o, m)

private abbrev Rest {E M : Type} (g : E ↪ M) := {m : M // m ∉ Set.range g}

private noncomputable def splitCols {E M : Type} (g : E ↪ M) : E ⊕ Rest g ≃ M :=
  ((Equiv.ofInjective g g.injective).sumCongr (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range g))

private theorem splitCols_left {E M : Type} (g : E ↪ M) (i : E) :
    splitCols g (.inl i) = g i := rfl

private theorem splitCols_right {E M : Type} (g : E ↪ M) (j : Rest g) :
    splitCols g (.inr j) = j.val := rfl

/-- Reindex the core split chart back into the original common coefficient array. -/
private theorem pivot_family {k U E M O Z : Type} [Field k] [Fintype E] [DecidableEq E]
    [Fintype M] (A : Matrix E M (MvPolynomial U k))
    (Y : O → E → MvPolynomial U k) (mark : Z → MvPolynomial U k) (g : E ↪ M) :
    ∃ f : (Z ⊕ (O × M)) → MvPolynomial (U ⊕ ((O × Rest g) ⊕ Unit)) k,
      ∀ (K : Type) [Field K] [Algebra k K] (v : U → K) (c : O × M → K),
        ((A.map (aeval v)).submatrix id g).det ≠ 0 →
        (∀ o, (A.map (aeval v)).mulVec (fun m => c (o,m)) = fun i => aeval v (Y o i)) →
        ∃ w, Sum.elim (fun z => aeval v (mark z)) c = fun j => aeval w (f j) := by
  classical
  obtain ⟨φ, hφ⟩ := TreePowerChart.split_linear_chart (A.submatrix id g)
    (A.submatrix id (Subtype.val : Rest g → M)) Y mark
  let reindex : Z ⊕ (O × M) → Z ⊕ (O × (E ⊕ Rest g)) :=
    Sum.map id (fun p => (p.1, (splitCols g).symm p.2))
  refine ⟨fun j => φ (reindex j), ?_⟩
  intro K _ _ v c hd he
  obtain ⟨w, hw⟩ := hφ K v (fun o i => c (o, g i)) (fun o j => c (o, j.val)) hd (by
    intro o
    funext i
    let s (m : M) := aeval v (A i m) * c (o,m)
    calc
      _ = ∑ n : E ⊕ Rest g, s (splitCols g n) := by
        simp [s, Fintype.sum_sum_type, Matrix.mulVec, dotProduct, splitCols_left, splitCols_right]
      _ = ∑ m, s m := (splitCols g).sum_comp s
      _ = _ := congrFun (he o) i)
  refine ⟨w, ?_⟩
  funext j
  rcases j with z | ⟨o,m⟩
  · exact congrFun hw (.inl z)
  · obtain ⟨n, rfl⟩ := (splitCols g).surjective m
    change c (o, splitCols g n) = aeval w (φ (.inr (o, (splitCols g).symm (splitCols g n))))
    rw [Equiv.symm_apply_apply]
    cases n with
    | inl i => exact congrFun hw (.inr (o, .inl i))
    | inr j => exact congrFun hw (.inr (o, .inr j))

/-- **Generic coordinate-projection grid lemma.** `U` indexes all scalar vertex variables,
`E` the rows, `H` the interpolation coordinates, `O` the output equations and `Z` the scalar
marks. A member of the finite family `J` specifies where to read every coordinate. If the
number of variables plus one inverse determinant is strictly below the number of marks plus
independent row equations, suitably specialized coefficients bound every such scalar grid. -/
theorem projection_grid (k : Type) [Field k] {J Z O E H U : Type} [Fintype J] [Fintype Z]
    [Fintype O] [Fintype E] [Fintype H] [Nonempty H] [Fintype U]
    (d : ℕ) (hd : Fintype.card E - 1 ≤ d)
    (input : J → E → H → U) (output : J → O → E → U) (mark : J → Z → U)
    (hdim : Fintype.card U + 1 < Fintype.card Z + Fintype.card O * Fintype.card E) :
    ∃ A B : ℕ, ∀ (K : Type) [Field K] [Fintype K] [Algebra k K], A < Fintype.card K →
      ∃ c : O × Box H d → K, ∀ S : Finset K,
        (∀ z : Z → K, (∀ i, z i ∈ S) → Function.Injective z →
          ∃ (j : J) (v : U → K), (∀ i, v (mark j i) = z i) ∧
            Function.Injective (fun e h => v (input j e h)) ∧
            ∀ o e, boxEval c (fun h => v (input j e h)) o = v (output j o e)) →
        S.card ≤ B := by
  classical
  let M := Box H d
  let Mat (j : J) : Matrix E M (MvPolynomial U k) :=
    fun e m => ∏ h, X (input j e h) ^ (m h : ℕ)
  let Y (j : J) (o : O) (e : E) : MvPolynomial U k := X (output j o e)
  let L (j : J) (i : Z) : MvPolynomial U k := X (mark j i)
  let J' := J × (E ↪ M)
  let I (s : J') := U ⊕ ((O × Rest s.2) ⊕ Unit)
  choose f hf using fun s : J' => pivot_family (Mat s.1) (Y s.1) (L s.1) s.2
  have hthin (s : J') : Fintype.card (I s) < Fintype.card Z + Fintype.card (O × M) := by
    have h := Fintype.card_congr (splitCols s.2)
    rw [Fintype.card_sum] at h
    simp only [I, Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, ← h, Nat.mul_add]
    omega
  obtain ⟨A,B,hAB⟩ := TreePowerChart.clean_chart_grid_avoidance I f hthin
  refine ⟨A,B,?_⟩
  intro K _ _ _ hq
  obtain ⟨c,hc⟩ := hAB K hq
  refine ⟨c, fun S hS => hc S ?_⟩
  intro z hz hi
  obtain ⟨j,v,hm,hu,hy⟩ := hS z hz hi
  let W := (Mat j).map (aeval v)
  have hw (e : E) (m : M) : W e m = ∏ h, v (input j e h) ^ (m h : ℕ) := by
    change aeval v (∏ h, X (input j e h) ^ (m h : ℕ) : MvPolynomial U k) = _
    simp
  have hcol : W.col = fun (m : M) e => ∏ h, v (input j e h) ^ (m h : ℕ) := by
    funext m e; exact hw e m
  obtain ⟨g,hg⟩ := TreePowerChart.exists_pivot W (by
    rw [hcol]; exact TreePowerChart.box_monomial_span _ hu d hd)
  obtain ⟨w,h⟩ := hf (j,g) K v c hg (by
    intro o
    funext e
    change (∑ m, W e m * c (o,m)) = aeval v (X (output j o e))
    simpa only [hw, aeval_X, boxEval] using hy o e)
  refine ⟨(j,g),w,?_⟩
  simpa only [L, aeval_X, hm] using h

#print axioms projection_grid

end PowerAlgebra
