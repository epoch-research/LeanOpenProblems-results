import Mathlib

/-! A chart-elimination lemma for incidence constraints linear in polynomial coefficients. -/

namespace Erdos571.PolynomialLower

open MvPolynomial Fintype
open scoped Matrix

variable {F V E M A Z : Type} [Field F] [Fintype V] [Fintype E] [DecidableEq E] [Fintype M]
  [Fintype A] [Fintype Z]

/-- More polynomial coordinates than parameters satisfy a polynomial relation that
persists after every specialization. -/
private lemma dependence {Y W : Type} [Fintype Y] [Fintype W] (q : W → MvPolynomial Y F)
    (h : card Y < card W) : ∃ P : MvPolynomial W F, P ≠ 0 ∧
      ∀ (K : Type) [Field K] [Algebra F K] (y : Y → K),
        aeval (fun w => aeval y (q w)) P = 0 := by
  classical
  have h' : ¬ AlgebraicIndependent F q := by
    intro hi
    have hle := hi.cardinalMk_le_trdeg
    rw [MvPolynomial.trdeg_of_isDomain] at hle
    simp [Cardinal.mk_fintype, not_le_of_gt h] at hle
  rw [algebraicIndependent_iff] at h'
  push Not at h'
  obtain ⟨P, hp, hp0⟩ := h'
  refine ⟨P, hp0, ?_⟩
  intro K _ _ y
  rw [← aeval_bind₁]
  change aeval y (aeval q P) = 0
  rw [hp, map_zero]

private lemma oneChart {N : Type} [Fintype N] (g : (E ⊕ N) ≃ M)
    (P : Matrix E M (MvPolynomial V F)) (Q : Z → MvPolynomial V F)
    (hdim : card V + card A * card N + 1 < card A * card M + card Z) :
    ∃ L : MvPolynomial ((A × M) ⊕ Z) F, L ≠ 0 ∧
      ∀ (K : Type) [Field K] [Algebra F K] (v : V → K) (c : A × M → K),
        (∀ a e, ∑ j : M, aeval v (P e j) * c (a,j) = 0) →
        Matrix.det (fun e i : E => aeval v (P e (g (Sum.inl i)))) ≠ 0 →
        aeval (Sum.elim c (fun z => aeval v (Q z))) L = 0 := by
  classical
  let Y := V ⊕ (A × N) ⊕ Unit
  let R := MvPolynomial Y F
  let p : Matrix E M R := fun e j => rename Sum.inl (P e j)
  let D : Matrix E E R := fun e i => p e (g (Sum.inl i))
  let C0 (a : A) (j : N) : R := X (Sum.inr (Sum.inl (a,j)))
  let I0 : R := X (Sum.inr (Sum.inr ()))
  let RHS (a : A) (e : E) : R := -(∑ j : N, p e (g (Sum.inr j)) * C0 a j)
  let C1 (a : A) (i : E) : R := I0 * (D.adjugate *ᵥ RHS a) i
  let Xp : ((A × M) ⊕ Z) → R := Sum.elim
    (fun s : A × M => Sum.elim (C1 s.1) (C0 s.1) (g.symm s.2)) (fun z => rename Sum.inl (Q z))
  obtain ⟨L,hL,hzero⟩ := dependence Xp (by simpa [Y, add_assoc] using hdim)
  refine ⟨L,hL,?_⟩
  intro K _ _ v c eqs detne
  let d : Matrix E E K := fun e i => aeval v (P e (g (.inl i)))
  let x (a : A) (i : E) := c (a,g (.inl i))
  let y : Y → K := Sum.elim v (Sum.elim (fun t : A × N => c (t.1,g (.inr t.2))) (fun _ => d.det⁻¹))
  have hevalP (e j) : aeval y (p e j) = aeval v (P e j) := by
    exact aeval_rename Sum.inl y (P e j)
  have hevalD : (aeval y).mapMatrix D = d := by
    ext e i
    exact hevalP e (g (.inl i))
  have hevalAdj (e i : E) : aeval y (D.adjugate e i) = d.adjugate e i := by
    calc
      _ = ((aeval y).mapMatrix D.adjugate) e i := rfl
      _ = _ := by rw [AlgHom.map_adjugate, hevalD]
  have rhs_eq (a : A) (e : E) : aeval y (RHS a e) = (d *ᵥ x a) e := by
    have hsum := g.sum_comp (fun j => aeval v (P e j) * c (a,j))
    rw [Fintype.sum_sum_type, eqs a e] at hsum
    change _ = ∑ i : E, aeval v (P e (g (.inl i))) * c (a, g (.inl i))
    rw [eq_neg_of_add_eq_zero_left hsum]
    simp [RHS, C0, y, hevalP]
  have h1 (a : A) (i : E) : aeval y (C1 a i) = c (a,g (.inl i)) := by
    have hmul : aeval y ((D.adjugate *ᵥ RHS a) i) = (d.adjugate *ᵥ (d *ᵥ x a)) i := by
      simp [Matrix.mulVec, dotProduct, hevalAdj, rhs_eq]
    change aeval y (I0 * _) = _
    rw [map_mul, hmul, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec]
    simp [I0, y, detne, d, x]
  have evals : (fun w => aeval y (Xp w)) = Sum.elim c (fun z => aeval v (Q z)) := by
    funext w
    obtain ⟨a,j⟩ | z := w
    · obtain ⟨i, rfl⟩ := g.surjective j
      cases i with
      | inl i => simpa [Xp] using h1 a i
      | inr j => simp [Xp,C0,y]
    · exact aeval_rename Sum.inl y (Q z)
  rw [← evals]
  exact hzero K y

/-- On every full-rank incidence chart, a system of coefficient-linear equations
imposes the same nontrivial algebraic obstruction on the coefficients and `Z`
selected vertex-coordinate features. -/
theorem incidence_elim (P : Matrix E M (MvPolynomial V F)) (Q : Z → MvPolynomial V F)
    (hdim : card V + card A * (card M - card E) + 1 < card A * card M + card Z) :
    ∃ L : MvPolynomial ((A × M) ⊕ Z) F, L ≠ 0 ∧
      ∀ (K : Type) [Field K] [Algebra F K] (v : V → K) (c : A × M → K),
        (∀ a e, ∑ j : M, aeval v (P e j) * c (a,j) = 0) →
        (∃ g : E ↪ M, Matrix.det (fun e i : E => aeval v (P e (g i))) ≠ 0) →
        aeval (Sum.elim c (fun z => aeval v (Q z))) L = 0 := by
  classical
  let N (g : E ↪ M) := ↥(Set.range g)ᶜ
  let W (g : E ↪ M) : E ⊕ N g ≃ M :=
    ((Equiv.ofInjective g g.injective).sumCongr (.refl _)).trans (Equiv.Set.sumCompl _)
  have h (g : E ↪ M) := oneChart (W g) P Q (A := A)
    (by simpa only [N, Fintype.card_compl_set, Fintype.card_range] using hdim)
  choose L hL hL' using h
  refine ⟨∏ g, L g, Finset.prod_ne_zero_iff.mpr (fun g _ => hL g),?_⟩
  intro K _ _ v c eqs ⟨g,hg⟩
  rw [map_prod]
  exact Finset.prod_eq_zero_iff.mpr ⟨g,Finset.mem_univ _,hL' g K v c eqs hg⟩


private noncomputable def splitVars {C Z : Type} {F : Type} [Field F] :=
  (renameEquiv F (Equiv.sumComm C Z)).trans (sumAlgEquiv F Z C)

private lemma eval_split {C Z : Type} {F : Type} [Field F] (L : MvPolynomial (C ⊕ Z) F)
    {K : Type} [Field K] [Algebra F K] (c : C → K) (z : Z → K) :
    eval z (map (aeval c).toRingHom (splitVars L)) = aeval (Sum.elim c z) L := by
  induction L using MvPolynomial.induction_on with
  | C a => simp [splitVars]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp =>
    simp only [map_mul,hp]
    cases i <;> simp [splitVars]

/-- A nonzero polynomial in parameters and features cuts out an exceptional
polynomial in parameters. For parameters outside this exceptional locus there
is no large set all of whose tuples of distinct feature values are forbidden. -/
theorem exceptional_grid {C Z : Type} [Fintype Z] (L : MvPolynomial (C ⊕ Z) F) (hL : L ≠ 0) :
    ∃ P : MvPolynomial C F, ∃ B : ℕ, P ≠ 0 ∧
      ∀ (K : Type) [Field K] [Algebra F K] (c : C → K), aeval c P ≠ 0 →
        ∀ (S : Finset K), B ≤ S.card → ∃ z : Z ↪ K, (∀ i, z i ∈ S) ∧ aeval (Sum.elim c z) L ≠ 0 := by
  classical
  let L' : MvPolynomial Z (MvPolynomial C F) := splitVars L
  have hL' : L' ≠ 0 := (map_ne_zero_iff _ (AlgEquiv.injective _)).2 hL
  obtain ⟨s,hs⟩ := support_nonempty.mpr hL'
  let d := L'.totalDegree
  refine ⟨L'.coeff s,card Z * (d+1),mem_support_iff.mp hs,?_⟩
  intro K _ _ c hc S hS
  let f : MvPolynomial Z K := map (aeval c).toRingHom L'
  have hf : f ≠ 0 := fun h => hc (by simpa [f, coeff_map] using congrArg (coeff s) h)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Z × Fin (d+1)) (β := ↥S) (by simpa using hS)
  let h (i : Z) (j : Fin (d+1)) : K := (e (i,j)).val
  have hinj (i : Z) : Function.Injective (h i) := by
    intro x y hxy
    exact (Prod.mk.inj (e.injective (Subtype.ext hxy))).2
  let T (i : Z) : Finset K := Finset.univ.image (h i)
  have hsize (i : Z) : (T i).card = d+1 := by simp [T, Finset.card_image_of_injective _ (hinj i)]
  have hdeg (i : Z) : f.degreeOf i < (T i).card := by
    rw [hsize]
    apply Nat.lt_succ_of_le
    apply (degreeOf_le_totalDegree ..).trans
    exact Finset.sup_mono (MvPolynomial.support_map_subset ..)
  have hex : ∃ x : Z → K, (∀ i, x i ∈ T i) ∧ eval x f ≠ 0 := by
    by_contra! h'
    exact hf (eq_zero_of_eval_zero_at_prod_finset f T hdeg h')
  obtain ⟨z,hz,hzf⟩ := hex
  have hmem (i : Z) : ∃ j, h i j = z i := by simpa [T] using hz i
  choose t ht using hmem
  have hzi : Function.Injective z := by
    intro i j hij
    rw [← ht i, ← ht j] at hij
    exact (Prod.mk.inj (e.injective (Subtype.ext hij))).1
  refine ⟨⟨z,hzi⟩, fun i => ?_, ?_⟩
  · change z i ∈ S
    rw [← ht i]
    exact (e (i, t i)).property
  · exact fun bad => hzf ((eval_split L c z).trans bad)

end Erdos571.PolynomialLower
