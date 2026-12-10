import Submission.Framework

/-! # Monomial evaluation minors and polynomial nonvanishing on grids

Separating Lagrange polynomials put each standard basis vector in the span of the
monomial evaluation columns. Selecting a basis from the columns gives a pivot minor,
which can be repeated across diagonal blocks.

For nonvanishing, we apply the polynomial grid theorem after extending scalars.
To force distinct coordinates, we include one Vandermonde factor for each pair.
-/

namespace E571

open MvPolynomial
open scoped BigOperators

/-- Exponents bounded by `m` separately in each variable. -/
abbrev Mono (D : Type) (m : ℕ) := D → Fin (m + 1)

/-- Evaluation of the monomial with exponent vector `a` at `x`. -/
def monVal {D K : Type} [Fintype D] [CommMonoid K] {m : ℕ}
    (x : D → K) (a : Mono D m) : K := ∏ i, x i ^ (a i).val

section Interpolation

variable {D U K : Type} [Fintype D] [Fintype U] [Field K] {m : ℕ}

omit [Fintype U] in
/-- Evaluating a polynomial of total degree at most `m` uses only columns indexed by
`Mono D m`. No restriction on the evaluation points is needed for this inclusion. -/
private theorem eval_mem_monVal_span (p : U → D → K) (q : MvPolynomial D K)
    (hq : q.totalDegree ≤ m) :
    (fun i => eval (p i) q) ∈
      Submodule.span K (Set.range (fun a : Mono D m => fun i => monVal (p i) a)) := by
  classical
  let v (a : Mono D m) := fun i => monVal (p i) a
  have heval : (fun i => eval (p i) q) =
      ∑ t ∈ q.support, (fun i => eval (p i) (monomial t (q.coeff t))) := by
    funext i
    rw [Finset.sum_apply, ← map_sum, support_sum_monomial_coeff]
  rw [heval]
  refine Submodule.sum_mem _ fun t ht => ?_
  let a : Mono D m := fun d => ⟨t d, Nat.lt_succ_of_le
    (((monomial_le_degreeOf d ht).trans (q.degreeOf_le_totalDegree d)).trans hq)⟩
  have hcol : (fun i => eval (p i) (monomial t (q.coeff t))) = q.coeff t • v a := by
    funext i
    simp only [eval_monomial, Finsupp.prod_pow, Pi.smul_apply, smul_eq_mul, v, monVal, a]
  rw [hcol]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

/-- The bounded monomial evaluation columns span all functions on the sample. -/
theorem monVal_span_eq_top (p : U → D → K) (hp : Function.Injective p)
    (hm : Fintype.card U ≤ m) :
    Submodule.span K (Set.range (fun a : Mono D m => fun i => monVal (p i) a)) = ⊤ := by
  classical
  apply top_unique
  rw [← (Pi.basisFun K U).span_eq, Submodule.span_le]
  rintro _ ⟨u, rfl⟩
  let Other := {v : U // v ≠ u}
  have hdiff (v : Other) : ∃ d, p u d ≠ p v.val d := by
    by_contra! h
    exact v.property (hp (funext h)).symm
  choose d hd using hdiff
  -- The factor for `v` vanishes at `v` and takes value one at `u`.
  let b (v : Other) : MvPolynomial D K :=
    C ((p u (d v) - p v.val (d v))⁻¹) * (X (d v) - C (p v.val (d v)))
  have hb (v : Other) : (b v).totalDegree ≤ 1 := calc
    _ ≤ _ := totalDegree_mul _ _
    _ ≤ 1 := by
      simpa only [totalDegree_C, zero_add, totalDegree_X] using
        totalDegree_sub_C_le (X (d v) : MvPolynomial D K) (p v.val (d v))
  have hdeg : (∏ v, b v).totalDegree ≤ m := calc
    _ ≤ ∑ v, (b v).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ _v : Other, 1 := Finset.sum_le_sum fun v _ => hb v
    _ = Fintype.card Other := by simp
    _ ≤ Fintype.card U := Fintype.card_subtype_le _
    _ ≤ m := hm
  have heval : (fun i => eval (p i) (∏ v, b v)) = Pi.single u 1 := by
    funext i
    rw [map_prod]
    by_cases hi : i = u
    · subst i
      rw [Pi.single_eq_same]
      apply Finset.prod_eq_one
      intro v _
      simp [b, sub_ne_zero.mpr (hd v)]
    · rw [Pi.single_eq_of_ne hi]
      apply Finset.prod_eq_zero (Finset.mem_univ (⟨i, hi⟩ : Other))
      simp [b]
  rw [Pi.basisFun_apply, ← heval]
  exact eval_mem_monVal_span p _ hdeg

/-- Evaluation with arbitrary bounded-monomial coefficients is surjective. -/
theorem monVal_surjective [DecidableEq D] (p : U → D → K) (hp : Function.Injective p)
    (hm : Fintype.card U ≤ m) :
    Function.Surjective (fun c : Mono D m → K => fun i => ∑ a, monVal (p i) a * c a) := by
  let A : Matrix U (Mono D m) K := Matrix.of fun i a => monVal (p i) a
  change Function.Surjective A.mulVecLin
  rw [← LinearMap.range_eq_top, Matrix.range_mulVecLin]
  exact monVal_span_eq_top p hp hm

/-- From any spanning family of columns, select a nonsingular square minor using all rows. -/
theorem exists_pivot_of_span_col {C : Type} [DecidableEq U] (A : Matrix U C K)
    (hA : Submodule.span K (Set.range A.col) = ⊤) :
    ∃ pv : U ↪ C, (Matrix.of fun i j => A i (pv j)).det ≠ 0 := by
  obtain ⟨I, a, ha, hspan, hind⟩ := exists_linearIndependent' K A.col
  let b := Module.Basis.mk hind (hspan.trans hA).ge
  let e : U ≃ I := (Pi.basisFun K U).indexEquiv b
  refine ⟨e.toEmbedding.trans ⟨a, ha⟩, Matrix.nonsingular_iff_det_ne_zero.mp
    (Matrix.Nonsingular.of_linearIndependent_col ?_)⟩
  exact hind.comp e e.injective

/-- A square monomial evaluation minor that is nonzero on the given distinct points. -/
theorem exists_monVal_pivot [DecidableEq U] (p : U → D → K) (hp : Function.Injective p)
    (hm : Fintype.card U ≤ m) :
    ∃ pv : U ↪ Mono D m, (Matrix.of fun i j => monVal (p i) (pv j)).det ≠ 0 :=
  exists_pivot_of_span_col (Matrix.of fun i a => monVal (p i) a) (monVal_span_eq_top p hp hm)

end Interpolation

/-- The rectangular evaluation matrix with rows `(f,i)` and columns `(g,a)`.
Its `f,g` block is the monomial evaluation matrix if `f = g`, and zero otherwise. -/
def blockMonVal (F : Type) [DecidableEq F] {D U K : Type} [Fintype D] [CommMonoidWithZero K]
    {m : ℕ} (p : U → D → K) : Matrix (F × U) (F × Mono D m) K :=
  Matrix.of fun i j => if i.1 = j.1 then monVal (p i.2) j.2 else 0

section Blocks

variable (F : Type) [Fintype F] [DecidableEq F] {D U K : Type}
    [Fintype D] [Fintype U] [DecidableEq U] {m : ℕ}

/-- Repeating the same pivot in every diagonal block raises its determinant to `card F`. -/
theorem blockMonVal_pivot_det [CommRing K] (p : U → D → K) (pv : U ↪ Mono D m) :
    (Matrix.of fun i j : F × U => blockMonVal F p i (j.1, pv j.2)).det =
      (Matrix.of fun i j => monVal (p i) (pv j)).det ^ Fintype.card F := by
  let B : Matrix U U K := Matrix.of fun i j => monVal (p i) (pv j)
  let e := Equiv.prodComm F U
  change ((Matrix.blockDiagonal fun _ : F => B).submatrix e e).det = B.det ^ Fintype.card F
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal]
  simp

/-- A full-row nonzero minor in the rectangular block evaluation matrix. -/
theorem exists_blockMonVal_pivot [Field K] (p : U → D → K) (hp : Function.Injective p)
    (hm : Fintype.card U ≤ m) :
    ∃ pv : F × U ↪ F × Mono D m, (Matrix.of fun i j => blockMonVal F p i (pv j)).det ≠ 0 := by
  obtain ⟨pv, hd⟩ := exists_monVal_pivot p hp hm
  refine ⟨(Function.Embedding.refl F).prodMap pv, ?_⟩
  change (Matrix.of fun i j : F × U => blockMonVal F p i (j.1, pv j.2)).det ≠ 0
  rw [blockMonVal_pivot_det]
  exact pow_ne_zero _ hd

end Blocks

section Grid

variable {S K : Type} [Field K]

/-- A nonzero polynomial cannot vanish on a box with each side larger than the
corresponding individual degree. `S` itself need not be finite. -/
theorem exists_eval_ne_zero_on_grid (P : MvPolynomial S K) (hP : P ≠ 0)
    (T : S → Finset K) (hT : ∀ i, P.degreeOf i < (T i).card) :
    ∃ x : S → K, (∀ i, x i ∈ T i) ∧ eval x P ≠ 0 := by
  classical
  obtain ⟨n, f, hf, q, rfl⟩ := exists_fin_rename P
  have hq : q ≠ 0 := fun h => hP (by rw [h, map_zero])
  have hdeg (i : Fin n) : q.degreeOf i < (T (f i)).card := by
    simpa only [degreeOf_rename_of_injective hf] using hT (f i)
  obtain ⟨y, hy, hval⟩ : ∃ y : Fin n → K, (∀ i, y i ∈ T (f i)) ∧ eval y q ≠ 0 := by
    by_contra! h
    exact hq (eq_zero_of_eval_zero_at_prod_finset q (fun i => T (f i)) hdeg h)
  choose z hz using fun i => Finset.card_pos.mp (Nat.zero_lt_of_lt (hT i))
  refine ⟨Function.extend f y z, ?_, ?_⟩
  · intro i
    by_cases hi : ∃ j, f j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [hf.extend_apply]
      exact hy j
    · rw [Function.extend_apply' y z i hi]
      exact hz i
  · rwa [eval_rename, Function.extend_comp hf]

/-- The grid can lie in an extension field of the coefficient field. -/
theorem exists_aeval_ne_zero_on_grid {k : Type} [Field k] [Algebra k K]
    (P : MvPolynomial S k) (hP : P ≠ 0) (T : S → Finset K)
    (hT : ∀ i, P.degreeOf i < (T i).card) :
    ∃ x : S → K, (∀ i, x i ∈ T i) ∧ aeval x P ≠ 0 := by
  classical
  let f := algebraMap k K
  have hf : Function.Injective f := (algebraMap k K).injective
  have hQ : map f P ≠ 0 := by simpa using (map_injective f hf).ne hP
  have hdeg (i : S) : (map f P).degreeOf i < (T i).card := by
    simpa only [degreeOf_def, degrees_map_of_injective P hf] using hT i
  obtain ⟨x, hx, hn⟩ := exists_eval_ne_zero_on_grid (map f P) hQ T hdeg
  exact ⟨x, hx, by simpa only [eval_map, f, aeval_def] using hn⟩

/-- Over any finite extension field of `ZMod 2` strictly larger than the total degree,
there is a specialization with nonzero value. -/
theorem exists_zmod2_aeval_ne_zero [Fintype K] [Algebra (ZMod 2) K]
    (P : MvPolynomial S (ZMod 2)) (hP : P ≠ 0) (hK : P.totalDegree < Fintype.card K) :
    ∃ x : S → K, aeval x P ≠ 0 := by
  have hdeg (i : S) : P.degreeOf i < (Finset.univ : Finset K).card := by
    simpa using (P.degreeOf_le_totalDegree i).trans_lt hK
  obtain ⟨x, -, hx⟩ := exists_aeval_ne_zero_on_grid P hP (fun _ => Finset.univ) hdeg
  exact ⟨x, hx⟩

section Distinct

variable [Fintype S]

/-- Each variable occurs in at most `card S - 1` pairwise-difference factors. -/
private theorem vandermonde_degreeOf_le [LinearOrder S] (i : S) :
    (∏ e ∈ Finset.univ.filter (fun e : S × S => e.1 < e.2),
      (X e.1 - X e.2 : MvPolynomial S K)).degreeOf i ≤ Fintype.card S - 1 := by
  classical
  let E := Finset.univ.filter (fun e : S × S => e.1 < e.2)
  let incident (e : S × S) := i = e.1 ∨ i = e.2
  calc
    _ ≤ ∑ e ∈ E, (X e.1 - X e.2 : MvPolynomial S K).degreeOf i := degreeOf_prod_le i E _
    _ ≤ ∑ e ∈ E, if incident e then 1 else 0 := by
      apply Finset.sum_le_sum
      intro e _
      apply (degreeOf_sub_le i _ _).trans
      simp only [degreeOf_X, incident]
      split_ifs <;> simp_all
    _ = (E.filter incident).card := Finset.sum_boole (R := ℕ) incident E
    _ ≤ (Finset.univ.erase i).card := by
      -- Send an incident ordered pair to its endpoint different from `i`.
      apply Finset.card_le_card_of_injOn (fun e : S × S => if i = e.1 then e.2 else e.1)
      · rintro ⟨a, b⟩ he
        simp [E, incident] at he ⊢
        split_ifs <;> grind
      · rintro ⟨a, b⟩ he ⟨c, d⟩ hf h
        simp [E, incident] at he hf
        change (if i = a then b else a) = (if i = c then d else c) at h
        split_ifs at h <;> grind
    _ = _ := by simp

/-- Distinct coordinates cost an extra `card S - 1` in each individual degree bound:
multiply by the product of the differences `X i - X j` for `i < j`. -/
theorem exists_injective_eval_ne_zero_on_grid (P : MvPolynomial S K) (hP : P ≠ 0)
    (T : S → Finset K) (hT : ∀ i, P.degreeOf i + (Fintype.card S - 1) < (T i).card) :
    ∃ x : S → K, (∀ i, x i ∈ T i) ∧ Function.Injective x ∧ eval x P ≠ 0 := by
  classical
  let : LinearOrder S := WellOrderingRel.isWellOrder.linearOrder
  let E := Finset.univ.filter (fun e : S × S => e.1 < e.2)
  let V : MvPolynomial S K := ∏ e ∈ E, (X e.1 - X e.2)
  have hV : V ≠ 0 := Finset.prod_ne_zero_iff.mpr fun e he =>
    sub_ne_zero.mpr (X_injective.ne (Finset.mem_filter.mp he).2.ne)
  have hdeg (i : S) : (P * V).degreeOf i < (T i).card :=
    (degreeOf_mul_le i P V).trans_lt ((Nat.add_le_add_left
      (vandermonde_degreeOf_le (K := K) i) _).trans_lt (hT i))
  obtain ⟨x, hx, hn⟩ := exists_eval_ne_zero_on_grid (P * V) (mul_ne_zero hP hV) T hdeg
  rw [map_mul, mul_ne_zero_iff] at hn
  refine ⟨x, hx, ?_, hn.1⟩
  have hpair (a b : S) (hab : a < b) : x a ≠ x b := by
    have hv := hn.2
    rw [show V = ∏ e ∈ E, (X e.1 - X e.2) from rfl, map_prod] at hv
    have h := Finset.prod_ne_zero_iff.mp hv (a, b)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩)
    simpa [sub_eq_zero] using h
  intro a b heq
  by_contra hab
  obtain h | h := lt_or_gt_of_ne hab
  · exact hpair a b h heq
  · exact hpair b a h heq.symm

/-- Uniform-subset, total-degree version of the distinct-coordinate grid theorem.
The ordinary total-degree bound alone does not suffice: over `ZMod 2`, `X 0 + X 1 + 1`
vanishes on both ordered pairs of distinct field elements. -/
theorem exists_injective_eval_ne_zero (P : MvPolynomial S K) (hP : P ≠ 0) (T : Finset K)
    (hT : P.totalDegree + (Fintype.card S - 1) < T.card) :
    ∃ x : S → K, (∀ i, x i ∈ T) ∧ Function.Injective x ∧ eval x P ≠ 0 :=
  exists_injective_eval_ne_zero_on_grid P hP (fun _ => T) fun i =>
    (Nat.add_le_add_right (P.degreeOf_le_totalDegree i) _).trans_lt hT

end Distinct
end Grid

end E571
