import Mathlib

/-!
# Algebraic kernel for the clean rooted-power lower bound

`uniformPacking_of_charts` gives one coefficient condition over F₂ and one packing
bound before any extension field or roots are chosen. `box_surjective`, `surj_minor`,
and `blockFormula_recovers` provide the ingredients to build its polynomial charts.
This file does not define the forbidden `SimpleGraph` or assert the full extremal theorem.
-/

namespace CleanPowerAudit

open MvPolynomial

/-- The elementary small-image (codimension ≥ 1) lemma. -/
theorem chartRelation {I O : Type} [Fintype I] [Fintype O]
    (hlt : Fintype.card I < Fintype.card O) (p : O → MvPolynomial I (ZMod 2)) :
    ∃ h : MvPolynomial O (ZMod 2), h ≠ 0 ∧ bind₁ p h = 0 := by
  classical
  have hn : ¬ AlgebraicIndependent (ZMod 2) p := by
    intro hi
    have hb := hi.cardinalMk_le_trdeg
    have hb' : Fintype.card O ≤ Fintype.card I := by
      simpa [Cardinal.mk_fintype] using hb
    omega
  rw [algebraicIndependent_iff] at hn
  push Not at hn
  obtain ⟨h, hh, hnz⟩ := hn
  exact ⟨h, hnz, hh⟩

/-- Polynomial identities, not just counts, persist under arbitrary extensions. -/
theorem chartRelation_eval {I O : Type} {p : O → MvPolynomial I (ZMod 2)}
    {h : MvPolynomial O (ZMod 2)} (hh : bind₁ p h = 0) (K : Type*) [Field K]
    [Algebra (ZMod 2) K] (u : I → K) : aeval (fun i ↦ aeval u (p i)) h = 0 := by
  rw [← aeval_bind₁, hh, map_zero]

/-- A single low-dimensional parametrization can vary from chart to chart. -/
theorem finiteChartRelation {O J : Type} [Fintype O] [Fintype J]
    (I : J → Type) [∀ j, Fintype (I j)] (hlt : ∀ j, Fintype.card (I j) < Fintype.card O)
    (p : ∀ j, O → MvPolynomial (I j) (ZMod 2)) :
    ∃ h : MvPolynomial O (ZMod 2), h ≠ 0 ∧ ∀ j, bind₁ (p j) h = 0 := by
  classical
  choose H nz rel using fun j => chartRelation (hlt j) (p j)
  refine ⟨∏ j, H j, Finset.prod_ne_zero_iff.mpr (fun j _ ↦ nz j), fun j ↦ ?_⟩
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (rel j)

/-- Specializing coefficients cannot increase any individual variable degree. -/
theorem map_degreeOf_le {I R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (p : MvPolynomial I R) (i : I) : (map f p).degreeOf i ≤ p.degreeOf i := by
  apply degreeOf_le_iff.mpr
  exact fun d hd ↦ (degreeOf_le_iff.mp le_rfl) d (support_map_subset f p hd)

/-- A fixed nonzero polynomial has a nonzero value in every sufficiently large finite extension. -/
theorem largeFieldWitness {I : Type*} [Finite I] {p : MvPolynomial I (ZMod 2)} (hp : p ≠ 0)
    (K : Type*) [Field K] [Algebra (ZMod 2) K] [Fintype K] (hK : p.totalDegree < Fintype.card K) :
    ∃ u : I → K, aeval u p ≠ 0 := by
  classical
  by_contra! bad
  let f := algebraMap (ZMod 2) K
  have hz := eq_zero_of_eval_zero_at_prod_finset (map f p) (fun _ ↦ (Finset.univ : Finset K))
    (fun i ↦ by simpa using (map_degreeOf_le f p i).trans_lt ((degreeOf_le_totalDegree p i).trans_lt hK))
    (fun u _ ↦ by simpa only [f, eval_map, aeval_def] using bad u)
  exact hp ((map_injective f f.injective) (by simpa using hz : map f p = map f 0))

/-- The coefficient condition is chosen over F₂, before any extension K is specified. -/
theorem keepCoefficient {Y C : Type*} {H : MvPolynomial Y (MvPolynomial C (ZMod 2))} (h : H ≠ 0) :
    ∃ good : MvPolynomial C (ZMod 2), good ≠ 0 ∧ ∀ (K : Type*) [Field K] [Algebra (ZMod 2) K]
      (v : C → K), aeval v good ≠ 0 → map (aeval v).toRingHom H ≠ 0 := by
  obtain ⟨d, hd⟩ := exists_coeff_ne_zero h
  refine ⟨H.coeff d, hd, fun K _ _ v hv ↦ ne_zero_iff.mpr ⟨d, ?_⟩⟩
  rwa [coeff_map]

open MvPolynomial Finset

/-- A total-degree-(s−1) delta function on s distinct points, over any field. -/
theorem separator {I V K : Type*} [Fintype I] [DecidableEq I] [Field K]
    (p : I → V → K) (hp : Function.Injective p) (i : I) :
    ∃ L : MvPolynomial V K, L.totalDegree ≤ Fintype.card I - 1 ∧
      ∀ j, eval (p j) L = if j = i then 1 else 0 := by
  classical
  let S := (univ : Finset I).erase i
  have diff : ∀ j : S, ∃ v, p i v ≠ p j v := by
    intro j
    by_contra! h
    exact (ne_of_mem_erase j.property) (hp (funext h)).symm
  choose v hv using diff
  let f (j : S) : MvPolynomial V K := C ((p i (v j) - p j (v j))⁻¹) * (X (v j) - C (p j (v j)))
  refine ⟨∏ j : S, f j, ?_, fun j ↦ ?_⟩
  · have hd (j : S) : (f j).totalDegree ≤ 1 := by
      dsimp [f]
      apply (totalDegree_mul _ _).trans
      simpa using (totalDegree_sub _ _).trans (by simp : max (X (v j) : MvPolynomial V K).totalDegree (C (p j (v j))).totalDegree ≤ 1)
    apply (totalDegree_finsetProd _ _).trans
    calc ∑ j : S, (f j).totalDegree ≤ ∑ _j : S, 1 := sum_le_sum fun j _ ↦ hd j
      _ = _ := by simp [S, card_erase_of_mem]
  · rw [map_prod]
    split_ifs with h
    · subst j
      apply prod_eq_one
      intro t _
      simpa only [f, map_mul, map_sub, eval_C, eval_X] using inv_mul_cancel₀ (sub_ne_zero.mpr (hv t))
    · have hj : j ∈ S := mem_erase.mpr ⟨h, mem_univ _⟩
      apply prod_eq_zero (mem_univ (⟨j, hj⟩ : S))
      simp [f]

open MvPolynomial Module Submodule Set Finset Matrix

/-- Monomial columns with exponents in a fixed box. -/
abbrev Box (V : Type*) (n : ℕ) := {d : V →₀ ℕ // ∀ i, d i ≤ n}

instance {V : Type*} [Finite V] (n : ℕ) : Finite (Box V n) :=
  ((Set.Finite.pi' fun _ : V ↦ Set.finite_le_nat n).preimage DFunLike.coe_injective.injOn).to_subtype

/-- Surjectivity for the monomial-evaluation matrix, with degree independent of the field. -/
theorem box_surjective {V I K : Type*} [Finite V] [Fintype I] [DecidableEq I] [Field K]
    {n : ℕ} [Fintype (Box V n)] (hsize : Fintype.card I - 1 ≤ n) (p : I → V → K)
    (hi : Function.Injective p) : Function.Surjective (Matrix.of fun i (m : Box V n) ↦
      eval (p i) (monomial m.val (1:K))).mulVec := by
  classical
  let M := Matrix.of fun i (m : Box V n) ↦ eval (p i) (monomial m.val (1:K))
  change Function.Surjective M.mulVecLin
  rw [← LinearMap.range_eq_top, Matrix.range_mulVecLin, eq_top_iff]
  rw [← (Pi.basisFun K I).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  obtain ⟨L, deg, ev⟩ := separator p hi i
  let evals : MvPolynomial V K →ₗ[K] (I → K) := LinearMap.pi fun j ↦ (LinearMap.proj (p j)).comp (MvPolynomial.evalₗ K V)
  have memL : L ∈ restrictSupport K {m : V →₀ ℕ | ∀ t, m t ≤ n} := by
    change ↑L.support ⊆ {m : V →₀ ℕ | ∀ t, m t ≤ n}
    intro m hm t
    exact (monomial_le_degreeOf t hm).trans ((degreeOf_le_totalDegree L t).trans (deg.trans hsize))
  have mapped := Submodule.mem_map_of_mem (f := evals) memL
  rw [restrictSupport_eq_span, Submodule.map_span] at mapped
  have hle : evals '' ((fun m : V →₀ ℕ ↦ monomial m (1:K)) '' {m | ∀ t, m t ≤ n}) ⊆ Set.range M.col := by
    rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    exact ⟨⟨m, hm⟩, rfl⟩
  have key : evals L = (Pi.basisFun K I) i := by
    funext j
    simpa [evals, Pi.basisFun_apply, Pi.single_apply] using ev j
  rw [← key]
  exact Submodule.span_mono hle mapped

open Matrix Module Set

/-- Interpolation (surjective evaluation) gives a chart invertible at the actual point. -/
theorem surj_minor {R I J : Type*} [Field R] [Fintype I] [DecidableEq I] [Fintype J]
    (A : Matrix I J R) (surj : Function.Surjective A.mulVec) :
    ∃ e : I ↪ J, (A.submatrix id e).det ≠ 0 := by
  classical
  obtain ⟨B, a, ha, hs, hi⟩ := exists_linearIndependent' R A.col
  let := Fintype.ofInjective a ha
  have sp : Submodule.span R (range (A.col ∘ a)) = ⊤ := by
    rw [hs, ← Matrix.range_mulVecLin, LinearMap.range_eq_top]
    exact surj
  let b := Basis.mk hi sp.ge
  have eq : Fintype.card I = Fintype.card B := by
    simpa only [finrank_pi] using Module.finrank_eq_card_basis b
  let e := Fintype.equivOfCardEq eq
  let j : I ↪ J := ⟨a ∘ e, ha.comp e.injective⟩
  refine ⟨j, ?_⟩
  apply IsUnit.ne_zero
  apply ((A.submatrix id j).isUnit_iff_isUnit_det).mp
  apply linearIndependent_cols_iff_isUnit.mp
  exact hi.comp e e.injective

/-- The same inverse determinant variable serves all right-hand sides. -/
theorem recover_pivot {I R : Type*} [Field R] [Fintype I] [DecidableEq I]
    (B : Matrix I I R) (rhs sol : I → R) (hb : B.det ≠ 0) (h : B *ᵥ sol = rhs) :
    (B.det)⁻¹ • (B.adjugate *ᵥ rhs) = sol := by
  rw [← h, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, smul_smul, inv_mul_cancel₀ hb, one_smul]

open MvPolynomial Finset

open Matrix

/-- With the columns reindexed as pivots + complement, this formula uses ring operations
only, if `w` is passed as an extra variable. Apply to each right hand side with the same `w`. -/
noncomputable def blockFormula {E J R : Type*} [Fintype E] [DecidableEq E] [Fintype J] [CommRing R]
    (w : R) (B : Matrix E E R) (N : Matrix E J R) (d : E → R) (u : J → R) : E ⊕ J → R :=
  Sum.elim (fun i ↦ w * ∑ t, B.adjugate i t * (d t - ∑ j, N t j * u j)) u

/-- Thus the same symbolic formulas parametrize after evaluation over any extension. -/
lemma map_blockFormula {E J R S : Type*} [Fintype E] [DecidableEq E] [Fintype J] [CommRing R] [CommRing S]
    (f : R →+* S) (w : R) (B : Matrix E E R) (N : Matrix E J R) (d : E → R) (u : J → R) (i : E ⊕ J) :
    f (blockFormula w B N d u i) = blockFormula (f w) (B.map f) (N.map f) (f ∘ d) (f ∘ u) i := by
  have adj (a b : E) : f (B.adjugate a b) = (B.map f).adjugate a b :=
    congrFun (congrFun (RingHom.map_adjugate f B) a) b
  cases i with
  | inl e => simp [blockFormula, adj]
  | inr i => rfl

lemma blockFormula_recovers {E J K : Type*} [Fintype E] [DecidableEq E] [Fintype J] [Field K]
    (B : Matrix E E K) (N : Matrix E J K) (d x : E → K) (u : J → K) (hb : B.det ≠ 0)
    (he : B *ᵥ x + N *ᵥ u = d) : blockFormula B.det⁻¹ B N d u = Sum.elim x u := by
  funext e
  cases e with
  | inr j => rfl
  | inl i =>
    exact congrFun (recover_pivot B (d - N *ᵥ u) x hb ((eq_sub_iff_add_eq).mpr he)) i

/-- Make the grid test insensitive to tuples repeating a scalar. -/
noncomputable def distinctPoly (k : ℕ) (R : Type*) [CommRing R] : MvPolynomial (Fin k) R :=
  (Matrix.vandermonde fun i : Fin k ↦ (X i : MvPolynomial (Fin k) R)).det

theorem distinctPoly_ne_zero (k : ℕ) (R : Type*) [CommRing R] [IsDomain R] :
    distinctPoly k R ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr X_injective

theorem eval_distinctPoly {k : ℕ} {K : Type*} [CommRing K] (x : Fin k → K) :
    eval x (distinctPoly k K) = (Matrix.vandermonde x).det := by
  rw [distinctPoly, RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.vandermonde_apply]

/-- Packing bound with tagged b-vectors.  The same polynomial detects the scalar
projection at every coordinate j of k distinct copies with compatible roots. -/
theorem packingBound {b k : ℕ} {Tag T K : Type*} [Fintype Tag] [Fintype T] [Field K]
    (pt : T → Tag × (Fin b → K)) (hinj : Function.Injective pt)
    (P : MvPolynomial (Fin k) K) (hP : P ≠ 0)
    (hvan : ∀ (j : Fin b) (u : Fin k ↪ T), eval (fun i ↦ (pt (u i)).2 j) P = 0) :
    Fintype.card T ≤ Fintype.card Tag * (P * distinctPoly k K).totalDegree ^ b := by
  classical
  let S (j : Fin b) := Finset.univ.image (fun i : T ↦ (pt i).2 j)
  have small (j : Fin b) : (S j).card ≤ (P * distinctPoly k K).totalDegree := by
    by_contra! big
    apply mul_ne_zero hP (distinctPoly_ne_zero k K)
    apply eq_zero_of_eval_zero_at_prod_finset _ (fun _ ↦ S j)
    · exact fun i ↦ (degreeOf_le_totalDegree _ i).trans_lt big
    intro x hx
    rw [map_mul]
    by_cases h : Function.Injective x
    · have hm (i : Fin k) : ∃ u : T, (pt u).2 j = x i := by
        simpa [S] using hx i
      choose u hu using hm
      have hu' : Function.Injective u := fun i i' he => h (by rw [← hu i, ← hu i', he])
      have : eval x P = 0 := by
        simpa only [Function.Embedding.coeFn_mk, hu] using hvan j ⟨u, hu'⟩
      simp [this]
    · have : eval x (distinctPoly k K) = 0 := by
        rw [eval_distinctPoly]; exact not_ne_iff.mp (fun h' ↦ h (Matrix.det_vandermonde_ne_zero_iff.mp h'))
      simp [this]
  let enc (u : T) : Tag × ((j : Fin b) → ↥(S j)) :=
    ((pt u).1, fun j ↦ ⟨(pt u).2 j, mem_image.mpr ⟨u, mem_univ _, rfl⟩⟩)
  have he : Function.Injective enc := by
    intro u v h
    apply hinj
    exact Prod.ext (congrArg (fun w : Tag × ((j : Fin b) → ↥(S j)) ↦ w.1) h) (funext fun j => congrArg (fun w : Tag × ((j : Fin b) → ↥(S j)) ↦ (w.2 j : K)) h)
  calc Fintype.card T ≤ Fintype.card (Tag × ((j : Fin b) → ↥(S j))) := Fintype.card_le_of_injective _ he
    _ = Fintype.card Tag * ∏ j, (S j).card := by simp [Fintype.card_pi]
    _ ≤ Fintype.card Tag * ∏ _ : Fin b, (P * distinctPoly k K).totalDegree := by
      gcongr with i
      exact small _
    _ = _ := by simp

open MvPolynomial

theorem partial_eval {Y C K : Type*} [Field K] [Algebra (ZMod 2) K]
    (v : C → K) (y : Y → K) (H : MvPolynomial (Y ⊕ C) (ZMod 2)) :
    eval y (map (aeval v).toRingHom (sumAlgEquiv (ZMod 2) Y C H)) = aeval (Sum.elim y v) H := by
  induction H using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f j hf => simp only [map_mul, hf]; cases j <;> simp

lemma map_distinctPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (k : ℕ) :
    map f (distinctPoly k R) = distinctPoly k S := by
  simp only [distinctPoly, RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.vandermonde_apply]

/-- A finite collection of polynomial charts too small to dominate the coefficient +
projection space implies a uniform bound on clean packings. No point estimates are assumed:
the field can be any extension of F₂. -/
theorem uniformPacking_of_charts {b k : ℕ} {C J : Type} [Fintype C] [Fintype J]
    (I : J → Type) [∀ j, Fintype (I j)]
    (hlt : ∀ j, Fintype.card (I j) < Fintype.card (Fin k ⊕ C))
    (p : ∀ j, (Fin k ⊕ C) → MvPolynomial (I j) (ZMod 2)) :
    ∃ (good : MvPolynomial C (ZMod 2)) (D : ℕ), good ≠ 0 ∧
      ∀ (K : Type) [Field K] [Algebra (ZMod 2) K] (v : C → K), aeval v good ≠ 0 →
      ∀ (T : Type) [Fintype T] (pt : T → Bool × (Fin b → K)), Function.Injective pt →
      (∀ (j : Fin b) (u : Fin k ↪ T), ∃ (c : J) (w : I c → K),
        (Sum.elim (fun i ↦ (pt (u i)).2 j) v) = (fun s ↦ aeval w (p c s))) →
      Fintype.card T ≤ 2 * D^b := by
  classical
  obtain ⟨H, nz, rel⟩ := finiteChartRelation I hlt p
  let h := sumAlgEquiv (ZMod 2) (Fin k) C H
  have nh : h ≠ 0 := by simpa [h] using nz
  obtain ⟨good, hg, good_pres⟩ := keepCoefficient nh
  let U := h * distinctPoly k (MvPolynomial C (ZMod 2))
  refine ⟨good, U.totalDegree, hg, fun K _ _ v hv T _ pt hi cov ↦ ?_⟩
  let f := (aeval v : MvPolynomial C (ZMod 2) →ₐ[ZMod 2] K).toRingHom
  have hp : map f h ≠ 0 := good_pres K v hv
  have pack := packingBound pt hi (map f h) hp (fun j u ↦ ?_)
  · have deg : (map f h * distinctPoly k K).totalDegree ≤ U.totalDegree := by
      rw [← map_distinctPoly f, ← map_mul]
      apply Finset.sup_mono
      exact support_map_subset _ _
    simpa using pack.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left deg _))
  · obtain ⟨c, w, hw⟩ := cov j u
    rw [show eval (fun i ↦ (pt (u i)).2 j) (map f h) = _ from partial_eval v _ H, hw]
    exact chartRelation_eval (rel c) K w

/-- Specialize on *every* sufficiently large binary field, not just a cofinal
subsequence of algebraic extensions. -/
theorem binaryWitness {I : Type} [Finite I] {p : MvPolynomial I (ZMod 2)} (hp : p ≠ 0)
    (m : ℕ) (hm : m ≠ 0) (hsize : p.totalDegree < 2^m) :
    ∃ v : I → GaloisField 2 m, aeval v p ≠ 0 := by
  classical
  let := Fintype.ofFinite (GaloisField 2 m)
  apply largeFieldWitness hp
  rwa [← Nat.card_eq_fintype_card, GaloisField.card 2 m hm]

end CleanPowerAudit
