import Mathlib

/-! # Polynomial-chart core for the rooted-tree power lower bound

Checked in Mathlib v4.33.1. This standalone file formalizes the algebraic
chart-and-grid method and host cardinalities, not the complete extremal theorem.
See `balanced-rooted-powers.md` for the full mathematical argument.
-/

namespace TreePowerChart

open MvPolynomial


/-! ## Interpolation, pivots, and arithmetic -/

/-- Interpolation of scalar values at arbitrary distinct points in affine space. No restriction
on the characteristic or the size of the field. -/
theorem bounded_interpolate {K I J : Type} [Field K] [Fintype I] [Nonempty J]
    (u : I → J → K) (hu : Function.Injective u) (v : I → K) :
    ∃ P : MvPolynomial J K, P.totalDegree ≤ Fintype.card I - 1 ∧ ∀ i, eval (u i) P = v i := by
  classical
  have hdiff {i j : I} (h : i ≠ j) : ∃ l, u i l ≠ u j l := by
    by_contra! hn
    exact h (hu (funext hn))
  let d (i j : I) : J := if h : i ≠ j then Classical.choose (hdiff h) else Classical.choice ‹Nonempty J›
  have hd {i j : I} (h : i ≠ j) : u i (d i j) ≠ u j (d i j) := by
    simpa [d, h] using Classical.choose_spec (hdiff h)
  let factor (i j : I) : MvPolynomial J K :=
    C ((u i (d i j) - u j (d i j))⁻¹) * (X (d i j) - C (u j (d i j)))
  have hself {i j : I} (h : i ≠ j) : eval (u i) (factor i j) = 1 := by
    simp [factor, sub_ne_zero.mpr (hd h)]
  have hzero (i j : I) : eval (u j) (factor i j) = 0 := by simp [factor]
  have hdeg (i j : I) : (factor i j).totalDegree ≤ 1 := by
    apply (totalDegree_mul ..).trans
    simpa using totalDegree_sub_C_le (X (d i j) : MvPolynomial J K) (u j (d i j))
  let B (i : I) : MvPolynomial J K := ∏ j ∈ Finset.univ.erase i, factor i j
  have hselfB (i : I) : eval (u i) (B i) = 1 := by
    simp only [B, map_prod]
    apply Finset.prod_eq_one
    intro j hj
    exact hself (Finset.ne_of_mem_erase hj).symm
  have hzeroB {i j : I} (h : i ≠ j) : eval (u j) (B i) = 0 := by
    simp only [B, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h.symm, Finset.mem_univ j⟩) (hzero i j)
  have hdegB (i : I) : (B i).totalDegree ≤ Fintype.card I - 1 := calc
    _ ≤ _ := totalDegree_finsetProd (Finset.univ.erase i) (factor i)
    _ ≤ ∑ _j ∈ Finset.univ.erase i, (1 : ℕ) := Finset.sum_le_sum fun j _ => hdeg i j
    _ = _ := by simp
  refine ⟨∑ i, C (v i) * B i, totalDegree_finsetSum_le (fun i _ => (totalDegree_mul ..).trans (by simpa using hdegB i)), ?_⟩
  intro j
  simp only [map_sum, map_mul, eval_C]
  rw [Finset.sum_eq_single j (fun i _ hij => by simp [hzeroB hij]) (by simp)]
  simp [hselfB]

/-- A box of monomials is convenient for Lean: its index type is an ordinary finite function
space. Interpolation implies that its evaluation columns span the whole value space. -/
theorem box_monomial_span {K I J : Type} [Field K] [Fintype I] [Fintype J] [Nonempty J]
    (u : I → J → K) (hu : Function.Injective u) (d : ℕ) (hd : Fintype.card I - 1 ≤ d) :
    Submodule.span K (Set.range (fun (m : J → Fin (d+1)) (i : I) => ∏ j, u i j ^ (m j : ℕ))) = ⊤ := by
  classical
  apply top_unique
  intro v _
  obtain ⟨P, hP, hv⟩ := bounded_interpolate u hu v
  let term (m : J →₀ ℕ) (i : I) := ∏ j, u i j ^ m j
  have heq : v = ∑ m ∈ P.support, (P.coeff m) • term m := by
    ext i
    simpa [term, Finset.sum_apply, eval_eq'] using (hv i).symm
  rw [heq]
  apply Submodule.sum_mem
  intro m hm
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact ⟨fun j => ⟨m j, Nat.lt_succ_of_le ((monomial_le_degreeOf j hm).trans ((degreeOf_le_totalDegree P j).trans (hP.trans hd)))⟩, rfl⟩

/-- A spanning set of columns in a full-row-rank matrix contains an invertible square submatrix. -/
theorem exists_pivot {K I J : Type} [Field K] [Fintype I] [Fintype J] [DecidableEq I]
    (A : Matrix I J K) (h : Submodule.span K (Set.range A.col) = ⊤) :
    ∃ g : I ↪ J, (A.submatrix id g).det ≠ 0 := by
  classical
  obtain ⟨κ, a, ha, hspan, hind⟩ := exists_linearIndependent' K A.col
  let _ : Fintype κ := Fintype.ofInjective a ha
  let b := Module.Basis.mk hind (le_of_eq (hspan.trans h).symm)
  have he : Fintype.card I = Fintype.card κ := by simpa using Module.finrank_eq_card_basis b
  let e := Fintype.equivOfCardEq he
  let g : I ↪ J := e.toEmbedding.trans ⟨a, ha⟩
  refine ⟨g, ?_⟩
  apply IsUnit.ne_zero
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  apply Matrix.mulVec_injective_iff.mpr
  exact hind.comp e e.injective

/-- On a pivot chart a *single* extra scalar, the inverse determinant, allows polynomial
reconstruction of every pivot-column coefficient vector (one for each output equation). -/
theorem adjugate_solve {K I : Type} [Field K] [Fintype I] [DecidableEq I]
    (A : Matrix I I K) (x y : I → K) (h : A.mulVec x = y) (hd : A.det ≠ 0) :
    A.det⁻¹ • (A.adjugate.mulVec y) = x := by
  rw [← h, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    smul_smul, inv_mul_cancel₀ hd, one_smul]

/-- Integer bookkeeping for the balanced path with attached rooted leaves. Vertex `i+1`
receives `a` units per leaf, plus the indicated two path-edge contributions. For `i=0`, the
missing left-edge contribution `a` is supplied by the extra root leaf. -/
theorem charge_step (a h i : ℕ) (ha : 0 < a) :
    a * ((h*(i+1))/a - (h*i)/a) + (a - (h*i)%a) + (h*(i+1))%a = a+h := by
  have h1 := Nat.mod_add_div (h*i) a
  have h2 := Nat.mod_add_div (h*(i+1)) a
  have h3 := Nat.mod_lt (h*i) ha
  have h4 : (h*i)/a ≤ (h*(i+1))/a := Nat.div_le_div_right (Nat.mul_le_mul_left h (Nat.le_succ i))
  have h5 := Nat.mul_le_mul_left a h4
  rw [Nat.mul_sub]
  simp only [Nat.mul_add, Nat.mul_one] at *
  omega

/-- Edge-count scale identity, valid for the natural-power count on the left and real
asymptotic exponent on the right. -/
theorem edge_scale (a b : ℕ) (hab : a ≤ b) (hb : 0 < b) (q : ℝ) (hq : 0 < q) :
    q ^ (2*b-a) = (q ^ b) ^ ((2 : ℝ) - a / b) := by
  rw [← Real.rpow_natCast_mul hq.le, ← Real.rpow_natCast]
  congr 1
  have h2 : a ≤ 2*b := by omega
  rw [Nat.cast_sub h2, Nat.cast_mul, Nat.cast_ofNat]
  have hbn : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  field_simp


/-! ## The polynomial interpolation chart -/

/-- A matrix with a chosen invertible square pivot part `A` and a free column part `B`.
Its solutions, together with marked coordinate values, are covered by a polynomial map in
vertex parameters, free entries, and a single extra scalar. The same chart works in all fields. -/
theorem split_linear_chart
    {k E F U O Z : Type} [Field k] [Fintype E] [DecidableEq E] [Fintype F]
    (A : Matrix E E (MvPolynomial U k)) (B : Matrix E F (MvPolynomial U k))
    (Y : O → E → MvPolynomial U k) (mark : Z → MvPolynomial U k) :
    ∃ φ : (Z ⊕ (O × (E ⊕ F))) → MvPolynomial (U ⊕ ((O × F) ⊕ Unit)) k,
      ∀ (K : Type) [Field K] [Algebra k K], ∀ (v : U → K) (p : O → E → K) (q : O → F → K),
      (A.map (aeval v)).det ≠ 0 →
      (∀ o, (A.map (aeval v)).mulVec (p o) + (B.map (aeval v)).mulVec (q o) =
        fun i => aeval v (Y o i)) →
      ∃ w : (U ⊕ ((O × F) ⊕ Unit)) → K,
        Sum.elim (fun z => aeval v (mark z)) (fun i : O × (E ⊕ F) => Sum.elim (p i.1) (q i.1) i.2) =
          fun j => aeval w (φ j) := by
  classical
  let I := U ⊕ ((O × F) ⊕ Unit)
  let L : MvPolynomial U k →ₐ[k] MvPolynomial I k := rename Sum.inl
  let Q (o : O) (j : F) : MvPolynomial I k := X (.inr (.inl (o,j)))
  let H : MvPolynomial I k := X (.inr (.inr ()))
  let R (o : O) (i : E) := L (Y o i) - (B.map L).mulVec (Q o) i
  let pivot (o : O) : E → MvPolynomial I k := H • (A.map L).adjugate.mulVec (R o)
  refine ⟨Sum.elim (fun z => L (mark z)) (fun i => Sum.elim (pivot i.1) (Q i.1) i.2), ?_⟩
  intro K _ _ v p q hd he
  let h := (A.map (aeval v)).det⁻¹
  let w : I → K := Sum.elim v (Sum.elim (fun j : O × F => q j.1 j.2) (fun _ => h))
  let G : MvPolynomial I k →+* K := (aeval w).toRingHom
  have hl (u : MvPolynomial U k) : G (L u) = aeval v u := by
    simp [G, L, aeval_rename, w, Function.comp_def]
  have ha : (A.map L).map G = A.map (aeval v) := by ext i j; exact hl _
  have hb : (B.map L).map G = B.map (aeval v) := by ext i j; exact hl _
  have hq (o : O) : G ∘ Q o = q o := by funext j; simp [G,Q,w]
  have hr (o : O) : G ∘ R o = (A.map (aeval v)).mulVec (p o) := by
    funext i
    change G (L (Y o i) - (B.map L).mulVec (Q o) i) = _
    rw [map_sub, hl, RingHom.map_mulVec, hb, hq]
    exact sub_eq_of_eq_add (congrFun (he o) i).symm
  have hj : (A.map L).adjugate.map G = (A.map (aeval v)).adjugate :=
    (G.map_adjugate (A.map L)).trans (congrArg Matrix.adjugate ha)
  refine ⟨w, ?_⟩
  funext j
  rcases j with z | ⟨o, i | j⟩
  · exact (hl _).symm
  · change p o i = G (H * ((A.map L).adjugate.mulVec (R o)) i)
    rw [map_mul, RingHom.map_mulVec, hj, hr, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
    have hh : G H = h := by simp [G,H,w]
    rw [hh]
    simp [h, hd]
  · exact (congrFun (hq o) j).symm


/-! ## Annihilation, specialization, and grid bounds -/

/-- A polynomial chart from fewer parameters than output coordinates satisfies a nontrivial
polynomial relation, as an identity (not merely on the base field's rational points). -/
theorem chart_relation {k I O : Type} [Field k] [Fintype I] [Fintype O]
    (f : O → MvPolynomial I k) (hl : Fintype.card I < Fintype.card O) :
    ∃ P : MvPolynomial O k, P ≠ 0 ∧ aeval f P = 0 := by
  by_contra! h
  have hi : AlgebraicIndependent k f := algebraicIndependent_iff.mpr fun p hp =>
    by_contradiction fun hn => h p hn hp
  have hcard := hi.cardinalMk_le_trdeg
  simp only [trdeg_of_isDomain, Cardinal.lift_id, Cardinal.mk_fintype,
    Nat.cast_le] at hcard
  omega

/-- A single nonzero polynomial works simultaneously for all charts (including in extensions). -/
theorem finite_chart_relation {k J O : Type} [Field k] [Fintype J] [Fintype O]
    (I : J → Type) [∀ j, Fintype (I j)]
    (f : (j : J) → O → MvPolynomial (I j) k)
    (hl : ∀ j, Fintype.card (I j) < Fintype.card O) :
    ∃ P : MvPolynomial O k, P ≠ 0 ∧ ∀ j, aeval (f j) P = 0 := by
  classical
  choose P hPhe hPe using fun j => chart_relation (f j) (hl j)
  refine ⟨∏ j, P j, Finset.prod_ne_zero_iff.mpr (fun i _ => hPhe i), ?_⟩
  intro j
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (hPe j)

/-- An identity on a chart specializes over every extension field. -/
theorem eval_chart {k K I O : Type} [Field k] [Field K] [Algebra k K]
    (f : O → MvPolynomial I k) (u : I → K) (P : MvPolynomial O k)
    (h : aeval f P = 0) : aeval (fun o => aeval u (f o)) P = 0 := by
  rw [← MvPolynomial.comp_aeval_apply, h, map_zero]

/-- A nonzero polynomial cannot vanish on a scalar grid with more than its degree many values. -/
theorem grid_bound {k I : Type} [Field k] [Finite I] (P : MvPolynomial I k) (hp : P ≠ 0)
    (S : Finset k) (h : ∀ z : I → k, (∀ i, z i ∈ S) → eval z P = 0) :
    S.card ≤ P.totalDegree := by
  by_contra! hn
  exact hp <| eq_zero_of_eval_zero_at_prod_finset P (fun _ => S)
    (fun i => (degreeOf_le_totalDegree P i).trans_lt hn) h

/-- Mapping coefficients never increases total degree, even if some coefficients die. -/
theorem totalDegree_map_le' {A B I : Type} [CommSemiring A] [CommSemiring B] (g : A →+* B)
    (P : MvPolynomial I A) : (MvPolynomial.map g P).totalDegree ≤ P.totalDegree := by
  classical exact Finset.sup_mono <| support_map_subset g P

/-- A nonzero base polynomial has a nonzero value in any extension field larger than its degree. -/
theorem exists_good_value {k K I : Type} [Field k] [Field K] [Fintype K] [Algebra k K] [Finite I]
    (P : MvPolynomial I k) (hp : P ≠ 0) (hq : P.totalDegree < Fintype.card K) :
    ∃ c : I → K, aeval c P ≠ 0 := by
  classical
  let g := algebraMap k K
  have hmap : MvPolynomial.map g P ≠ 0 := fun hz => hp ((MvPolynomial.map_injective g g.injective) (by simpa using hz : MvPolynomial.map g P = MvPolynomial.map g 0))
  by_contra! hn
  refine hq.not_ge ?_
  have hb := grid_bound (MvPolynomial.map g P) hmap Finset.univ (fun z _ => by simpa [MvPolynomial.eval_map, MvPolynomial.aeval_def] using hn z)
  simpa using hb.trans (totalDegree_map_le' g P)

/-- Specializing coefficient variables away from one polynomial's zero set bounds every scalar
projection whose Cartesian power lies in the zero set of the certificate. -/
theorem specialize_grid {k Z C : Type} [Field k] [Finite Z] [Finite C]
    (P : MvPolynomial (Z ⊕ C) k) (hp : P ≠ 0) :
    ∃ A B : ℕ, ∀ (K : Type) [Field K] [Fintype K] [Algebra k K], A < Fintype.card K →
      ∃ c : C → K, ∀ S : Finset K,
        (∀ z : Z → K, (∀ i, z i ∈ S) → aeval (Sum.elim z c) P = 0) → S.card ≤ B := by
  classical
  let W := sumAlgEquiv k Z C P
  have hw : W ≠ 0 := fun hz => hp ((sumAlgEquiv k Z C).injective (by simpa [W] using hz : sumAlgEquiv k Z C P = sumAlgEquiv k Z C 0))
  obtain ⟨m, hm⟩ := support_nonempty.mpr hw
  have hh := mem_support_iff.mp hm
  refine ⟨(W.coeff m).totalDegree, W.totalDegree, ?_⟩
  intro K _ _ _ hq
  obtain ⟨c, hc⟩ := exists_good_value (K := K) (W.coeff m) hh hq
  let g := (aeval c : MvPolynomial C k →ₐ[k] K).toRingHom
  have hmap : MvPolynomial.map g W ≠ 0 := fun hz => hc (by simpa [g, coeff_map] using congrArg (coeff m) hz)
  refine ⟨c, fun S hS => (grid_bound (MvPolynomial.map g W) hmap S ?_).trans (totalDegree_map_le' g W)⟩
  intro z hz
  have heq : (eval z).comp ((MvPolynomial.map g).comp (sumAlgEquiv k Z C).toRingHom) =
        (aeval (Sum.elim z c) : MvPolynomial (Z ⊕ C) k →ₐ[k] K).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [g]
    · intro i
      cases i <;> simp [g]
  exact (DFunLike.congr_fun heq P).trans (hS z hz)

/-- The chart-and-grid lemma. If every point of the `Z`-fold Cartesian power of `S`
with a fixed coefficient `c` belongs to one of these thin charts, then `S` is uniformly small
for a suitable `c` in each sufficiently large finite extension. -/
theorem chart_grid_avoidance {k J Z C : Type} [Field k] [Fintype J] [Fintype Z] [Fintype C]
    (I : J → Type) [∀ j, Fintype (I j)]
    (f : (j : J) → (Z ⊕ C) → MvPolynomial (I j) k)
    (hl : ∀ j, Fintype.card (I j) < Fintype.card Z + Fintype.card C) :
    ∃ A B : ℕ, ∀ (K : Type) [Field K] [Fintype K] [Algebra k K], A < Fintype.card K →
      ∃ c : C → K, ∀ S : Finset K,
        (∀ z : Z → K, (∀ i, z i ∈ S) → ∃ j, ∃ w : I j → K,
           Sum.elim z c = fun o => aeval w (f j o)) → S.card ≤ B := by
  obtain ⟨P, hp, hf⟩ := finite_chart_relation I f (by simpa using hl)
  obtain ⟨A, B, h⟩ := specialize_grid P hp
  refine ⟨A, B, ?_⟩
  intro K _ _ _ hq
  obtain ⟨c, hc⟩ := h K hq
  refine ⟨c, fun S hcover => hc S (fun z hz => ?_)⟩
  obtain ⟨j, w, hj⟩ := hcover z hz
  rw [hj]
  exact eval_chart _ _ _ (hf j)

/-- Variant needing charts only for *distinct* scalar marks, suited to clean powers. Repeated
marks are taken care of by multiplying the certificate by the differences of the variables. -/
theorem clean_chart_grid_avoidance {k J Z C : Type} [Field k] [Fintype J] [Fintype Z] [Fintype C]
    (I : J → Type) [∀ j, Fintype (I j)]
    (f : (j : J) → (Z ⊕ C) → MvPolynomial (I j) k)
    (hl : ∀ j, Fintype.card (I j) < Fintype.card Z + Fintype.card C) :
    ∃ A B : ℕ, ∀ (K : Type) [Field K] [Fintype K] [Algebra k K], A < Fintype.card K →
      ∃ c : C → K, ∀ S : Finset K,
        (∀ z : Z → K, (∀ i, z i ∈ S) → Function.Injective z → ∃ j, ∃ w : I j → K,
           Sum.elim z c = fun o => aeval w (f j o)) → S.card ≤ B := by
  classical
  obtain ⟨P, hp, hf⟩ := finite_chart_relation I f (by simpa using hl)
  let V : MvPolynomial (Z ⊕ C) k := ∏ i : Z, ∏ j ∈ Finset.univ.erase i, (X (.inl i) - X (.inl j))
  have hv : V ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr ?_
    exact fun h => Finset.ne_of_mem_erase hj (Sum.inl.inj (X_injective h)).symm
  obtain ⟨A, B, h⟩ := specialize_grid (P*V) (mul_ne_zero hp hv)
  refine ⟨A, B, ?_⟩
  intro K _ _ _ hq
  obtain ⟨c, hc⟩ := h K hq
  refine ⟨c, fun S hcover => hc S (fun z hz => ?_)⟩
  rw [map_mul]
  by_cases hi : Function.Injective z
  · obtain ⟨j, w, hj⟩ := hcover z hz hi
    apply mul_eq_zero_of_left
    rw [hj]
    exact eval_chart _ _ _ (hf j)
  · obtain ⟨i, j, heq, hij⟩ := Function.not_injective_iff.mp hi
    apply mul_eq_zero_of_right
    simp only [V, map_prod, map_sub, aeval_X, Sum.elim_inl]
    exact Finset.prod_eq_zero (Finset.mem_univ i) <|
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩) (sub_eq_zero.mpr heq)


/-! ## The host graph -/

open SimpleGraph

def graphEdge {L U V : Type} (f : L → U → V) (p : L × U) : Sym2 (L ⊕ (U × V)) :=
  s(Sum.inl p.1, Sum.inr (p.2, f p.1 p.2))

def functionGraph {L U V : Type} (f : L → U → V) : SimpleGraph (L ⊕ (U × V)) :=
  fromEdgeSet (Set.range (graphEdge f))

/-- The adjacency law, with the output coordinates on the right side determined uniquely. -/
theorem functionGraph_cross_adj {L U V : Type} (f : L → U → V) (x : L) (u : U) (v : V) :
    (functionGraph f).Adj (.inl x) (.inr (u,v)) ↔ v = f x u := by
  simp [functionGraph, graphEdge, Prod.exists, eq_comm]

theorem graphEdge_injective {L U V : Type} (f : L → U → V) : Function.Injective (graphEdge f) := by
  rintro ⟨x, u⟩ ⟨x', u'⟩ h
  simp [graphEdge] at h
  exact Prod.ext h.1 h.2.1

theorem functionGraph_edgeSet {L U V : Type} (f : L → U → V) :
    (functionGraph f).edgeSet = Set.range (graphEdge f) := by
  refine (edgeSet_eq_iff _ _).mpr ⟨rfl, Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨⟨x,u⟩, rfl⟩ h
  simp [graphEdge, Sym2.diagSet, Sym2.mk_isDiag_iff] at h

open scoped Classical in
theorem functionGraph_edges {L U V : Type} [Fintype L] [Fintype U] [Fintype V] (f : L → U → V) :
    (functionGraph f).edgeFinset.card = Fintype.card L * Fintype.card U := by
  rw [edgeFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, functionGraph_edgeSet,
    Set.ncard_range_of_injective (graphEdge_injective f), Nat.card_eq_fintype_card, Fintype.card_prod]

open scoped Classical in
theorem polynomial_host_size {K : Type} [Field K] [Fintype K] (a b : ℕ) (hab : a ≤ b)
    (f : (Fin b → K) → (Fin (b-a) → K) → (Fin a → K)) :
    Fintype.card ((Fin b → K) ⊕ ((Fin (b-a) → K) × (Fin a → K))) = 2 * (Fintype.card K)^b ∧
      (functionGraph f).edgeFinset.card = (Fintype.card K)^(2*b-a) := by
  rw [functionGraph_edges]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add,
    Nat.sub_add_cancel hab, two_mul]
  constructor
  · trivial
  · congr 1
    omega


#print axioms box_monomial_span
#print axioms exists_pivot
#print axioms adjugate_solve
#print axioms split_linear_chart
#print axioms chart_grid_avoidance
#print axioms clean_chart_grid_avoidance
#print axioms charge_step
#print axioms edge_scale
#print axioms functionGraph_cross_adj
#print axioms polynomial_host_size

end TreePowerChart
