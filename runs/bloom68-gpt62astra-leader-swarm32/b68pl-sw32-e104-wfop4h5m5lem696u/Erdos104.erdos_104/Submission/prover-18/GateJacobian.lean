import Submission.FiberIsolation

/-! # Degree-controlled Jacobians of rational gate pullbacks

Use one homogenizing denominator per coordinate: in a monomial of exponent vector `d`,
replace `X i ^ d i` by `N i ^ d i * D i ^ (degreeOf i p - d i)`. This yields a common
denominator with a degree budget depending on the *active* original variables only. Use
dual-number evaluation to obtain the usual chain rule without extending derivations to any
fraction field or differentiating through a choice of branch.
-/

namespace Erdos104.GateJacobian
open MvPolynomial Finset

variable {s t R : Type*} [CommRing R] [Fintype t]

noncomputable def clearNum (N D : t → MvPolynomial s R) (p : MvPolynomial t R) :
    MvPolynomial s R :=
  ∑ d ∈ p.support, C (coeff d p) * ∏ i, ((N i)^(d i) * (D i)^(degreeOf i p - d i))

noncomputable def clearDen (D : t → MvPolynomial s R) (p : MvPolynomial t R) :
    MvPolynomial s R := ∏ i, (D i)^(degreeOf i p)

/-- One budget for every coefficient map and every evaluation. In particular if each active
input depends on a bounded number of seeds and has bounded degrees then so does the result. -/
theorem clear_degrees (N D : t → MvPolynomial s R) (p : MvPolynomial t R) (l : s) :
    let b := ∑ i, degreeOf i p * max (degreeOf l (N i)) (degreeOf l (D i))
    degreeOf l (clearNum N D p) ≤ b ∧ degreeOf l (clearDen D p) ≤ b := by
  classical
  constructor
  · apply (degreeOf_sum_le ..).trans
    apply Finset.sup_le
    intro d hd
    refine (degreeOf_C_mul_le ..).trans ((degreeOf_prod_le ..).trans ?_)
    apply Finset.sum_le_sum
    intro i _
    refine (degreeOf_mul_le ..).trans ((add_le_add (degreeOf_pow_le ..) (degreeOf_pow_le ..)).trans ?_)
    let m := max (degreeOf l (N i)) (degreeOf l (D i))
    calc
      _ ≤ d i * m + (degreeOf i p - d i) * m :=
        add_le_add (Nat.mul_le_mul_left _ (le_max_left ..)) (Nat.mul_le_mul_left _ (le_max_right ..))
      _ = _ := by rw [← Nat.add_mul, Nat.add_sub_of_le (monomial_le_degreeOf i hd)]
  · exact (degreeOf_prod_le ..).trans (Finset.sum_le_sum fun i _ ↦
      (degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ (le_max_right ..)))

/-- Homogenized evaluation identity in any commutative target semiring. The relations used
here are just `N_i(x) = D_i(x) z_i`; they need not be justified by inverses. -/
theorem clear_spec {A : Type*} [CommSemiring A] (φ : R →+* A) (x : s → A) (z : t → A)
    (N D : t → MvPolynomial s R) (p : MvPolynomial t R)
    (h : ∀ i, eval₂ φ x (N i) = eval₂ φ x (D i) * z i) :
    eval₂ φ x (clearNum N D p) = eval₂ φ x (clearDen D p) * eval₂ φ z p := by
  classical
  simp only [clearNum, clearDen, eval₂_sum, eval₂_mul, eval₂_prod, eval₂_C, eval₂_pow]
  rw [eval₂_eq' φ z p, mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hh (i) : eval₂ φ x (N i) ^ d i * eval₂ φ x (D i) ^ (degreeOf i p - d i) =
      eval₂ φ x (D i) ^ (degreeOf i p) * (z i)^d i := by
    rw [h i, mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_of_le (monomial_le_degreeOf i hd)]
  simp_rw [hh]
  rw [prod_mul_distrib]; ring

section Jets
variable {K : Type*} [Field K] [Fintype s]

/-- Directional derivative evaluated at `x`; written as the Jacobian row applied to `v`. -/
noncomputable def dir (φ : R →+* K) (x v : s → K) (p : MvPolynomial s R) : K :=
  ∑ i, eval₂ φ x (pderiv i p) * v i

private noncomputable def jet (φ : R →+* K) (x v : s → K) :
    MvPolynomial s R →+* DualNumber K :=
  eval₂Hom ((TrivSqZeroExt.inlHom K K).comp φ) (fun j ↦ (x j, v j))

omit [Fintype s] in
private theorem jet_C (φ : R →+* K) (x v : s → K) (a : R) :
    jet φ x v (C a) = TrivSqZeroExt.inl (φ a) :=
  eval₂Hom_C (S₁ := DualNumber K) ..

omit [Fintype s] in
private theorem jet_X (φ : R →+* K) (x v : s → K) (j : s) :
    jet φ x v (X j) = (x j,v j) :=
  eval₂Hom_X' (S₁ := DualNumber K) ..

omit [Fintype s] in
private theorem jet_fst (φ : R →+* K) (x v : s → K) (p : MvPolynomial s R) :
    (jet φ x v p).fst = eval₂ φ x p := by
  have hh : (TrivSqZeroExt.fstHom K K K).toRingHom.comp (jet φ x v) = eval₂Hom φ x := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [jet_C, jet_X]; rfl
  exact RingHom.congr_fun hh p

/-- First-jet polynomial evaluation along `x+εv`, valid without differentiating a denominator. -/
private theorem jet_snd (φ : R →+* K) (x v : s → K) (p : MvPolynomial s R) :
    (jet φ x v p).snd = dir φ x v p := by
  classical
  obtain ⟨D,hD,_,hgrad⟩ := FiberSeparator.exists_divided_row_map φ p x
  let J := jet (RingHom.id K) x v
  have hp : J.comp (MvPolynomial.map φ) = jet φ x v := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [J, jet_C, jet_X]; rfl
  have hh := congrArg (fun f ↦ (J f).snd) hD
  have hp' (p) : J (MvPolynomial.map φ p) = jet φ x v p := RingHom.congr_fun hp p
  have hd (i) : J (X i - C (x i)) = TrivSqZeroExt.inr (v i) := by
    dsimp only [J]
    rw [map_sub, jet_X, jet_C]
    apply TrivSqZeroExt.ext
    · exact sub_self _
    · exact sub_zero _
  have hL : (J (MvPolynomial.map φ p - C (eval₂ φ x p))).snd = (jet φ x v p).snd := by
    rw [map_sub, TrivSqZeroExt.snd_sub, hp']
    dsimp only [J]
    rw [jet_C, TrivSqZeroExt.snd_inl, sub_zero]
  rw [hL] at hh
  simpa only [map_mul, map_sum, hd, TrivSqZeroExt.snd_sum, DualNumber.snd_mul,
    TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, mul_zero, add_zero, J, jet_fst,
    eval₂_id, hgrad, dir] using hh

/-- Simultaneous first-jet evaluation; `(z,w)` represents the value and first tangent of
the reconstructed sites. Successful denominator division is required only to provide `w`. -/
theorem clear_jet (φ : R →+* K) (x v : s → K) (z w : t → K)
    (N D : t → MvPolynomial s R) (p : MvPolynomial t R)
    (h0 : ∀ j, eval₂ φ x (N j) = eval₂ φ x (D j) * z j)
    (h1 : ∀ j, dir φ x v (N j) = eval₂ φ x (D j) * w j + dir φ x v (D j) * z j) :
    dir φ x v (clearNum N D p) = eval₂ φ x (clearDen D p) * dir φ z w p +
      dir φ x v (clearDen D p) * eval₂ φ z p := by
  have hvec (j) : jet φ x v (N j) = jet φ x v (D j) * (show DualNumber K from (z j,w j)) := by
    apply TrivSqZeroExt.ext
    · change (jet φ x v (N j)).fst = (jet φ x v (D j)).fst * z j
      simpa only [jet_fst] using h0 j
    · change (jet φ x v (N j)).snd = (jet φ x v (D j)).fst * w j + (jet φ x v (D j)).snd * z j
      simpa only [jet_fst, jet_snd] using h1 j
  have h := clear_spec ((TrivSqZeroExt.inlHom K K).comp φ) (fun j ↦ (x j,v j))
      (fun j ↦ (z j,w j)) N D p hvec
  change jet φ x v (clearNum N D p) = jet φ x v (clearDen D p) * jet φ z w p at h
  simpa only [DualNumber.snd_mul, jet_fst, jet_snd] using congrArg TrivSqZeroExt.snd h

variable {E : Type*}

noncomputable def derivMatrix (φ : R →+* K) (x : s → K) (p : E → MvPolynomial s R) : Matrix E s K :=
  fun i j ↦ eval₂ φ x (pderiv j (p i))

noncomputable def ratioMatrix (φ : R →+* K) (x : s → K) (z : t → K)
    (N D : t → MvPolynomial s R) : Matrix t s K :=
  fun i j ↦ (eval₂ φ x (pderiv j (N i)) - eval₂ φ x (pderiv j (D i)) * z i) / eval₂ φ x (D i)

omit [Fintype t] in
private theorem ratio_action (φ : R →+* K) (x v : s → K) (z : t → K)
    (N D : t → MvPolynomial s R) (hd : ∀ i, eval₂ φ x (D i) ≠ 0) (i : t) :
    dir φ x v (N i) = eval₂ φ x (D i) * (ratioMatrix φ x z N D).mulVec v i +
      dir φ x v (D i) * z i := by
  simp only [ratioMatrix, Matrix.mulVec, dotProduct, dir, mul_sum, sum_mul, ← sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  field_simp [hd]; ring

/-- The kernel of the cleared score Jacobian embeds into the kernel of the ambient score
Jacobian via the same reconstruction formulas for every score. -/
theorem pullback_rank (φ : R →+* K) (x : s → K) (z : t → K)
    (N D : t → MvPolynomial s R) (p : E → MvPolynomial t R)
    (h0 : ∀ j, eval₂ φ x (N j) = eval₂ φ x (D j) * z j) (hd : ∀ j, eval₂ φ x (D j) ≠ 0)
    (hz : ∀ e, eval₂ φ z (p e) = 0)
    (hinj : Function.Injective (ratioMatrix φ x z N D).mulVec) (B : ℕ)
    (hB : Fintype.card t ≤ (derivMatrix φ z p).rank + B) :
    Fintype.card s ≤ (derivMatrix φ x (clearNum N D ∘ p)).rank + B := by
  classical
  let U := derivMatrix φ x (clearNum N D ∘ p)
  let Cc := ratioMatrix φ x z N D
  let V := derivMatrix φ z p
  have hker (v : s → K) (hv : v ∈ LinearMap.ker U.mulVecLin) : Cc.mulVecLin v ∈ LinearMap.ker V.mulVecLin := by
    apply LinearMap.mem_ker.mpr; funext e
    change dir φ z (Cc.mulVec v) (p e) = 0
    have hh := clear_jet φ x v z (Cc.mulVec v) N D (p e) h0 (ratio_action φ x v z N D hd)
    have hclear : dir φ x v (clearNum N D (p e)) = 0 := congrFun (LinearMap.mem_ker.mp hv) e
    rw [hclear, hz, mul_zero, add_zero] at hh
    apply (mul_eq_zero.mp hh.symm).resolve_left
    simpa only [clearDen, eval₂_prod, eval₂_pow] using
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero (degreeOf i (p e)) (hd i))
  let M := Cc.mulVecLin.restrict hker
  have hM : Function.Injective M := fun _ _ he ↦ Subtype.ext (hinj (congrArg Subtype.val he))
  have hle := LinearMap.finrank_le_finrank_of_injective hM
  have hV := V.mulVecLin.finrank_range_add_finrank_ker
  have hU := U.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at hV hU
  change V.rank + _ = _ at hV
  change U.rank + _ = _ at hU
  change Fintype.card t ≤ V.rank + B at hB
  change Fintype.card s ≤ U.rank + B
  omega

omit [Fintype t] in
/-- Keeping the seed vertices as identity charts ensures injectivity, regardless of how
many other reconstructed coordinates coincide at special inputs. -/
theorem ratio_injective (φ : R →+* K) (x : s → K) (z : t → K) (N D : t → MvPolynomial s R)
    (owner : s → t) (hN : ∀ j, N (owner j) = X j) (hD : ∀ j, D (owner j) = 1) :
    Function.Injective (ratioMatrix φ x z N D).mulVec := by
  classical
  have h (v : s → K) (j) : (ratioMatrix φ x z N D).mulVec v (owner j) = v j := by
    change ∑ i, (eval₂ φ x (pderiv i (N (owner j))) - eval₂ φ x (pderiv i (D (owner j))) * z (owner j)) /
      eval₂ φ x (D (owner j)) * v i = v j
    simp only [hN, hD, pderiv_one, eval₂_zero, zero_mul, sub_zero, eval₂_one, div_one]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hne; simp [pderiv_X_of_ne (Ne.symm hne)]
    · simp
  intro v w hvm
  funext j
  have hx := congrFun hvm (owner j)
  rwa [h v j, h w j] at hx

end Jets

section Rank
variable {K E : Type*} [Field K] [Fintype E] [Fintype s]

private theorem row_subbasis (M : Matrix E s K) :
    ∃ f : Fin M.rank → E, Function.Injective f ∧ LinearIndependent K (M.row ∘ f) := by
  classical
  obtain ⟨V, g, hg, hspan, hli⟩ := exists_linearIndependent' K M.row
  have : Finite V := Finite.of_injective _ hg
  let _ : Fintype V := Fintype.ofFinite V
  have hrank : Fintype.card V = M.rank := by
    rw [M.rank_eq_finrank_span_row, ← hspan]
    exact linearIndependent_iff_card_eq_finrank_span.mp hli
  let f := (Fintype.equivFinOfCardEq hrank).symm
  exact ⟨g ∘ f, hg.comp f.injective, hli.comp _ f.injective⟩

/-- A nonsingular minor of the full rank, with explicit injective row/column selectors. -/
theorem rank_minor (M : Matrix E s K) :
    ∃ f : Fin M.rank → E, ∃ g : Fin M.rank → s, Function.Injective f ∧ Function.Injective g ∧
      (M.submatrix f g).det ≠ 0 := by
  classical
  obtain ⟨a,ha,hrow⟩ := row_subbasis M
  let N := M.submatrix a id
  have hN : N.transpose.rank = M.rank := by
    rw [Matrix.rank_transpose]
    have hh : LinearIndependent K N.row := hrow
    simpa only [Fintype.card_fin] using hh.rank_matrix
  obtain ⟨b,hb,hcol⟩ := row_subbasis N.transpose
  let g := b ∘ (finCongr hN.symm)
  refine ⟨a,g,ha,hb.comp (finCongr hN.symm).injective, ?_⟩
  apply Matrix.nonsingular_iff_det_ne_zero.mp
  apply Matrix.Nonsingular.of_linearIndependent_col
  exact hcol.comp _ (finCongr hN.symm).injective

/-- A more generic evaluation preserves the rank of any matrix of coordinate-ring elements:
only the kernel inclusion between the evaluations is needed, not a map between their fields. -/
theorem rank_specialization {A L : Type*} [CommRing A] [Field L] (f : A →+* K) (g : A →+* L)
    (hker : RingHom.ker g ≤ RingHom.ker f) (M : Matrix E s A) :
    (M.map f).rank ≤ (M.map g).rank := by
  obtain ⟨a,b,_,_,hh⟩ := rank_minor (M.map f)
  have hn : g (M.submatrix a b).det ≠ 0 := by
    intro hg
    have hf := RingHom.mem_ker.mp (hker (RingHom.mem_ker.mpr hg))
    exact hh ((f.map_det _).symm.trans hf)
  have hgg : ((M.map g).submatrix a b).det ≠ 0 := by
    rwa [g.map_det] at hn
  simpa only [Matrix.rank_of_det_ne_zero hgg, Fintype.card_fin] using
    (M.map g).rank_submatrix_le a b

omit [Fintype E] in
/-- Restricting to the unfrozen columns cannot increase the nullity. -/
theorem restrict_columns {v : Type*} [Fintype v] (M : Matrix E (s ⊕ v) K) (B : ℕ)
    (hB : Fintype.card (s ⊕ v) ≤ M.rank + B) :
    Fintype.card s ≤ (M.submatrix id Sum.inl).rank + B := by
  classical
  let N := M.submatrix id Sum.inl
  let f : (s → K) →ₗ[K] (s ⊕ v → K) :=
    { toFun := fun z ↦ Sum.elim z 0
      map_add' := by intro a b; ext (j | j) <;> simp
      map_smul' := by intro r a; ext (j | j) <;> simp }
  have hf : Function.Injective f := fun _ _ e ↦ funext fun i ↦ congrFun e (.inl i)
  have hh (z : s → K) (h : z ∈ LinearMap.ker N.mulVecLin) : f z ∈ LinearMap.ker M.mulVecLin := by
    apply LinearMap.mem_ker.mpr
    funext i
    change ∑ j : s ⊕ v, M i j * Sum.elim z 0 j = 0
    rw [Fintype.sum_sum_type]
    simpa [N, Matrix.mulVec, dotProduct] using congrFun (LinearMap.mem_ker.mp h) i
  let ff := f.restrict hh
  have hff : Function.Injective ff := fun _ _ h ↦ Subtype.ext (hf (congrArg Subtype.val h))
  have he := LinearMap.finrank_le_finrank_of_injective hff
  have hM := M.mulVecLin.finrank_range_add_finrank_ker
  have hN := N.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at hM hN
  change M.rank + _ = _ at hM
  change N.rank + _ = _ at hN
  change Fintype.card s ≤ N.rank + B
  omega

end Rank

section Fiber
variable {k K L K₀ E : Type*} [Field k] [Field K] [Field L] [Field K₀] [Algebra k K]
    [Fintype s] [Fintype E]

omit [Fintype s] [Fintype t] in
/-- Freezing the `t` variables commutes with taking any surviving coordinate derivative. -/
theorem fiber_derivative (g : K →+* L) (y : s → K) (c : t → K) (p : MvPolynomial (s ⊕ t) k)
    (j : s) :
    eval (g ∘ y) (pderiv j (FiberIsolation.sectionMap g c p)) =
      g (aeval (Sum.elim y c) (pderiv (.inl j) p)) := by
  have heq : (eval (g ∘ y)).comp (FiberIsolation.sectionMap (k := k) g c) =
      g.comp (aeval (R := k) (Sum.elim y c)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp
    · rintro (i|i) <;> simp
  have hq := RingHom.congr_fun heq (pderiv (.inl j) p)
  simp only [FiberIsolation.sectionMap, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at hq
  change eval (g ∘ y) (pderiv j ((MvPolynomial.map (g.comp (aeval (R := k) c).toRingHom)) (sumRingEquiv k s t p))) = _
  rw [pderiv_map, pderiv_sumRingEquiv]
  exact hq

/-- The rank information certified in a proper snapshot survives going to a bigger generic
component, arbitrary field extension and freezing the second block of seed coordinates. -/
theorem exists_fiber_minor (f : k →+* K₀) (x : s ⊕ t → K₀)
    (g : K →+* L) (y : s → K) (c : t → K) (P : E → MvPolynomial (s ⊕ t) k)
    (hcomponent : RingHom.ker (aeval (Sum.elim y c)) ≤ RingHom.ker (eval₂Hom f x))
    (B : ℕ) (hr : Fintype.card (s ⊕ t) ≤ (derivMatrix f x P).rank + B) :
    ∃ n : ℕ, Fintype.card s ≤ n + B ∧ ∃ row : Fin n → E, ∃ col : Fin n → s,
      Function.Injective row ∧ Function.Injective col ∧
      (Matrix.of (fun i j : Fin n ↦ eval (g ∘ y)
        (pderiv (col j) (FiberIsolation.sectionMap g c (P (row i)))))).det ≠ 0 := by
  let A : Matrix E (s ⊕ t) (MvPolynomial (s ⊕ t) k) := fun i j ↦ pderiv j (P i)
  let G := g.comp (aeval (R := k) (Sum.elim y c)).toRingHom
  have hk : RingHom.ker G ≤ RingHom.ker (eval₂Hom f x) := by
    intro p hp
    exact hcomponent ((map_eq_zero g).mp (RingHom.mem_ker.mp hp))
  have ht := rank_specialization (eval₂Hom f x) G hk A
  change (derivMatrix f x P).rank ≤ (A.map G).rank at ht
  have hu := restrict_columns (A.map G) B (by omega)
  let U : Matrix E s L := (A.map G).submatrix id Sum.inl
  obtain ⟨a,b,ha,hb,hd⟩ := rank_minor U
  refine ⟨U.rank,hu,a,b,ha,hb,?_⟩
  have hmat : Matrix.of (fun i j : Fin U.rank ↦ eval (g ∘ y)
        (pderiv (b j) (FiberIsolation.sectionMap g c (P (a i))))) = U.submatrix a b := by
    ext i j
    exact fiber_derivative ..
  rwa [hmat]

end Fiber
end Erdos104.GateJacobian
