import Submission.CayleyCenter

/-! # Generic Cayley tangent projections on constant field subspaces

The normalized coefficients of a vector on an `m`-plane have transcendence degree
at most `m−1`, and strictly less on a proper projective quadric.  The Cayley center
bound can therefore be applied without specializing the generic skew variables.
-/

open Matrix Algebra MvPolynomial Set
open scoped Matrix

noncomputable section
namespace Erdos1083.CayleyTangent

variable {K F : Type} [Field K] [Field F] [Algebra K F]

open scoped IntermediateField.algebraAdjoinAdjoin in
private lemma trdeg_range {ι : Type} [Fintype ι] (x : ι → F) :
    trdeg K (IntermediateField.adjoin K (range x)) ≤ Fintype.card ι ∧
    ((Fintype.card ι : Cardinal) ≤ trdeg K (IntermediateField.adjoin K (range x)) →
      AlgebraicIndependent K x) := by
  let E := IntermediateField.adjoin K (range x)
  let S := Algebra.adjoin K (range x)
  have hEq : trdeg K E = trdeg K S := by
    rw [← trdeg_add_eq K S, trdeg_eq_zero_iff.mpr (inferInstance : Algebra.IsAlgebraic S E), add_zero]
  change trdeg K E ≤ _ ∧ (_ ≤ trdeg K E → _)
  rw [hEq]
  constructor
  · rw [show S = (aeval (R:=K) x).range from Algebra.adjoin_range_eq_range_aeval _ _]
    simpa [MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fintype] using
      trdeg_le_of_surjective _ (aeval (R:=K) x).rangeRestrict_surjective
  · let v (i : ι) : S := ⟨x i, Algebra.subset_adjoin (Set.mem_range_self _)⟩
    have hgen : Algebra.adjoin K (range v) = ⊤ := by
      apply top_unique; intro a _
      obtain ⟨p,hp⟩ : ∃ p : MvPolynomial ι K, aeval x p = (a:F) := by
        simpa [S, Algebra.adjoin_range_eq_range_aeval, AlgHom.mem_range] using a.property
      rw [Algebra.adjoin_range_eq_range_aeval]
      refine ⟨p, Subtype.ext ?_⟩
      change S.val ((aeval v) p) = a.val
      exact (MvPolynomial.comp_aeval_apply v S.val p).trans hp
    have : Algebra.IsAlgebraic (Algebra.adjoin K (range v)) S := ⟨fun a =>
      isAlgebraic_algebraMap (A:=S) (⟨a,by rw [hgen]; trivial⟩ : Algebra.adjoin K (range v))⟩
    intro hle
    have h := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite K v
      (by simpa [Cardinal.mk_fintype] using hle)
    exact h.1.map' (f:=S.val) Subtype.val_injective

private abbrev Off {m : ℕ} (t : Fin m) := {i : Fin m // i ≠ t}

private def chartVar {m : ℕ} (t i : Fin m) : MvPolynomial (Off t) K :=
  if h : i = t then 1 else X ⟨i,h⟩

private lemma eval_chartVar {m : ℕ} (v : Fin m → K) (t : Fin m) (ht : v t = 1) :
    (fun i => eval (fun j : Off t => v j) (chartVar t i)) = v := by
  funext i; by_cases h : i=t <;> simp [chartVar, h, ht]

private lemma aeval_chartVar {m : ℕ} (v : Fin m → F) (t : Fin m) (ht : v t = 1) :
    (fun i => aeval (fun j : Off t => v j) (chartVar (K:=K) t i)) = v := by
  funext i; by_cases h : i=t <;> simp [chartVar, h, ht]

/-- Pullback of the standard quadratic form, without conjugation, by a matrix. -/
def sqForm {m d : ℕ} {L : Type*} [CommRing L] (M : Matrix (Fin d) (Fin m) L) (v : Fin m → L) : L :=
  (M *ᵥ v) ⬝ᵥ (M *ᵥ v)

private lemma sqForm_smul {m d : ℕ} {L : Type*} [CommRing L] (M : Matrix (Fin d) (Fin m) L) (c : L) (v : Fin m → L) :
    sqForm M (c • v) = c^2 * sqForm M v := by
  simp [sqForm, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, pow_two, mul_assoc]

private def qPoly {m d : ℕ} {ι : Type*} (M : Matrix (Fin d) (Fin m) K) (vars : Fin m → MvPolynomial ι K) :
    MvPolynomial ι K := ∑ j, (∑ i, C (M j i) * vars i)^2

private lemma eval_qPoly {m d : ℕ} {ι : Type*} (M : Matrix (Fin d) (Fin m) K) (vars : Fin m → MvPolynomial ι K)
    (v : ι → K) : eval v (qPoly M vars) = sqForm M (fun i => eval v (vars i)) := by
  simp [qPoly, sqForm, Matrix.mulVec, dotProduct, pow_two]

private lemma aeval_qPoly {m d : ℕ} {ι : Type*} (M : Matrix (Fin d) (Fin m) K) (vars : Fin m → MvPolynomial ι K)
    (v : ι → F) : aeval v (qPoly M vars) = sqForm (M.map (algebraMap K F)) (fun i => aeval v (vars i)) := by
  simp [qPoly, sqForm, Matrix.mulVec, dotProduct, pow_two]

private lemma exists_nonnull_on_chart {m d : ℕ} [Infinite K] (M N : Matrix (Fin d) (Fin m) K)
    (hNN : ∃ v, sqForm M v ≠ sqForm N v) (t : Fin m) :
    ∃ v : Fin m → K, v t = 1 ∧ sqForm M v ≠ sqForm N v := by
  let Q := qPoly M X - qPoly N X
  obtain ⟨w,hw⟩ := hNN
  have hQ : Q ≠ 0 := by
    intro h; apply hw; simpa [Q,eval_qPoly, sub_eq_zero] using congrArg (eval w) h
  have hnz := mul_ne_zero (MvPolynomial.X_ne_zero (R:=K) t) hQ
  obtain ⟨v,hv⟩ : ∃ v : Fin m → K, eval v (X t * Q) ≠ 0 := by
    by_contra! h; apply hnz; apply MvPolynomial.funext; simpa using h
  rw [map_mul, MvPolynomial.eval_X, mul_ne_zero_iff] at hv
  refine ⟨(v t)⁻¹ • v, by simp [hv.1], ?_⟩
  rw [sqForm_smul, sqForm_smul]
  simpa [Q, eval_qPoly, hv.1, sub_eq_zero] using hv.2

private lemma trdeg_of_chart_zero {m d : ℕ} [Infinite K] (M N : Matrix (Fin d) (Fin m) K)
    (hNN : ∃ v, sqForm M v ≠ sqForm N v) (v : Fin m → F) (t : Fin m) (ht : v t = 1)
    (hQ : sqForm (M.map (algebraMap K F)) v = sqForm (N.map (algebraMap K F)) v) :
    trdeg K (IntermediateField.adjoin K (range (fun j : Off t => v j))) < ((m - 1 : ℕ) : Cardinal) := by
  let Q := qPoly M (chartVar t) - qPoly N (chartVar t)
  have hQne : Q ≠ 0 := by
    obtain ⟨z,hz,hn⟩ := exists_nonnull_on_chart M N hNN t
    intro he; apply hn
    simpa [Q, eval_qPoly, eval_chartVar z t hz, sub_eq_zero] using congrArg (eval (fun j : Off t => z j)) he
  let a := fun j : Off t => v j
  have hvan : (aeval a) Q = 0 := by
    simp [Q, a, aeval_qPoly, aeval_chartVar (K:=K) v t ht, hQ]
  by_contra! hge
  have hgen : AlgebraicIndependent K a := (trdeg_range (K:=K) a).2 (by simpa [Off, Fintype.card_subtype_compl] using hge)
  exact hQne (algebraicIndependent_iff.mp hgen Q hvan)

/-- No normalized center of residue transcendence degree less than `d−1`. -/
def NoSmallCenter {d : ℕ} (K : Type) [Field K] [Algebra K F] (U : Matrix (Fin d) (Fin d) F) : Prop :=
  ∀ (W : IntermediateField K F), Algebra.trdeg K W < ((d - 1 : ℕ) : Cardinal) →
    ∀ x y : Fin d → F, (∀ i, x i ∈ W) → (∀ i, y i ∈ W) → x ≠ 0 → U *ᵥ x ≠ y

/-- A non-null constant `d`-plane or any constant rank `< d` pair subspace retains its
full rank upon generic Cayley difference projection. This formulation works with arbitrary
constant spanning columns and coefficients in any common ambient field extension. -/
theorem NoSmallCenter.eq_zero_of_collision {d m : ℕ} [Infinite K] (U : Matrix (Fin d) (Fin d) F)
    (hU : Uᵀ * U = 1) (hsmall : NoSmallCenter K U) (M N : Matrix (Fin d) (Fin m) K)
    (hgood : m < d ∨ m = d ∧ ∃ v, sqForm M v ≠ sqForm N v)
    (c : Fin m → F) (hc : U *ᵥ ((M.map (algebraMap K F)) *ᵥ c) = (N.map (algebraMap K F)) *ᵥ c) :
    (M.map (algebraMap K F)) *ᵥ c = 0 ∧ (N.map (algebraMap K F)) *ᵥ c = 0 := by
  let A := M.map (algebraMap K F); let B := N.map (algebraMap K F)
  suffices hz : A *ᵥ c = 0 by exact ⟨hz, by simp [←hc, show M.map (algebraMap K F) = A from rfl, hz]⟩
  by_contra hx
  have hcn : c ≠ 0 := by rintro rfl; simp at hx
  obtain ⟨t,ht⟩ := Function.ne_iff.mp hcn
  have ht' : c t ≠ 0 := ht
  let v := (c t)⁻¹ • c
  have hv : v t = 1 := by simp [v, ht']
  let W := IntermediateField.adjoin K (range fun j : Off t => v j)
  have hvW (i : Fin m) : v i ∈ W := by
    by_cases hi : i=t
    · simp [hi,hv]
    · exact IntermediateField.subset_adjoin K _ (Set.mem_range_self (⟨i,hi⟩:Off t))
  have hrow (C : Matrix (Fin d) (Fin m) K) (j : Fin d) : ((C.map (algebraMap K F)) *ᵥ v) j ∈ W :=
    W.sum_mem (t:=Finset.univ) fun i _ => W.mul_mem (W.algebraMap_mem (C j i)) (hvW i)
  have hc' : U *ᵥ A *ᵥ v = B *ᵥ v := by
    change U *ᵥ A *ᵥ c = B *ᵥ c at hc
    simp [v, Matrix.mulVec_smul, hc]
  have hx' : A *ᵥ v ≠ 0 := by rw [show v = (c t)⁻¹ • c from rfl, Matrix.mulVec_smul]; exact smul_ne_zero (inv_ne_zero ht') hx
  have hlow : ((d-1 : ℕ) : Cardinal) ≤ trdeg K W := le_of_not_gt (fun hlt => hsmall W hlt _ _ (hrow M) (hrow N) hx' hc')
  rcases hgood with h|⟨rfl,h⟩
  · have hu : trdeg K W ≤ ((m-1:ℕ):Cardinal) := by
      simpa [Off, Fintype.card_subtype_compl] using (trdeg_range (K:=K) (fun j : Off t => v j)).1
    have hmd : d-1 ≤ m-1 := by exact_mod_cast hlow.trans hu
    have := t.isLt; omega
  · have hQ : sqForm A v = sqForm B v := by
      change (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = (B *ᵥ v) ⬝ᵥ (B *ᵥ v)
      rw [← hc', ← Matrix.dotProduct_transpose_mulVec U, Matrix.mulVec_mulVec _ Uᵀ U, hU, Matrix.one_mulVec]
    exact (trdeg_of_chart_zero M N h v t hv hQ).not_ge hlow

/-- Pair subspace over the full ambient field, spanned by the displayed constant columns. -/
def extendedCols {m d : ℕ} (M N : Matrix (Fin d) (Fin m) K) : Submodule F ((Fin d → F) × (Fin d → F)) :=
  Submodule.span F (range (fun i => ((fun j => algebraMap K F (M j i)), fun j => algebraMap K F (N j i))))

/-- Generic projection with matrix coefficients in the full field. -/
def difference {d : ℕ} (U : Matrix (Fin d) (Fin d) F) : ((Fin d → F) × (Fin d → F)) →ₗ[F] (Fin d → F) :=
  LinearMap.snd F _ _ - U.mulVecLin.comp (LinearMap.fst F _ _)

/-- Universally over all constant tangent spaces and in either determinant parity. -/
theorem exists_tangent_frame {d : ℕ} [Infinite K] [CharZero F] (hd : 0 < d) (u : CayleyCenter.Edge d → F)
    (hgen : AlgebraicIndependent K u) (sgn : F) (hs : sgn = 1 ∨ sgn = -1) :
    ∃ U : Matrix (Fin d) (Fin d) F, Uᵀ * U = 1 ∧ U.det = sgn ∧ NoSmallCenter K U ∧
      ∀ (m : ℕ) (M N : Matrix (Fin d) (Fin m) K),
        (m < d ∨ m = d ∧ ∃ v, sqForm M v ≠ sqForm N v) →
        Disjoint (extendedCols (F:=F) M N) (LinearMap.ker (difference U)) := by
  obtain ⟨U,hU,hsgn,hsmall⟩ := CayleyCenter.exists_frame_det_no_small_center hd u hgen sgn hs
  refine ⟨U,hU,hsgn,hsmall,fun m M N hgood => ?_⟩
  apply Submodule.disjoint_def.mpr
  intro z hz hker
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hz
  have ha : (M.map (algebraMap K F)) *ᵥ c = z.1 := by
    ext j; have h := congrArg (fun p : (Fin d → F) × (Fin d → F) => p.1 j) hc
    simpa [Matrix.mulVec, dotProduct, mul_comm, Prod.fst_sum, Finset.sum_apply] using h
  have hb : (N.map (algebraMap K F)) *ᵥ c = z.2 := by
    ext j; have h := congrArg (fun p : (Fin d → F) × (Fin d → F) => p.2 j) hc
    simpa [Matrix.mulVec, dotProduct, mul_comm, Prod.snd_sum, Finset.sum_apply] using h
  have heq : U *ᵥ z.1 = z.2 := (sub_eq_zero.mp (LinearMap.mem_ker.mp hker)).symm
  obtain ⟨h1,h2⟩ := NoSmallCenter.eq_zero_of_collision U hU hsmall M N hgood c (by rwa [ha,hb])
  exact Prod.ext (ha.symm.trans h1) (hb.symm.trans h2)

end Erdos1083.CayleyTangent
