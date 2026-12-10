import Submission.DistanceEstimateImports
import Submission.SimultaneousNormalization

/-! # Light Cayley and its supporting estimates -/

section File_CayleyCenter
/-  # Generic Cayley centers avoid loci of small transcendence degree -/
open Matrix Algebra Set
open scoped Matrix
noncomputable section
namespace Erdos1083.CayleyCenter
abbrev Edge (d : ℕ) := {e : Fin d × Fin d // e.1 < e.2}
abbrev upper {d : ℕ} {F : Type*} (A : Matrix (Fin d) (Fin d) F) (e : Edge d) := A e.val.1 e.val.2
private abbrev Away {d : ℕ} (t : Fin d) := {e : Edge d // e.val.1 ≠ t ∧ e.val.2 ≠ t}
private abbrev Star {d : ℕ} (t : Fin d) := {e : Edge d // ¬ (e.val.1 ≠ t ∧ e.val.2 ≠ t)}
private def toStar {d : ℕ} (t : Fin d) (i : {i : Fin d // i ≠ t}) : Star t :=
  if h : i.val < t then ⟨⟨(i.val,t),h⟩, by simp⟩
  else ⟨⟨(t,i.val),lt_of_le_of_ne (le_of_not_gt h) i.property.symm⟩, by simp⟩
private lemma toStar_inj {d : ℕ} (t : Fin d) : Function.Injective (toStar t) := by
  intro i j hij
  have h := congrArg (fun e : Star t => e.val.val) hij
  dsimp [toStar] at h
  apply Subtype.ext; split_ifs at h with hi hj hj <;> simp_all
private lemma away_card {d : ℕ} (t : Fin d) :
    d - 1 + Fintype.card (Away t) ≤ Fintype.card (Edge d) := by
  have h₁ := Fintype.card_le_of_injective _ (toStar_inj t)
  have h₂ := Fintype.card_congr (Equiv.sumCompl (fun e : Edge d => e.val.1 ≠ t ∧ e.val.2 ≠ t))
  rw [Fintype.card_sum] at h₂
  change Fintype.card (Away t) + Fintype.card (Star t) = _ at h₂
  rw [Fintype.card_subtype_compl, Fintype.card_fin] at h₁
  simp only [Fintype.card_unique] at h₁
  omega
variable {d : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
private def residual (W : IntermediateField K F) (A : Matrix (Fin d) (Fin d) F) (t : Fin d) :
    IntermediateField W F := IntermediateField.adjoin W (Set.range (fun e : Away t => upper A e.val))
private lemma off_mem (W : IntermediateField K F) (A : Matrix (Fin d) (Fin d) F)
    (hsk : ∀ i j, A j i = -A i j) (hdiag : ∀ i, A i i = 0) (t : Fin d) (i j : Fin d) (hi : i ≠ t) (hj : j ≠ t) :
    A i j ∈ residual W A t := by
  by_cases hij : i = j
  · simp [hij, hdiag]
  have hentry (e : Away t) : upper A e.val ∈ residual W A t :=
    IntermediateField.subset_adjoin _ _ (Set.mem_range_self e)
  rcases lt_or_gt_of_ne hij with h|h
  · exact hentry ⟨⟨(i,j),h⟩,hi,hj⟩
  · rw [hsk j i]; exact (residual W A t).neg_mem (hentry ⟨⟨(j,i),h⟩,hj,hi⟩)
private lemma star_mem (W : IntermediateField K F) (A : Matrix (Fin d) (Fin d) F)
    (hsk : ∀ i j, A j i = -A i j) (hdiag : ∀ i, A i i = 0)
    (p q : Fin d → F) (hp : ∀ i, p i ∈ W) (hq : ∀ i, q i ∈ W)
    (heq : A *ᵥ p = q) (t : Fin d) (ht : p t ≠ 0) (i : Fin d) : A i t ∈ residual W A t := by
  by_cases hi : i = t
  · simp [hi, hdiag]
  let B := residual W A t
  have base_mem {x : F} (hx : x ∈ W) : x ∈ B := B.algebraMap_mem ⟨x,hx⟩
  let S := ∑ j ∈ Finset.univ.erase t, A i j * p j
  have hS : S ∈ B := B.sum_mem fun j hj => B.mul_mem
    (off_mem W A hsk hdiag t i j hi (Finset.mem_erase.mp hj).1) (base_mem (hp j))
  have hs := (Finset.sum_erase_add Finset.univ (fun j => A i j * p j) (Finset.mem_univ t)).trans (congrFun heq i)
  have hrewrite : A i t = (q i - S)/(p t) := by apply (eq_div_iff ht).mpr; exact eq_sub_of_add_eq' hs
  rw [hrewrite]; exact B.div_mem (B.sub_mem (base_mem (hq i)) hS) (base_mem (hp t))
open scoped IntermediateField.algebraAdjoinAdjoin in
private lemma trdeg_adjoin_range_le {ι : Type} [Fintype ι] {B L : Type} [Field B] [Field L] [Algebra B L]
    (x : ι → L) : Algebra.trdeg B (IntermediateField.adjoin B (Set.range x)) ≤ Fintype.card ι := by
  let E := IntermediateField.adjoin B (Set.range x)
  let S := Algebra.adjoin B (Set.range x)
  have hzero : Algebra.trdeg S E = 0 := trdeg_eq_zero_iff.mpr inferInstance
  change Algebra.trdeg B E ≤ _
  rw [← trdeg_add_eq B S, hzero, add_zero]
  rw [show S = (MvPolynomial.aeval (R := B) x).range from Algebra.adjoin_range_eq_range_aeval _ _]
  have h := trdeg_le_of_surjective _ (MvPolynomial.aeval (R := B) x).rangeRestrict_surjective
  simpa [MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fintype] using h
theorem trdeg_of_skew_equation (W : IntermediateField K F) (A : Matrix (Fin d) (Fin d) F)
    (hsk : ∀ i j, A j i = -A i j) (hdiag : ∀ i, A i i = 0)
    (hgen : AlgebraicIndependent K (upper A))
    (p q : Fin d → F) (hp : ∀ i, p i ∈ W) (hq : ∀ i, q i ∈ W) (hne : p ≠ 0) (heq : A *ᵥ p = q) :
    ((d - 1 : ℕ) : Cardinal) ≤ Algebra.trdeg K W := by
  classical
  obtain ⟨t,ht⟩ := Function.ne_iff.mp hne
  let G := residual W A t
  have hA (i j : Fin d) : A i j ∈ G := by
    by_cases hj : j = t
    · subst j; exact star_mem W A hsk hdiag p q hp hq heq t ht i
    · by_cases hi : i = t
      · subst i; rw [hsk j t]; exact G.neg_mem (star_mem W A hsk hdiag p q hp hq heq t ht j)
      · exact off_mem W A hsk hdiag t i j hi hj
  let u (e : Edge d) : G := ⟨upper A e, hA _ _⟩
  let : FaithfulSMul W G := (faithfulSMul_iff_algebraMap_injective W G).mpr (algebraMap W G).injective
  have hind : AlgebraicIndependent K u := AlgebraicIndependent.of_comp (G.val.restrictScalars K) hgen
  have hhi : (Fintype.card (Edge d) : Cardinal) ≤ Algebra.trdeg K G := by
    simpa [Cardinal.mk_fintype] using hind.cardinalMk_le_trdeg
  have hlo : Algebra.trdeg W G ≤ (Fintype.card (Away t) : Cardinal) := trdeg_adjoin_range_le _
  rw [← trdeg_add_eq K W] at hhi
  have h := hhi.trans (add_le_add_right hlo _)
  by_contra! hc
  obtain ⟨k,hk⟩ := Cardinal.lt_aleph0.mp (hc.trans Cardinal.natCast_lt_aleph0)
  rw [hk] at hc h
  norm_cast at hc h
  have := away_card t
  omega
def skew {R : Type*} [AddGroup R] (u : Edge d → R) : Matrix (Fin d) (Fin d) R :=
  fun i j => if h : i < j then u ⟨(i,j),h⟩ else if h : j < i then -u ⟨(j,i),h⟩ else 0
private lemma skew_upper {R : Type*} [AddGroup R] (u : Edge d → R) : upper (skew u) = u := by
  funext e; simp [upper, skew, e.property]
private lemma skew_swap {R : Type*} [AddGroup R] (u : Edge d → R) (i j : Fin d) :
    skew u j i = -skew u i j := by
  rcases lt_trichotomy i j with h|rfl|h
  · simp [skew, h, h.asymm]
  · simp [skew]
  · simp [skew, h, h.asymm]
private lemma skew_diag {R : Type*} [AddGroup R] (u : Edge d → R) (i : Fin d) : skew u i i = 0 := by
  simp [skew]
private lemma skew_zero {R : Type*} [AddGroup R] : skew (0 : Edge d → R) = 0 := by
  ext i j; simp [skew]
lemma map_skew {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (u : Edge d → R) :
    f.mapMatrix (skew u) = skew (f ∘ u) := by
  ext i j; change f (skew u i j) = skew (f ∘ u) i j; simp only [skew]; split_ifs <;> simp
lemma det_skew_add_ne_zero (u : Edge d → F) (hgen : AlgebraicIndependent K u) :
    (1 + skew u).det ≠ 0 := by
  let X : Edge d → MvPolynomial (Edge d) K := MvPolynomial.X
  let p := (1 + skew X).det
  let Φ : MvPolynomial (Edge d) K →+* F := (MvPolynomial.aeval u).toRingHom
  let φ : MvPolynomial (Edge d) K →+* K := MvPolynomial.eval 0
  have heval : Φ p = (1 + skew u).det := by
    change Φ (1 + skew X).det = _
    rw [RingHom.map_det, map_add, map_one, map_skew]
    rw [show Φ ∘ X = u by funext e; simp [Φ,X]]
  have heval₀ : φ p = 1 := by
    change φ (1 + skew X).det = _
    rw [RingHom.map_det, map_add, map_one, map_skew, show φ ∘ X = 0 by funext e; simp [φ,X], skew_zero, add_zero, Matrix.det_one]
  intro hzero
  apply one_ne_zero (α := K)
  have h : p = 0 := algebraicIndependent_iff.mp hgen p (heval.trans hzero)
  simpa [h] using heval₀.symm
def cayley (u : Edge d → F) : Matrix (Fin d) (Fin d) F :=
  (1 - skew u) * (1 + skew u)⁻¹
lemma cayley_facts (u : Edge d → F) (hgen : AlgebraicIndependent K u) :
    (1 + skew u) * cayley u = 1 - skew u ∧ (cayley u)ᵀ * cayley u = 1 ∧ (cayley u).det = 1 := by
  let X := 1 + skew u; let Y := 1 - skew u
  have hsk : (skew u)ᵀ = -skew u := Matrix.ext fun i j => skew_swap u i j
  have hX : Xᵀ = Y := by simp [X,Y, hsk, sub_eq_add_neg]
  have hY : Yᵀ = X := by rw [← hX, Matrix.transpose_transpose]
  have hXY : X * Y = Y * X := by dsimp [X,Y]; noncomm_ring
  have hxDet : IsUnit X.det := isUnit_iff_ne_zero.mpr (det_skew_add_ne_zero u hgen)
  have hdet : Y.det = X.det := by rw [← hX, Matrix.det_transpose]
  have hyDet : IsUnit Y.det := hdet ▸ hxDet
  change X * (Y * X⁻¹) = Y ∧ (Y * X⁻¹)ᵀ * (Y * X⁻¹) = 1 ∧ (Y * X⁻¹).det = 1
  have hl : X * (Y * X⁻¹) = Y := by rw [←mul_assoc, hXY, mul_assoc, Matrix.mul_nonsing_inv _ hxDet, mul_one]
  refine ⟨hl, ?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hX, hY, mul_assoc, hl, Matrix.nonsing_inv_mul _ hyDet]
  · rw [Matrix.det_mul, hdet, ← Matrix.det_mul, Matrix.mul_nonsing_inv _ hxDet, Matrix.det_one]
variable [CharZero F]
theorem trdeg_of_cayley_collision (u : Edge d → F) (hgen : AlgebraicIndependent K u)
    (W : IntermediateField K F) (x y : Fin d → F) (hxW : ∀ i, x i ∈ W) (hyW : ∀ i, y i ∈ W)
    (hx : x ≠ 0) (hc : cayley u *ᵥ x = y) : ((d-1:ℕ):Cardinal) ≤ Algebra.trdeg K W := by
  let A := skew u
  have hm := congrArg (fun M => M *ᵥ x) (cayley_facts u hgen).1
  change ((1 + A) * cayley u) *ᵥ x = (1 - A) *ᵥ x at hm
  rw [← Matrix.mulVec_mulVec, hc, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.one_mulVec] at hm
  have hxy : A *ᵥ (x+y) = x-y := by
    rw [Matrix.mulVec_add]; ext i; have hi := congrFun hm i
    simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢; linear_combination hi
  have hn : x + y ≠ 0 := by
    intro h; rw [h, Matrix.mulVec_zero] at hxy
    have h' := sub_eq_zero.mp hxy.symm
    rw [← h'] at h
    apply hx; ext i; exact add_self_eq_zero.mp (congrFun h i)
  apply trdeg_of_skew_equation W A (skew_swap u) (skew_diag u) (by simpa [A,skew_upper] using hgen)
    _ _ (fun i => W.add_mem (hxW i) (hyW i)) (fun i => W.sub_mem (hxW i) (hyW i)) hn hxy
end Erdos1083.CayleyCenter
end
end File_CayleyCenter

section File_CayleyTangent
/-  # Generic Cayley tangent projections on constant field subspaces -/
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
def NoSmallCenter {d : ℕ} (K : Type) [Field K] [Algebra K F] (U : Matrix (Fin d) (Fin d) F) : Prop :=
  ∀ (W : IntermediateField K F), Algebra.trdeg K W < ((d - 1 : ℕ) : Cardinal) →
    ∀ x y : Fin d → F, (∀ i, x i ∈ W) → (∀ i, y i ∈ W) → x ≠ 0 → U *ᵥ x ≠ y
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
def extendedCols {m d : ℕ} (M N : Matrix (Fin d) (Fin m) K) : Submodule F ((Fin d → F) × (Fin d → F)) :=
  Submodule.span F (range (fun i => ((fun j => algebraMap K F (M j i)), fun j => algebraMap K F (N j i))))
def difference {d : ℕ} (U : Matrix (Fin d) (Fin d) F) : ((Fin d → F) × (Fin d → F)) →ₗ[F] (Fin d → F) :=
  LinearMap.snd F _ _ - U.mulVecLin.comp (LinearMap.fst F _ _)
end Erdos1083.CayleyTangent
end
end File_CayleyTangent

section File_PrimeBaseChange
/-  # Affine coordinate ideals and extension of the coefficient field -/
noncomputable section
open MvPolynomial Module Finset
namespace Erdos1083.BaseChange
variable {k E σ : Type*} [Field k] [Field E] [Algebra k E]
abbrev newCoeffs (E : Type*) [Field E] [Algebra k E] := MvPolynomial.map (σ := σ) (algebraMap k E)
def part (l : E →ₗ[k] k) : MvPolynomial σ E →ₗ[k] MvPolynomial σ k :=
  (AddMonoidAlgebra.coeffLinearEquiv k).symm.toLinearMap.comp <|
    (Finsupp.mapRange.linearMap l).comp (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap
@[simp] lemma coeff_part (l : E →ₗ[k] k) (p : MvPolynomial σ E) (m : σ →₀ ℕ) :
    (part l p).coeff m = l (p.coeff m) := rfl
lemma part_deg_le (l : E →ₗ[k] k) (p : MvPolynomial σ E) : (part l p).totalDegree ≤ p.totalDegree := by
  apply (mem_restrictTotalDegree _ _ _).mp
  intro m hm; apply le_totalDegree
  change m ∈ (part l p).support at hm
  rw [MvPolynomial.mem_support_iff] at hm ⊢; contrapose! hm; simp [hm]
lemma part_mul_map (l : E →ₗ[k] k) (p : MvPolynomial σ E) (q : MvPolynomial σ k) :
    part l (p * newCoeffs E q) = part l p * q := by
  classical
  ext m
  simp only [coeff_part, coeff_mul, map_sum, newCoeffs, coeff_map]
  apply Finset.sum_congr rfl
  intro ab _
  rw [mul_comm _ (algebraMap k E _), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
lemma part_smul_map (l : E →ₗ[k] k) (c : E) (q : MvPolynomial σ k) :
    part l (c • newCoeffs E q) = l c • q := by
  ext m
  simp only [coeff_part, coeff_smul, newCoeffs, coeff_map, smul_eq_mul]
  rw [mul_comm _ (algebraMap k E _), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
def coeffIndices {ι : Type*} (b : Basis ι k E) (p : MvPolynomial σ E) : Finset ι := by
  classical
  exact p.support.biUnion fun m => (b.repr (p.coeff m)).support
lemma decompose {ι : Type*} (b : Basis ι k E) (p : MvPolynomial σ E) :
    (∑ i ∈ coeffIndices b p, b i • newCoeffs E (part (b.coord i) p)) = p := by
  classical
  ext m
  simp only [coeff_sum, coeff_smul, newCoeffs, coeff_map, coeff_part, smul_eq_mul]
  have hsum := b.linearCombination_repr (p.coeff m)
  change ∑ i ∈ (b.repr (p.coeff m)).support, b.repr (p.coeff m) i • b i = _ at hsum
  rw [← hsum]
  conv_lhs => rw [hsum]
  symm; apply Finset.sum_subset_zero_on_sdiff
  · intro i hi
    by_cases hm : m∈p.support
    · unfold coeffIndices; exact Finset.mem_biUnion.mpr ⟨m,hm,hi⟩
    · simp_all
  · intro i hi
    have h0 : b.repr (p.coeff m) i = 0 := Finsupp.notMem_support_iff.mp (Finset.mem_sdiff.mp hi).2
    simp [Basis.coord_apply,h0]
  · intro i _; simp [Algebra.smul_def, Basis.coord_apply, mul_comm]
variable {I : Ideal (MvPolynomial σ k)}
theorem part_mem_of_mem_map (l : E →ₗ[k] k) {p : MvPolynomial σ E}
    (hp : p ∈ I.map (newCoeffs E)) : part l p ∈ I := by
  classical
  unfold Ideal.map Ideal.span at hp
  obtain ⟨u,s,hs,-,hu⟩ := Submodule.mem_span_iff_exists_finset_subset.mp hp
  rw [← hu, map_sum]
  apply I.sum_mem
  intro v hv; obtain ⟨a,ha,rfl⟩ := hs hv
  change part l (u _ * newCoeffs E a) ∈ I
  rw [part_mul_map]; exact I.mul_mem_left _ ha
theorem mem_map_iff_parts {ι : Type*} (b : Basis ι k E) {p : MvPolynomial σ E} :
    p ∈ I.map (newCoeffs E) ↔ ∀ i, part (b.coord i) p ∈ I := by
  constructor
  · intro h i; exact part_mem_of_mem_map _ h
  · intro h
    rw [← decompose b p]; apply Ideal.sum_mem
    intro i _; rw [← C_mul']
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (h i))
private theorem part_monomial (l : E →ₗ[k] k) (m : σ →₀ ℕ) (z : E) :
    part l (monomial m z) = monomial m (l z) := by
  classical
  ext j; by_cases h : m = j <;> simp [coeff_monomial, h]
theorem eval_part (l : E →ₗ[k] k) (p : MvPolynomial σ E) (x : σ → k) :
    aeval x (part l p) = l (aeval (R := E) (algebraMap k E ∘ x) p) := by
  classical
  rw [p.as_sum, map_sum, map_sum, map_sum, map_sum]
  apply sum_congr rfl; intro m _
  simp only [part_monomial, aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply,
    Function.comp_apply, Finsupp.prod, ← map_pow, ← map_prod]
  rw [mul_comm _ (algebraMap _ _ _), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
theorem extension_vanishingIdeal (Y : Set (σ → k)) :
    (vanishingIdeal k Y).map (newCoeffs E) =
    vanishingIdeal E ((fun x : σ → k => algebraMap k E ∘ x) '' Y) := by
  classical
  let b := Module.Free.chooseBasis k E
  ext p
  rw [mem_map_iff_parts b, mem_vanishingIdeal_iff]
  constructor
  · rintro h _ ⟨x,hx,rfl⟩
    apply b.repr.injective; ext i
    have hxi := h i x hx
    rw [eval_part] at hxi
    simpa only [Basis.coord_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply] using hxi
  · intro h i x hx
    rw [eval_part, h _ ⟨_,hx,rfl⟩, map_zero]
theorem extension_prime [Finite σ] [IsAlgClosed k] (I : Ideal (MvPolynomial σ k)) [I.IsPrime] :
    (I.map (newCoeffs E)).IsPrime := by
  classical
  let b := Module.Free.chooseBasis k E
  have he : I.map (newCoeffs E) = vanishingIdeal E
      ((fun x : σ → k => algebraMap k E ∘ x) '' zeroLocus k I) := by
    simpa only [IsPrime.vanishingIdeal_zeroLocus] using extension_vanishingIdeal (E := E) (zeroLocus k I)
  have exists_pt {p : MvPolynomial σ k} (hp : p ∉ I) : ∃ x ∈ zeroLocus k I, aeval x p ≠ 0 := by
    by_contra! h
    exact hp (by simpa using (show p ∈ vanishingIdeal k (zeroLocus k I) from h))
  refine ⟨?_,?_⟩
  · intro h
    obtain ⟨x,hx,_⟩ := exists_pt (p := 1) (Ideal.IsPrime.one_notMem (inferInstance : I.IsPrime))
    have h1 :_ := (h ▸ Submodule.mem_top : (1 : MvPolynomial σ E) ∈ I.map (newCoeffs E))
    rw [he] at h1
    simpa using h1 _ ⟨x,hx,rfl⟩
  · intro p q hpq
    by_contra! h
    obtain ⟨i, hi⟩ := not_forall.mp (h.1 ∘ (mem_map_iff_parts b).mpr)
    obtain ⟨j, hj⟩ := not_forall.mp (h.2 ∘ (mem_map_iff_parts b).mpr)
    have hn : part (b.coord i) p * part (b.coord j) q ∉ I := fun h =>
      ((Ideal.IsPrime.mul_mem_iff_mem_or_mem (inferInstance : I.IsPrime)).mp h).elim hi hj
    obtain ⟨x,hx,hxv⟩ := exists_pt hn
    rw [map_mul, eval_part, eval_part] at hxv
    rw [he] at hpq
    have hz := hpq _ ⟨x,hx,rfl⟩
    rw [map_mul, mul_eq_zero] at hz
    rcases hz with hz|hz <;> simp_all
private abbrev cls {r : Type*} [Field r] (P : Ideal (MvPolynomial σ r)) := Ideal.Quotient.mkₐ r P
theorem independent_on_extension {α : Type*} [Fintype α] (q : α → MvPolynomial σ k)
    (h : LinearIndependent k (fun j => cls I (q j))) :
    LinearIndependent E (fun j => cls (I.map (newCoeffs E)) (newCoeffs E (q j))) := by
  classical
  let b := Module.Free.chooseBasis k E
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  let n := ∑ j, c j • newCoeffs E (q j)
  have h0 : n ∈ I.map (newCoeffs E) := (Ideal.Quotient.eq_zero_iff_mem).mp (by
    change cls _ n = 0; simpa only [n, map_sum, map_smul] using hc)
  have hi (i) : ∑ j, (b.coord i) (c j) • cls I (q j) = 0 := by
    have H := (Ideal.Quotient.eq_zero_iff_mem).mpr (part_mem_of_mem_map (b.coord i) h0)
    change cls I (part (b.coord i) n) = _ at H
    simpa only [n, map_sum, part_smul_map, map_smul] using H
  exact b.repr.injective <| Finsupp.ext fun i => (Fintype.linearIndependent_iff.mp h _ (hi i) j).trans (by simp)
abbrev filt {r : Type*} [Field r] (P : Ideal (MvPolynomial σ r)) (D : ℕ) :=
  (restrictTotalDegree σ r D).map (cls P).toLinearMap
theorem mapInFilt (D : ℕ) {p : MvPolynomial σ k} (hp : p ∈ restrictTotalDegree σ k D) :
    newCoeffs E p ∈ restrictTotalDegree σ E D := by
  intro m hm; apply hp
  contrapose! hm
  change m ∉ p.support at hm
  change m ∉ (newCoeffs E p).support
  rw [MvPolynomial.notMem_support_iff, newCoeffs, coeff_map, MvPolynomial.notMem_support_iff.mp hm, map_zero]
set_option maxHeartbeats 1000000 in
theorem finrank_filt_extension [Finite σ] (I : Ideal (MvPolynomial σ k)) (D : ℕ) :
    finrank E (filt (I.map (newCoeffs E)) D) = finrank k (filt I D) := by
  classical
  let b := Module.finBasis k (filt I D)
  let n := finrank k (filt I D)
  let T := I.map (newCoeffs E)
  have hq (i : Fin n) : ∃ q ∈ restrictTotalDegree σ k D, cls I q = (b i).val := (b i).prop
  choose q hq hqeq using hq
  have hqind : LinearIndependent k (fun i => cls I (q i)) := by
    simp_rw [hqeq]; exact b.linearIndependent.map' (filt I D).subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  let G (i : Fin n) : filt T D := ⟨cls T (newCoeffs E (q i)), _, mapInFilt D (hq i), rfl⟩
  have hGi : LinearIndependent E G := LinearIndependent.of_comp (filt T D).subtype (independent_on_extension (E := E) q hqind)
  have hGs : ⊤ ≤ Submodule.span E (Set.range G) := by
    let Q := Ideal.quotientMapₐ T (MvPolynomial.mapAlgHom (Algebra.ofId k E)) (fun _ h ↦ Ideal.mem_map_of_mem _ h)
    have hcls (p : MvPolynomial σ k) : Q (cls I p) = cls T (newCoeffs E p) := rfl
    have hqQ (i : Fin n) : Q (b i).val = (G i).val := by rw [← hqeq]; rfl
    have hpQ {p : MvPolynomial σ k} (hp : p ∈ restrictTotalDegree σ k D) :
        ∃ a : Fin n → E, ∑ i, a i • (G i).val = cls T (newCoeffs E p) := by
      let v : filt I D := ⟨cls I p, _, hp, rfl⟩
      use fun i => algebraMap k E ((b.repr v) i)
      have htmp := congrArg Q (congrArg Subtype.val (b.sum_repr v))
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_smul, hqQ, v,
        hcls, algebraMap_smul] using htmp
    intro v hv
    obtain ⟨p,hp,heq⟩ := v.property
    change cls T p = v.val at heq
    let a := Module.Free.chooseBasis k E
    have hm (j) : part (a.coord j) p ∈ restrictTotalDegree σ k D :=
      (mem_restrictTotalDegree ..).mpr ((part_deg_le _ p).trans ((mem_restrictTotalDegree ..).mp hp))
    choose c hc using fun j => hpQ (hm j)
    apply (Submodule.mem_span_range_iff_exists_fun E).mpr
    use fun i => ∑ j ∈ coeffIndices a p, a j * c j i
    apply Subtype.ext
    rw [← heq]
    conv_rhs => rw [← decompose a p, map_sum]
    simp only [map_smul, ← hc, Finset.smul_sum, smul_smul, Submodule.coe_sum, Submodule.coe_smul_of_tower,
      Finset.sum_smul]; exact Finset.sum_comm
  exact (Module.finrank_eq_card_basis (Basis.mk hGi hGs)).trans (Fintype.card_fin n)
end Erdos1083.BaseChange
end
end File_PrimeBaseChange

section File_MixedFrameField
/-  # The generic frame field remains independent over the physical generic point -/
open Matrix Module MvPolynomial Set
open scoped Matrix
noncomputable section
namespace Erdos1083.MixedFrameField
variable {k E Ω σ : Type*} [Field k] [Field E] [Field Ω] [Algebra k E] [Algebra E Ω] [Algebra k Ω] [IsScalarTower k E Ω]
private lemma repr_fraction (x : σ → Ω) (p : IntermediateField.adjoin k (range x)) :
    ∃ g h : MvPolynomial σ k, aeval x h ≠ 0 ∧ (p : Ω) * aeval x h = aeval x g := by
  obtain ⟨g,h,hh⟩ := (IntermediateField.mem_adjoin_range_iff k x p).mp p.property
  by_cases h0 : aeval x h = 0
  · exact ⟨0,1,by simp,by simp [hh,h0]⟩
  · exact ⟨g,h,h0,(eq_div_iff h0).mp hh⟩
theorem linearlyDisjoint_of_ker_eq_map (x : σ → Ω) (I : Ideal (MvPolynomial σ k))
    (hI : RingHom.ker (aeval (R:=E) x).toRingHom = I.map (BaseChange.newCoeffs E)) :
    (IntermediateField.adjoin k (range x)).LinearDisjoint E := by
  classical
  let W := IntermediateField.adjoin k (range x)
  let b := Module.Free.chooseBasis k E
  apply IntermediateField.LinearDisjoint.of_basis_right' b
  apply linearIndependent_iff'.mpr
  intro S c hsum j hj
  choose r s hs hrs using fun i => repr_fraction x (c i)
  let H : Ω := ∏ i ∈ S, aeval x (s i)
  have hn : H ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hs i)
  let g i := r i * ∏ a ∈ S.erase i, s a
  have hg i (hi : i ∈ S) : aeval x (g i) = (c i : Ω) * H := by
    simp only [g, map_mul, map_prod, ← hrs i]; rw [mul_assoc, Finset.mul_prod_erase S (fun i => aeval x (s i)) hi]
  let G := ∑ i ∈ S, b i • BaseChange.newCoeffs E (g i)
  have hG : G ∈ I.map (BaseChange.newCoeffs E) := by
    rw [← hI]; change aeval (R:=E) x G = 0
    simp only [G, map_sum, ← MvPolynomial.C_mul', map_mul, aeval_C, BaseChange.newCoeffs, aeval_map_algebraMap]
    calc ∑ i ∈ S, (algebraMap E Ω) (b i) * (aeval x) (g i)
          = H * ∑ i ∈ S, (c i : Ω) * algebraMap E Ω (b i) := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i hi; rw [hg _ hi]; ring
         _ = 0 := by
              have he : (∑ i ∈ S, (c i : Ω) * algebraMap E Ω (b i)) = 0 := hsum
              simp [he]
  have hpart : g j ∈ I := by
    have ha := BaseChange.part_mem_of_mem_map (b.coord j) hG
    simpa [G, BaseChange.part_smul_map, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, hj,
      Finset.sum_ite_eq] using ha
  have hval := Ideal.mem_map_of_mem (BaseChange.newCoeffs E) hpart
  rw [←hI] at hval
  change aeval x (BaseChange.newCoeffs E (g j)) = 0 at hval
  rw [BaseChange.newCoeffs, aeval_map_algebraMap, hg j hj] at hval
  exact Subtype.ext ((mul_eq_zero.mp hval).resolve_right hn)
private lemma independent_iff_monomial_linearIndependent {K L ι : Type*} [Field K] [Field L] [Algebra K L]
    (u : ι → L) : AlgebraicIndependent K u ↔
      LinearIndependent K (fun m : ι →₀ ℕ => m.prod fun j p => u j ^ p) := by
  constructor
  · intro h
    have hi := (MvPolynomial.basisMonomials ι K).linearIndependent.map' (aeval u).toLinearMap
      (LinearMap.ker_eq_bot.mpr (algebraicIndependent_iff_injective_aeval.mp h))
    simpa [coe_basisMonomials,Function.comp_def, aeval_monomial] using hi
  · intro h
    apply algebraicIndependent_iff.mpr; intro p hp
    have hs : ∑ i ∈ p.support, p.coeff i • (i.prod fun j e => u j ^ e) = 0 := by
      rw [← p.support_sum_monomial_coeff] at hp
      simpa only [map_sum, aeval_monomial, Algebra.smul_def] using hp
    have hz := linearIndependent_iff'.mp h _ _ hs
    exact MvPolynomial.ext_iff.mpr fun m => by
      by_cases hm : m ∈ p.support
      · simpa using hz m hm
      · simpa using MvPolynomial.notMem_support_iff.mp hm
theorem independent_over_disjoint {ι : Type*} (W : IntermediateField k Ω) (h : W.LinearDisjoint E)
    (u : ι → E) (hu : AlgebraicIndependent k u) :
    AlgebraicIndependent W (algebraMap E Ω ∘ u) := by
  rw [independent_iff_monomial_linearIndependent] at hu ⊢
  simpa only [Function.comp_def, map_finsuppProd, map_pow] using h.linearIndependent_right' hu
theorem independent_of_ker_eq_map {ι : Type*} (x : σ → Ω) (I : Ideal (MvPolynomial σ k))
    (hI : RingHom.ker (aeval (R:=E) x).toRingHom = I.map (BaseChange.newCoeffs E))
    (u : ι → E) (hu : AlgebraicIndependent k u) :
    AlgebraicIndependent (IntermediateField.adjoin k (range x)) (algebraMap E Ω ∘ u) :=
  independent_over_disjoint _ (linearlyDisjoint_of_ker_eq_map x I hI) u hu
def signedCayley {F : Type} [Field F] {d : ℕ} (t : Fin d) (sgn : F) (u : CayleyCenter.Edge d → F) :
    Matrix (Fin d) (Fin d) F := CayleyCenter.cayley u * Matrix.diagonal (fun i => if i = t then sgn else 1)
section Signed
variable {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] {d : ℕ}
theorem signedCayley_spec (t : Fin d) (sgn : F) (hs : sgn = 1 ∨ sgn = -1) (u : CayleyCenter.Edge d → F)
    (hu : AlgebraicIndependent K u) :
    (signedCayley t sgn u)ᵀ * signedCayley t sgn u = 1 ∧ (signedCayley t sgn u).det = sgn ∧
      CayleyTangent.NoSmallCenter K (signedCayley t sgn u) := by
  let w (i : Fin d) := if i = t then sgn else 1
  let S := Matrix.diagonal w
  have hS : Sᵀ * S = 1 := by
    ext i j; simp only [S, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    by_cases h : i=j
    · subst j; by_cases he : i=t <;> rcases hs with rfl|rfl <;> simp [w, he]
    · simp [h]
  have hdetS : S.det = sgn := by simp [S, Matrix.det_diagonal, w]
  obtain ⟨_,ho,hd⟩ := CayleyCenter.cayley_facts u hu
  change ((CayleyCenter.cayley u * S)ᵀ * (CayleyCenter.cayley u * S) = 1) ∧
    (CayleyCenter.cayley u * S).det = sgn ∧ CayleyTangent.NoSmallCenter K (CayleyCenter.cayley u * S)
  refine ⟨by rw [Matrix.transpose_mul, mul_assoc, ← mul_assoc (CayleyCenter.cayley u)ᵀ, ho, one_mul, hS],
    by rw [Matrix.det_mul,hd,hdetS,one_mul], ?_⟩
  intro W hW x y hxW hyW hx hy
  have hxS : S *ᵥ x ≠ 0 := by
    intro he; apply hx; have h := congrArg (fun v => Sᵀ *ᵥ v) he
    simpa [Matrix.mulVec_mulVec, hS] using h
  apply not_lt_of_ge (CayleyCenter.trdeg_of_cayley_collision u hu W _ y ?_ hyW hxS
    (by simpa [Matrix.mulVec_mulVec] using hy)) hW
  intro i
  have hsw (i : Fin d) : w i ∈ W := by by_cases he : i=t <;> rcases hs with rfl|rfl <;> simp [w, he]
  simpa [S, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, ite_mul] using W.mul_mem (hsw i) (hxW i)
omit [CharZero F] in
theorem map_signedCayley {L : Type} [Field L] (f : F →+* L) (t : Fin d) (sgn : F) (u : CayleyCenter.Edge d → F)
    (hu : AlgebraicIndependent K u) :
    f.mapMatrix (signedCayley t sgn u) = signedCayley t (f sgn) (f ∘ u) := by
  let A := 1 + CayleyCenter.skew u
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr (CayleyCenter.det_skew_add_ne_zero u hu)
  have hInv : f.mapMatrix A⁻¹ = (f.mapMatrix A)⁻¹ := by
    symm; apply Matrix.inv_eq_right_inv; rw [← map_mul, Matrix.mul_nonsing_inv A hunit, map_one]
  simp only [signedCayley, CayleyCenter.cayley, map_mul, map_sub, map_one, CayleyCenter.map_skew]
  have hInv' : f.mapMatrix (1 + CayleyCenter.skew u)⁻¹ = (1 + CayleyCenter.skew (f ∘ u))⁻¹ := by
    rw [hInv]; change (f.mapMatrix (1+CayleyCenter.skew u))⁻¹ = _; rw [map_add, map_one,CayleyCenter.map_skew]
  rw [hInv']; congr 1
  ext i j; by_cases h : i=j
  · subst j; by_cases he : i=t <;> simp [RingHom.mapMatrix_apply,he]
  · simp [RingHom.mapMatrix_apply,h]
end Signed
section Mixed
variable {K F L σ : Type} [Field K] [Field F] [Field L] [CharZero L] [Algebra K F]
  [Algebra F L] [Algebra K L] [IsScalarTower K F L] {d : ℕ}
theorem signedCayley_spec_of_ker_eq_map (x : σ → L) (I : Ideal (MvPolynomial σ K))
    (hx : RingHom.ker (aeval (R:=F) x).toRingHom = I.map (BaseChange.newCoeffs F))
    (t : Fin d) (sgn : F) (hs : sgn = 1 ∨ sgn = -1) (u : CayleyCenter.Edge d → F) (hu : AlgebraicIndependent K u) :
    let U := (algebraMap F L).mapMatrix (signedCayley t sgn u)
    Uᵀ * U = 1 ∧ U.det = algebraMap F L sgn ∧ CayleyTangent.NoSmallCenter (IntermediateField.adjoin K (range x)) U := by
  dsimp only
  rw [map_signedCayley _ _ _ _ hu]
  apply signedCayley_spec _ _ _ _ (independent_of_ker_eq_map x I hx u hu)
  rcases hs with rfl|rfl <;> simp
end Mixed
end Erdos1083.MixedFrameField
end
end File_MixedFrameField

section File_CayleyRows
/-  # The Cayley difference projection as a finite projection on a small constant locus -/
open Module MvPolynomial Matrix Algebra Set
open scoped Matrix
noncomputable section
namespace Erdos1083.CayleyRows
variable {d : ℕ}
def rows {F : Type*} [Ring F] (U : Matrix (Fin d) (Fin d) F) (i : Fin d) : Fin d ⊕ Fin d → F :=
  Sum.elim (fun j => if i = j then 1 else 0) (fun j => -U i j)
@[simp] theorem sum_rows {F B : Type*} [CommRing F] [AddCommGroup B] [Module F B]
    (U : Matrix (Fin d) (Fin d) F) (z : Fin d ⊕ Fin d → B) (j : Fin d) :
    ∑ i, rows U j i • z i = z (.inl j) - ∑ i, U j i • z (.inr i) := by
  simp [rows, Fintype.sum_sum_type, ite_smul, sub_eq_add_neg]
variable {K F Ω A : Type} [Field K] [Field F] [Algebra K F] [Field Ω] [Algebra K Ω]
  [Algebra F Ω] [IsScalarTower K F Ω] [CommRing A] [IsDomain A] [Algebra K A]
omit [Algebra K F] [IsScalarTower K F Ω] [IsDomain A] in
theorem avoid_trdeg (U : Matrix (Fin d) (Fin d) F)
    (hU : CayleyTangent.NoSmallCenter K ((algebraMap F Ω).mapMatrix U))
    (hdim : trdeg K A < (d : Cardinal)) (w : Fin d ⊕ Fin d → Ω) (hw : ∃ i, w i = 1)
    (hz : ∀ j, (∑ i, rows U j i • w i) = 0) :
    ¬ (trdeg K (IntermediateField.adjoin K (range w)) + 1 ≤ trdeg K A) := by
  intro hle
  let W := IntermediateField.adjoin K (range w)
  have hlt : trdeg K W + 1 < (d : Cardinal) := hle.trans_lt hdim
  have hh : trdeg K W < ((d - 1 : ℕ) : Cardinal) := by
    obtain ⟨r,hr⟩ := Cardinal.lt_aleph0.mp ((le_self_add.trans_lt hlt).trans Cardinal.natCast_lt_aleph0)
    rw [hr] at hlt ⊢; norm_cast at hlt ⊢; omega
  let a i := w (.inr i); let b i := w (.inl i)
  have heq : (algebraMap F Ω).mapMatrix U *ᵥ a = b := by
    funext j
    symm; have h := sub_eq_zero.mp ((sum_rows U w j).symm.trans (hz j))
    simpa [a,b,Matrix.mulVec, dotProduct, Algebra.smul_def] using h
  have ha : a ≠ 0 := by
    intro h
    have hb : b = 0 := by simpa [h] using heq.symm
    obtain ⟨i,hi⟩ := hw
    cases i with
    | inl i => exact one_ne_zero (hi.symm.trans (congrFun hb i))
    | inr i => exact one_ne_zero (hi.symm.trans (congrFun h i))
  exact hU W hh a b (fun i => IntermediateField.subset_adjoin K (range w) (Set.mem_range_self (Sum.inr i)))
    (fun i => IntermediateField.subset_adjoin K (range w) (Set.mem_range_self (Sum.inl i))) ha heq
omit [IsDomain A] in
theorem signed_avoid_trdeg [CharZero Ω] (hdim : trdeg K A < (d : Cardinal))
    (u : CayleyCenter.Edge d → F) (hu : AlgebraicIndependent K u) (t : Fin d)
    (sgn : F) (hs : sgn = 1 ∨ sgn = -1) (w : Fin d ⊕ Fin d → Ω) (hw : ∃ i, w i = 1)
    (hz : ∀ j, (∑ i, rows (MixedFrameField.signedCayley t sgn u) j i • w i) = 0) :
    ¬ (trdeg K (IntermediateField.adjoin K (range w)) + 1 ≤ trdeg K A) := by
  apply avoid_trdeg _ _ hdim w hw hz
  rw [MixedFrameField.map_signedCayley _ _ _ _ hu]
  have hi : AlgebraicIndependent K (algebraMap F Ω ∘ u) := hu.map' (f:=IsScalarTower.toAlgHom K F Ω) (algebraMap F Ω).injective
  apply (MixedFrameField.signedCayley_spec _ _ _ _ hi).2.2
  rcases hs with rfl|rfl <;> simp
end Erdos1083.CayleyRows
end
end File_CayleyRows

section File_ProjectionCone
/-  # Affine cones and dimension at infinity -/
namespace Erdos1083.ProjectionCone
open scoped BigOperators
open MvPolynomial
universe u v
section Cone
variable {K A Ω σ : Type*} [Field K] [CommRing A] [Algebra K A] [Field Ω] [Algebra K Ω]
noncomputable def coneMap (K : Type*) [CommRing K] [Algebra K A] (x : σ → A) :
    MvPolynomial σ K →ₐ[K] Polynomial A :=
  aeval (fun i ↦ Polynomial.C (x i) * Polynomial.X)
@[simp] theorem coneMap_X (x : σ → A) (i : σ) :
    coneMap K x (X i) = Polynomial.C (x i) * Polynomial.X := by simp [coneMap]
variable [Fintype σ]
private lemma coneMap_monomial (x : σ → A) (m : σ →₀ ℕ) (c : K) :
    coneMap K x (monomial m c) =
    Polynomial.C (aeval x (monomial m c)) * Polynomial.X ^ m.degree := by
  simp only [coneMap, aeval_monomial]
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum,
    map_mul, map_prod, map_pow, Polynomial.algebraMap_apply, ← mul_assoc]
theorem coeff_coneMap (x : σ → A) (f : MvPolynomial σ K) (n : ℕ) :
    (coneMap K x f).coeff n = aeval x (homogeneousComponent n f) := by
  classical
  rw [homogeneousComponent_apply, map_sum, Finset.sum_filter]
  conv_lhs => rw [← f.support_sum_monomial_coeff, map_sum, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl; intro m _
  rw [coneMap_monomial, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs <;> first | rfl | omega
theorem homogeneousComponent_mem_ker {x : σ → A} {f : MvPolynomial σ K}
    (hf : coneMap K x f = 0) (n : ℕ) : coneMap K x (homogeneousComponent n f) = 0 := by
  ext m
  rw [coeff_coneMap, homogeneousComponent_of_mem (homogeneousComponent_mem n f)]
  split_ifs with h
  · subst m; rw [← coeff_coneMap, hf, Polynomial.coeff_zero]
  · simp
theorem ker_coneMap_le {x : σ → A} {w : σ → Ω}
    (hw : w ∈ zeroLocus Ω (RingHom.ker (coneMap K x).toRingHom)) :
    RingHom.ker (coneMap K x).toRingHom ≤ RingHom.ker (coneMap K w).toRingHom := by
  intro f hf
  change coneMap K w f = 0
  ext n
  rw [coeff_coneMap, Polynomial.coeff_zero]
  exact hw _ (homogeneousComponent_mem_ker hf n)
def IsAtInfinity (x : σ → A) (w : σ → Ω) : Prop :=
  (fun i : Option σ ↦ i.elim 0 w) ∈
    zeroLocus Ω (RingHom.ker (coneMap K (fun i : Option σ ↦ i.elim 1 x)).toRingHom)
end Cone
section TransDegree
variable {K : Type u} {A B : Type v} [Field K] [CommRing A] [IsDomain A] [Algebra K A]
  [CommRing B] [IsDomain B] [Algebra K B]
theorem trdeg_add_one_le_of_surjective (f : A →ₐ[K] B) (hf : Function.Surjective f)
    {t : A} (ht : t ≠ 0) (hft : f t = 0) :
    Algebra.trdeg K B + 1 ≤ Algebra.trdeg K A := by
  classical
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K B
  choose y hy using fun z : s ↦ hf z.val
  have hind : AlgebraicIndependent K (f ∘ y) := by simpa only [Function.comp_def, hy] using hs.1
  let U := Algebra.adjoin K (Set.range y)
  have hU : ∀ r : U, f r = 0 → r = 0 := by
    intro r hr
    obtain ⟨p, hp⟩ : ∃ p : MvPolynomial s K, aeval y p = r.val := by
      exact (show U ≤ (aeval (R := K) y).range from (Algebra.adjoin_range_eq_range_aeval _ _).le) r.property
    have h0 := hind.eq_zero_of_aeval_eq_zero p <| by
      change (aeval (fun i ↦ f (y i))) p = 0
      rw [← MvPolynomial.comp_aeval y f, AlgHom.comp_apply, hp, hr]
    apply Subtype.ext
    simpa [h0] using hp.symm
  have htr : Transcendental U t := by
    intro h
    obtain ⟨r, hr, a, ha⟩ := h.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero ht)
    apply hr; apply hU
    change f (algebraMap U A r) = 0
    rw [ha, map_mul, hft, zero_mul]
  have hi := ((AlgebraicIndependent.of_comp f hind).option_iff_transcendental t).mpr htr
  rw [← hs.cardinalMk_eq_trdeg, ← Cardinal.mk_option]
  exact hi.cardinalMk_le_trdeg
theorem trdeg_range_add_one_le {R : Type*} [CommRing R] [Algebra K R]
    (f : R →ₐ[K] A) (g : R →ₐ[K] B) (h : RingHom.ker f.toRingHom ≤ RingHom.ker g.toRingHom)
    {r : R} (hr : f r ≠ 0) (hs : g r = 0) :
    Algebra.trdeg K g.range + 1 ≤ Algebra.trdeg K f.range := by
  have h' : RingHom.ker f.rangeRestrict.toRingHom ≤ RingHom.ker g.rangeRestrict.toRingHom := by
    intro p hp; apply RingHom.mem_ker.mpr; apply Subtype.ext; apply (h ?_ : g p = 0)
    exact congrArg Subtype.val hp
  apply trdeg_add_one_le_of_surjective (f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective
    g.rangeRestrict h') (AlgHom.liftOfSurjective_surjective _ _ _ _ g.rangeRestrict_surjective)
    (t := f.rangeRestrict r) (fun hn ↦ hr (congrArg Subtype.val hn))
  rw [AlgHom.liftOfSurjective_apply]
  exact Subtype.ext hs
end TransDegree
section InfinityDegree
variable {K : Type u} {A Ω : Type v} {σ : Type*} [Field K] [CommRing A] [IsDomain A] [Algebra K A]
  [Field Ω] [Algebra K Ω] [Fintype σ]
open scoped IntermediateField.algebraAdjoinAdjoin
theorem atInfinity_trdeg_add_one_le {x : σ → A} {w : σ → Ω} (hw : IsAtInfinity (K:=K) x w)
    {i : σ} (hi : w i = 1) :
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range w)) + 1 ≤ Algebra.trdeg K A := by
  let a := fun i : Option σ ↦ i.elim (1 : A) x
  let b := fun i : Option σ ↦ i.elim (0 : Ω) w
  let f := coneMap K a
  let g := coneMap K b
  let h := aeval (R := K) b
  have h₁ : Algebra.trdeg K g.range + 1 ≤ Algebra.trdeg K f.range :=
    trdeg_range_add_one_le f g (ker_coneMap_le hw) (r := X none)
      (by simp [f, a]) (by simp [g, b])
  have hem : (Polynomial.aevalTower (AlgHom.id K Ω) (1 : Ω)).comp g = h := by
    ext j; simp [g, h, coneMap_X]
  have h₂ : Algebra.trdeg K h.range + 1 ≤ Algebra.trdeg K g.range :=
    trdeg_range_add_one_le g h (fun p hp ↦ by
      change h p = 0; rw [← hem, AlgHom.comp_apply, show g p = 0 from hp, map_zero])
      (r := X (some i) - 1) (by simpa [g, b, hi] using Polynomial.X_sub_C_ne_zero (1 : Ω))
      (by simp [h, b, hi])
  have h₃ : Algebra.trdeg K f.range ≤ Algebra.trdeg K A + 1 := by
    rw [← Polynomial.trdeg_of_isDomain (R := A), trdeg_add_eq]
    exact trdeg_le_of_injective f.range.val Subtype.val_injective
  have hr : Set.range b = insert 0 (Set.range w) := by
    ext z; constructor
    · rintro ⟨j, rfl⟩; cases j with
      | none => exact Set.mem_insert 0 _
      | some j => exact Set.mem_insert_of_mem _ ⟨j,rfl⟩
    · rintro (rfl|⟨j, rfl⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some j, rfl⟩
  have had : Algebra.adjoin K (Set.range w) = h.range := by
    rw [← Algebra.adjoin_insert_zero K, ← hr, Algebra.adjoin_range_eq_range_aeval]
  have hm := trdeg_add_eq K (Algebra.adjoin K (Set.range w))
    (A := IntermediateField.adjoin K (Set.range w))
  rw [show Algebra.trdeg (Algebra.adjoin K (Set.range w))
    (IntermediateField.adjoin K (Set.range w)) = 0 from trdeg_eq_zero, add_zero] at hm
  rw [← hm, had]
  exact Cardinal.add_one_le_add_one_iff.mp ((add_le_add_left h₂ 1).trans (h₁.trans h₃))
end InfinityDegree
end Erdos1083.ProjectionCone
end File_ProjectionCone

section File_FiniteProjection
/-  # Finite projection from a center avoiding infinity -/
namespace Erdos1083.ProjectionCone
open scoped BigOperators
open MvPolynomial
section PowerReduction
variable {R E σ : Type*} [CommRing R] [CommRing E] [Algebra R E] [Fintype σ]
theorem fg_adjoin_of_power_reductions (z : σ → E) (d : σ → ℕ)
    (red : ∀ i, ∃ q : MvPolynomial σ R, q.totalDegree < d i ∧ aeval z q = z i ^ d i) :
    (Algebra.adjoin R (Set.range z)).toSubmodule.FG := by
  classical
  let mon (e : σ → ℕ) := ∏ i, z i ^ e i
  let G (a : (i : σ) → Fin (d i)) := mon (fun i ↦ a i)
  let M := Submodule.span R (Set.range G)
  have hmon (e : σ → ℕ) : mon e ∈ M := by
    generalize he : ∑ i, e i = n
    induction n using Nat.strong_induction_on generalizing e with
    | h n ih =>
      by_cases h : ∀ i, e i < d i
      · exact Submodule.subset_span ⟨fun i ↦ ⟨e i, h i⟩, rfl⟩
      push Not at h
      obtain ⟨i, hi⟩ := h
      let δ := fun j ↦ if i = j then d i else 0
      let e' := fun j ↦ e j - δ j
      have hd j : δ j ≤ e j := by
        by_cases h : i=j
        · subst j; simpa [δ] using hi
        · simp [δ, h]
      have ha j : e' j + δ j = e j := Nat.sub_add_cancel (hd j)
      have hds : ∑ j, δ j = d i := by simp [δ]
      have htot : (∑ j, e' j) + d i = n := by
        rw [← hds, ← Finset.sum_add_distrib]; simpa only [ha] using he
      have hδ : mon δ = z i ^ d i := by
        simp only [mon, δ]; simp
      have hm : mon e = mon δ * mon e' := by
        rw [mul_comm]; change _ = (∏ j, z j ^ e' j) * ∏ j, z j ^ δ j
        rw [← Finset.prod_mul_distrib]; apply Finset.prod_congr rfl
        intro j _; rw [← pow_add, ha]
      obtain ⟨q, hdeg, hq⟩ := red i
      rw [hm, hδ, ← hq, aeval_def, eval₂_eq', Finset.sum_mul]
      apply M.sum_mem; intro m hm'
      have hmd : m.degree < d i := (le_totalDegree hm').trans_lt hdeg
      have hlow : mon (fun j ↦ m j + e' j) ∈ M := by
        apply ih _ _ _ rfl
        rw [Finset.sum_add_distrib, ← Finsupp.degree_eq_sum]; omega
      simpa only [mon, pow_add, Finset.prod_mul_distrib, Algebra.smul_def, mul_assoc] using
        (M.smul_mem (q.coeff m) hlow)
  have hM : (Algebra.adjoin R (Set.range z)).toSubmodule = M := by
    apply le_antisymm
    · intro b hb
      obtain ⟨p, rfl⟩ : ∃ p : MvPolynomial σ R, aeval z p = b :=
        (Algebra.adjoin_range_eq_range_aeval R z).le hb
      rw [aeval_def, eval₂_eq']; apply M.sum_mem; intro m _
      simpa [Algebra.smul_def,mon] using M.smul_mem (p.coeff m) (hmon m)
    · apply Submodule.span_le.mpr; rintro _ ⟨a, rfl⟩
      change (∏ i, z i ^ (a i : ℕ)) ∈ Algebra.adjoin R (Set.range z)
      apply Subalgebra.prod_mem; intro i _
      exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_range_self i)) _
  rw [hM]
  exact Submodule.fg_span (Set.finite_range G)
end PowerReduction
section FiniteProjection
variable {K A B Ω σ τ : Type*} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Fintype σ] [Fintype τ]
noncomputable def lin (c : σ → K) : MvPolynomial σ K := ∑ i, C (c i) * X i
@[simp] lemma aeval_lin (z : σ → B) (c : σ → K) : aeval z (lin c) = ∑ i, c i • z i := by
  simp [lin, Algebra.smul_def]
@[simp] lemma coneMap_lin (z : σ → B) (c : σ → K) :
    coneMap K z (lin c) = Polynomial.C (∑ i, c i • z i) * Polynomial.X := by
  simp [coneMap,lin,Algebra.smul_def, Finset.sum_mul, Polynomial.algebraMap_apply, mul_assoc]
omit [Fintype σ] in
theorem ker_coneMap_le_scaled (x : σ → A) (φ : A →ₐ[K] B) (u : B) :
    RingHom.ker (coneMap K x).toRingHom ≤
      RingHom.ker (coneMap K fun i ↦ u * φ (x i)).toRingHom := by
  let F := Polynomial.aevalTower (Polynomial.CAlgHom.comp φ) (Polynomial.C u * Polynomial.X)
  have he : F.comp (coneMap K x) = coneMap K (fun i ↦ u * φ (x i)) := by
    ext i
    rw [AlgHom.comp_apply, coneMap_X, coneMap_X, map_mul]
    simp only [F, Polynomial.aevalTower_C, Polynomial.aevalTower_X, AlgHom.comp_apply,
      Polynomial.CAlgHom_apply, map_mul]
    ac_rfl
  intro p hp
  change coneMap K (fun i ↦ u * φ (x i)) p = 0
  rw [← he, AlgHom.comp_apply, show coneMap K x p = 0 from hp, map_zero]
theorem fg_of_no_center (x : σ → A) (c : τ → σ → K) (Ω : Type*) [Field Ω]
    [Algebra K Ω] [IsAlgClosed Ω]
    (hnc : ∀ w : σ → Ω, w ∈ zeroLocus Ω (RingHom.ker (coneMap K x).toRingHom) →
      (∀ j, (∑ i, c j i • w i) = 0) → w = 0)
    (z : σ → B) (hz : RingHom.ker (coneMap K x).toRingHom ≤ RingHom.ker (coneMap K z).toRingHom)
    (S : Subalgebra K B) (hs : ∀ j, (∑ i, c j i • z i) ∈ S) :
    (Algebra.adjoin S (Set.range z)).toSubmodule.FG := by
  classical
  let I := RingHom.ker (coneMap K x).toRingHom
  let L := Ideal.span (Set.range fun j ↦ lin (c j))
  let J := I ⊔ L
  have hrad (i : σ) : X i ∈ J.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := Ω)]
    intro w hw
    have h : w = 0 := hnc w (zeroLocus_anti_mono (show I ≤ J from le_sup_left) hw) fun j ↦ by
      simpa only [aeval_lin] using hw (lin (c j))
        ((show L ≤ J from le_sup_right) (Ideal.subset_span (Set.mem_range_self j)))
    simp [h]
  choose m hm using fun i ↦ Ideal.mem_radical_iff.mp (hrad i)
  apply fg_adjoin_of_power_reductions z (fun i ↦ m i + 1)
  intro i
  have hp : (X i)^(m i + 1) ∈ J := by rw [pow_succ']; exact J.mul_mem_left _ (hm i)
  obtain ⟨f, hf, g, hg, he⟩ := Submodule.mem_sup.mp hp
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun (MvPolynomial σ K)).mp hg
  let s (j : τ) : S := ⟨∑ k, c j k • z k, hs j⟩
  let P (j : τ) := MvPolynomial.map (algebraMap K S) (homogeneousComponent (m i) (a j))
  refine ⟨∑ j, C (s j) * P j, Nat.lt_succ_of_le (totalDegree_finsetSum_le fun j _ ↦ ?_), ?_⟩
  · apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, zero_add]
    exact ((homogeneousComponent_isHomogeneous (m i) (a j)).map _).totalDegree_le
  · have hlin : ∀ j, coneMap K z (a j * lin (c j)) =
        (Polynomial.C (∑ l, c j l • z l) * coneMap K z (a j)) * Polynomial.X := fun j ↦ by
      rw [map_mul, coneMap_lin]; ac_rfl
    have hP j : aeval z (P j) = aeval z (homogeneousComponent (m i) (a j)) := by
      simp only [P, aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq K S B]
    have he' : (coneMap K z) (f + ∑ j, a j * lin (c j)) = coneMap K z (X i ^ (m i+1)) :=
      congrArg _ (by simpa only [smul_eq_mul, ← ha] using he)
    have h0 : coneMap K z f = 0 := hz hf
    have hxp : coneMap K z (X i ^ (m i + 1)) =
          Polynomial.C (z i ^ (m i+1)) * Polynomial.X ^ (m i+1) := by
      rw [map_pow, coneMap_X, mul_pow, map_pow]
    rw [map_add, h0, zero_add, map_sum, hxp] at he'
    simp only [hlin] at he'
    have hh := congrArg (fun p : Polynomial B ↦ p.coeff (m i + 1)) he'
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_mul_X, Polynomial.coeff_C_mul,
      coeff_coneMap, Polynomial.coeff_X_pow, if_true, mul_one] at hh
    simp only [map_sum, map_mul, aeval_C, hP]
    exact hh
theorem scaled_integral_of_no_infinite_center (x : σ → A) (c : τ → σ → K) (Ω : Type*) [Field Ω]
    [Algebra K Ω] [IsAlgClosed Ω]
    (hnc : ∀ w : σ → Ω, IsAtInfinity (K:=K) x w →
      (∀ j, (∑ i, c j i • w i) = 0) → w = 0)
    (φ : A →ₐ[K] B) (u : B) (S : Subalgebra K B) (hu : u ∈ S)
    (hs : ∀ j, u * (∑ i, c j i • φ (x i)) ∈ S) (i : σ) : IsIntegral S (u * φ (x i)) := by
  classical
  let cc (j : Option τ) (l : Option σ) : K :=
    j.elim (l.elim 1 (fun _ ↦ 0)) (fun j ↦ l.elim 0 (c j))
  let x' := fun l : Option σ ↦ l.elim (1:A) x
  let z := fun l : Option σ ↦ u * φ (x' l)
  have hnull : ∀ w : Option σ → Ω, w ∈ zeroLocus Ω (RingHom.ker (coneMap K x').toRingHom) →
      (∀ j, (∑ k, cc j k • w k) = 0) → w = 0 := by
    intro w hw hj
    have h0 : w none = 0 := by simpa [cc, Fintype.sum_option] using hj none
    let v := fun l : σ ↦ w (some l)
    have he : w = fun o : Option σ ↦ o.elim 0 v := by
      funext o; cases o with
      | none => exact h0
      | some _ => rfl
    have hinfty : IsAtInfinity (K:=K) x v := by
      change (fun o : Option σ ↦ o.elim 0 v) ∈ _
      rw [← he]; exact hw
    have hv := hnc v hinfty (fun j ↦ by simpa [cc, Fintype.sum_option, v] using hj (some j))
    ext o; cases o with
    | none => exact h0
    | some j => exact congrFun hv j
  have hmem : ∀ j, (∑ k, cc j k • z k) ∈ S := by
    intro j; cases j with
    | none => simpa [cc,z,x', Fintype.sum_option] using hu
    | some j =>
      simpa [cc,z,x', Fintype.sum_option, Finset.mul_sum, Algebra.smul_def, mul_left_comm] using hs j
  have hfg := fg_of_no_center x' cc Ω hnull z (ker_coneMap_le_scaled x' φ u) S hmem
  exact IsIntegral.of_mem_of_fg _ hfg _ (Algebra.subset_adjoin (Set.mem_range_self (some i)))
omit [Fintype τ] [IsAlgClosed Ω] in
theorem IsAtInfinity.scale {x : σ → A} {w : σ → Ω} (hw : IsAtInfinity (K:=K) x w) (r : Ω) :
    IsAtInfinity (K:=K) x (fun i ↦ r * w i) := by
  let a := fun l : Option σ ↦ l.elim (1 : A) x
  let b := fun l : Option σ ↦ l.elim (0 : Ω) w
  let b' := fun l : Option σ ↦ l.elim (0 : Ω) (fun i ↦ r * w i)
  have he : b' = fun l ↦ r * AlgHom.id K Ω (b l) := by funext l; cases l <;> simp [b', b]
  have hker : RingHom.ker (coneMap K a).toRingHom ≤ RingHom.ker (coneMap K b').toRingHom := by
    rw [he]; exact (ker_coneMap_le hw).trans (ker_coneMap_le_scaled b (AlgHom.id K Ω) r)
  have hev : (Polynomial.aevalTower (AlgHom.id K Ω) (1:Ω)).comp (coneMap K b') = aeval b' := by
    ext l; simp
  intro p hp
  change aeval b' p = 0
  rw [← hev, AlgHom.comp_apply, show coneMap K b' p = 0 from hker hp, map_zero]
end FiniteProjection
section BaseChange
variable {K F A A' Ω σ : Type*} [Field K] [Field F] [Algebra K F]
  [CommRing A] [Algebra K A] [CommRing A'] [Algebra K A'] [Algebra F A'] [IsScalarTower K F A']
  [Field Ω] [Algebra K Ω] [Algebra F Ω] [IsScalarTower K F Ω]
theorem IsAtInfinity.restrictScalars (φ : A →ₐ[K] A') {x : σ → A} {w : σ → Ω}
    (hw : IsAtInfinity (K:=F) (fun i ↦ φ (x i)) w) : IsAtInfinity (K:=K) x w := by
  let a := fun i : Option σ ↦ i.elim (1:A) x
  let a' := fun i : Option σ ↦ i.elim (1:A') (fun j ↦ φ (x j))
  let b := fun i : Option σ ↦ i.elim (0:Ω) w
  let M := MvPolynomial.mapAlgHom (σ := Option σ) (Algebra.ofId K F)
  have he : (Polynomial.mapAlgHom φ).comp (coneMap K a) =
      ((coneMap F a').restrictScalars K).comp M := by
    ext j; cases j <;>
      simp [M, a, a', Polynomial.mapAlgHom]
  intro p hp
  have h0 : coneMap K a p = 0 := hp
  have h1 : coneMap F a' (M p) = 0 := by
    change (((coneMap F a').restrictScalars K).comp M) p = 0
    rw [← he, AlgHom.comp_apply, h0, map_zero]
  have hh : aeval b (M p) = 0 := hw _ h1
  change (MvPolynomial.map (algebraMap K F) p).eval₂ (algebraMap F Ω) b = 0 at hh
  rw [eval₂_map, ← IsScalarTower.algebraMap_eq K F Ω] at hh
  exact hh
end BaseChange
section LowRank
universe v
variable {K F : Type*} {A Ω : Type v} {A' B σ τ : Type*}
  [Field K] [Field F] [Algebra K F] [CommRing A] [IsDomain A] [Algebra K A]
  [CommRing A'] [Algebra K A'] [Algebra F A'] [IsScalarTower K F A']
  [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra F Ω] [IsScalarTower K F Ω]
  [CommRing B] [Algebra F B] [Fintype σ] [Fintype τ]
theorem scaled_integral_of_center_trdeg (x : σ → A) (c : τ → σ → F)
    (avoid : ∀ w : σ → Ω, (∃ i, w i = 1) → (∀ j, (∑ i, c j i • w i) = 0) →
      ¬ (Algebra.trdeg K (IntermediateField.adjoin K (Set.range w)) + 1 ≤ Algebra.trdeg K A))
    (φ : A →ₐ[K] A') (ψ : A' →ₐ[F] B) (u : B) (S : Subalgebra F B) (hu : u ∈ S)
    (hs : ∀ j, u * (∑ i, c j i • ψ (φ (x i))) ∈ S) (i : σ) :
    IsIntegral S (u * ψ (φ (x i))) := by
  apply scaled_integral_of_no_infinite_center (fun i ↦ φ (x i)) c Ω _ ψ u S hu hs i
  intro w hw hc
  by_contra h
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by contrapose! h; ext j; exact h j
  let r := (w j)⁻¹
  let w' := fun i ↦ r * w i
  have h1 : w' j = 1 := inv_mul_cancel₀ hj
  apply avoid w' ⟨j,h1⟩ _ (atInfinity_trdeg_add_one_le ((hw.scale r).restrictScalars φ) h1)
  intro l; have hh := congrArg (fun z ↦ r * z) (hc l)
  simpa only [Finset.mul_sum, Algebra.smul_def, w', mul_zero, mul_left_comm] using hh
end LowRank
end Erdos1083.ProjectionCone
end File_FiniteProjection

section File_LightProjection
/-  # Compression of a prescribed finite projection to a basis of light linear parameters -/
namespace Erdos1083.LightProjection
open scoped BigOperators
open MvPolynomial LinearNormalization NormField
variable {F L : Type*} [Field F] [Field L] [Algebra F L]
structure Parameters {σ ι : Type*} (x : σ → L) (b : ι → L) : Prop where
  basis : IsTranscendenceBasis F b
  finite : FiniteDimensional (base F b) L
  scaled : ∀ (u : L) i, IsIntegral (scaledAdjoin (K:=F) u b) (u * x i)
variable {σ : Type*} {d r : ℕ}
theorem exists_light_projection [Infinite F] [Finite σ] (x : σ → L) (vis : Fin d → L)
    (hx : base F x = ⊤)
    (hproj : ∀ (u : L) (S : Subalgebra F L), u ∈ S → (∀ j, u * vis j ∈ S) →
      ∀ i, IsIntegral S (u * x i)) :
    ∃ r ≤ d, ∃ c : Fin r → Fin d → F, Parameters (F:=F) x (linParam c vis) := by
  classical
  obtain ⟨r, hr, c, hli, hscale⟩ := exists_scaled_normalization (K:=F) vis
  let b := linParam c vis
  have hscaled (u : L) (i : σ) : IsIntegral (scaledAdjoin (K:=F) u b) (u * x i) := by
    let S := scaledAdjoin (K:=F) u b
    let T := integralClosure S L
    have hu : u ∈ S := Algebra.subset_adjoin (Set.mem_insert u _)
    have hU : u ∈ T.restrictScalars F := isIntegral_algebraMap (x := (⟨u,hu⟩ : S))
    have hV (j) : u * vis j ∈ T.restrictScalars F := hscale (AlgHom.id F L) u j
    have ht : IsIntegral (integralClosure S L) (u * x i) := hproj u _ hU hV i
    exact isIntegral_trans (R:=S) (A:=integralClosure S L) _ ht
  let B := base F b
  have hfin : FiniteDimensional B L := by
    apply finiteDimensional_of_generators F x hx
    let S := scaledAdjoin (K:=F) (1 : L) b
    have hSB : S ≤ B.toSubalgebra := by
      apply Algebra.adjoin_le
      rintro _ (rfl | ⟨j, rfl⟩)
      · exact one_mem _
      · change 1 * b j ∈ base F b
        rw [one_mul]
        exact IntermediateField.subset_adjoin F _ (Set.mem_range_self j)
    intro i
    have hi : IsIntegral S (x i) := by simpa only [one_mul] using hscaled 1 i
    exact hi.map_of_comp_eq (T:=B) (Subalgebra.inclusion hSB) (RingHom.id _) rfl
  exact ⟨r, hr, c, transcendenceBasis F b hli, hfin, hscaled⟩
noncomputable def light {τ : Type*} (c : Fin r → Fin d → F) (j : Fin r) :
    MvPolynomial (Fin d ⊕ τ) F := ∑ i, C (c j i) * X (.inl i)
@[simp] lemma aeval_light {τ : Type*} (x : Fin d ⊕ τ → L) (c : Fin r → Fin d → F) (j : Fin r) :
    aeval x (light c j) = linParam c (x ∘ .inl) j := by simp [light, linParam, Algebra.smul_def]
lemma totalDegree_light_lift {τ μ : Type*} (iLight : Fin d → μ)
    (κ : MvPolynomial (Fin d ⊕ τ) F →ₐ[F] MvPolynomial μ F)
    (hk : ∀ j, κ (X (.inl j)) = X (iLight j)) (c : Fin r → Fin d → F) (j : Fin r) :
    (κ (light c j)).totalDegree ≤ 1 := by
  rw [light, map_sum]
  apply totalDegree_finsetSum_le
  intro i _
  rw [map_mul, hk, algHom_C]
  exact (totalDegree_mul _ _).trans (by simp)
section Chart
variable {τ : Type*} [Fintype τ]
noncomputable def intrinsic {B : Type*} [CommRing B] [Algebra F B]
    (M : Fin d → τ → F) (c : τ → F) (x : Fin d ⊕ τ → B) : Fin d ⊕ τ → B :=
  Sum.elim (fun j ↦ x (.inl j) + ∑ i, M j i • (x (.inr i) + algebraMap F B (c i)))
    (fun i ↦ x (.inr i) + algebraMap F B (c i))
noncomputable def shear (M : Fin d → τ → F) (c : τ → F) :
    MvPolynomial (Fin d ⊕ τ) F →ₐ[F] MvPolynomial (Fin d ⊕ τ) F := aeval (intrinsic M c X)
lemma eval_shear (M : Fin d → τ → F) (c : τ → F) (x : Fin d ⊕ τ → L)
    (p : MvPolynomial (Fin d ⊕ τ) F) : aeval x (shear M c p) = aeval (intrinsic M c x) p := by
  have he : (aeval x : MvPolynomial (Fin d ⊕ τ) F →ₐ[F] L).comp (shear M c) =
      aeval (intrinsic M c x) := by
    rw [shear, comp_aeval]
    congr 1
    funext j
    cases j <;> simp [intrinsic]
  exact DFunLike.congr_fun he p
noncomputable def rows (M : Fin d → τ → F) (j : Fin d) : Fin d ⊕ τ → F :=
  Sum.elim (fun k ↦ if k = j then 1 else 0) (fun i ↦ - M j i)
lemma apply_rows (M : Fin d → τ → F) (x : Fin d ⊕ τ → L) (j : Fin d) :
    ∑ i, rows M j i • x i = x (.inl j) - ∑ i, M j i • x (.inr i) := by
  simp only [Fintype.sum_sum_type, rows, Sum.elim_inl, Sum.elim_inr,
    ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]
lemma apply_rows_intrinsic (M : Fin d → τ → F) (c : τ → F) (x : Fin d ⊕ τ → L) (j : Fin d) :
    ∑ i, rows M j i • intrinsic M c x i = x (.inl j) := by
  rw [apply_rows]; simp [intrinsic]
end Chart
section FixedLocus
universe v
variable {k F Ω τ : Type v} [Field k] [Field F] [Infinite F] [Algebra k F]
  [Field Ω] [Algebra k Ω] [Algebra F Ω] [IsScalarTower k F Ω] [IsAlgClosed Ω] [Fintype τ]
theorem exists_chart_parameters_of_eval {L : Type*} [Field L] [Algebra F L] [Algebra k L]
    [IsScalarTower k F L] (M : Fin d → τ → F) (c : τ → F)
    (J : Ideal (MvPolynomial (Fin d ⊕ τ) k)) [J.IsPrime]
    (x : Fin d ⊕ τ → L) (hx : base F x = ⊤)
    (hker : ∀ f ∈ J, aeval (intrinsic M c x) f = 0)
    (avoid : ∀ w : Fin d ⊕ τ → Ω, (∃ i, w i = 1) →
      (∀ j, w (.inl j) = ∑ i, M j i • w (.inr i)) →
      ¬ (Algebra.trdeg k (IntermediateField.adjoin k (Set.range w)) + 1 ≤
        Algebra.trdeg k (MvPolynomial (Fin d ⊕ τ) k ⧸ J))) :
    ∃ r ≤ d, ∃ b : Fin r → Fin d → F,
      Parameters (F:=F) x (fun j ↦ aeval x (light b j)) := by
  let q := quotCoord k J
  let z := intrinsic M c x
  let φ := Ideal.Quotient.liftₐ J (aeval z) hker
  have hφ (i) : φ (q i) = z i := by
    change aeval z (X i : MvPolynomial _ k) = _
    exact aeval_X ..
  have hav (w : Fin d ⊕ τ → Ω) (hw : ∃ i, w i = 1) (hr : ∀ j, (∑ i, rows M j i • w i) = 0) :=
    avoid w hw fun j ↦ sub_eq_zero.mp ((apply_rows M w j).symm.trans (hr j))
  have hproj (u : L) (S : Subalgebra F L) (hu : u ∈ S)
      (hs : ∀ j, u * (x ∘ Sum.inl) j ∈ S) (i : Fin d ⊕ τ) : IsIntegral S (u * x i) := by
    have hv (j) : u * (∑ l, rows M j l • (AlgHom.id F L) (φ (q l))) ∈ S := by
      simpa only [AlgHom.id_apply, hφ, z, apply_rows_intrinsic, Function.comp_apply] using hs j
    cases i with
    | inl j => exact isIntegral_algebraMap (x:= (⟨_, hs j⟩ : S))
    | inr i =>
      have hh : IsIntegral S (u * (x (.inr i) + algebraMap F L (c i))) := by
        simpa only [AlgHom.id_apply, hφ, z, intrinsic, Sum.elim_inr] using
          ProjectionCone.scaled_integral_of_center_trdeg q (rows M) hav φ (AlgHom.id F L)
            u S hu hv (.inr i)
      have hC : u * algebraMap F L (c i) ∈ S := S.mul_mem hu (S.algebraMap_mem _)
      have hval := hh.sub (isIntegral_algebraMap (x := (⟨_, hC⟩ : S)))
      change IsIntegral S (u * (x (.inr i) + algebraMap F L (c i)) - u * algebraMap F L (c i)) at hval
      simpa only [mul_add, add_sub_cancel_right] using hval
  obtain ⟨r, hr, b, hp⟩ := exists_light_projection x (x ∘ Sum.inl) hx hproj
  exact ⟨r, hr, b, by simpa only [aeval_light] using hp⟩
theorem exists_chart_parameters (M : Fin d → τ → F) (c : τ → F)
    (J : Ideal (MvPolynomial (Fin d ⊕ τ) k)) [J.IsPrime]
    (P : Ideal (MvPolynomial (Fin d ⊕ τ) F)) [P.IsPrime]
    (hJ : (J.map (MvPolynomial.map (algebraMap k F))).map (shear M c) ≤ P)
    (avoid : ∀ w : Fin d ⊕ τ → Ω, (∃ i, w i = 1) →
      (∀ j, w (.inl j) = ∑ i, M j i • w (.inr i)) →
      ¬ (Algebra.trdeg k (IntermediateField.adjoin k (Set.range w)) + 1 ≤
        Algebra.trdeg k (MvPolynomial (Fin d ⊕ τ) k ⧸ J))) :
    ∃ r ≤ d, ∃ b : Fin r → Fin d → F,
      Parameters (F:=F) (fracCoord F P) fun j ↦ aeval (fracCoord F P) (light b j) := by
  apply exists_chart_parameters_of_eval M c J _ (fracCoord_gen F P) _ avoid
  intro f hf
  have hh := (fracCoord_eval_eq_zero F P _).mpr
    (hJ (Ideal.mem_map_of_mem (shear M c) (Ideal.mem_map_of_mem (MvPolynomial.map _) hf)))
  rw [eval_shear, aeval_map_algebraMap] at hh
  exact hh
end FixedLocus
end Erdos1083.LightProjection
end File_LightProjection

section File_LightCayley
/-  # Light parameters for a signed generic Cayley frame -/
namespace Erdos1083.LightCayley
open MvPolynomial NormField
open scoped BigOperators
variable {d : ℕ} {k F Ω : Type} [Field k] [Field F] [Algebra k F] [Field Ω]
  [Algebra k Ω] [Algebra F Ω] [IsScalarTower k F Ω] [CharZero Ω]
theorem signed_center_test {A : Type} [CommRing A] [Algebra k A]
    (hdim : Algebra.trdeg k A < (d : Cardinal))
    (u : CayleyCenter.Edge d → F) (hu : AlgebraicIndependent k u)
    (t : Fin d) (sgn : F) (hs : sgn = 1 ∨ sgn = -1)
    (w : Fin d ⊕ Fin d → Ω) (hw : ∃ i, w i = 1)
    (hcenter : ∀ j, w (.inl j) = ∑ i, MixedFrameField.signedCayley t sgn u j i • w (.inr i)) :
    ¬ (Algebra.trdeg k (IntermediateField.adjoin k (Set.range w)) + 1 ≤ Algebra.trdeg k A) :=
  CayleyRows.signed_avoid_trdeg hdim u hu t sgn hs w hw fun j ↦
    (CayleyRows.sum_rows _ w j).trans (sub_eq_zero.mpr (hcenter j))
variable [IsAlgClosed Ω]
include Ω in
theorem exists_chart_parameters (u : CayleyCenter.Edge d → F) (hu : AlgebraicIndependent k u)
    (t : Fin d) (sgn : F) (hs : sgn = 1 ∨ sgn = -1) (c : Fin d → F)
    (J : Ideal (MvPolynomial (Fin d ⊕ Fin d) k)) [J.IsPrime]
    (hdim : Algebra.trdeg k (MvPolynomial (Fin d ⊕ Fin d) k ⧸ J) < (d : Cardinal))
    (P : Ideal (MvPolynomial (Fin d ⊕ Fin d) F)) [P.IsPrime]
    (hJ : (J.map (MvPolynomial.map (algebraMap k F))).map
      (LightProjection.shear (MixedFrameField.signedCayley t sgn u) c) ≤ P) :
    ∃ r ≤ d, ∃ b : Fin r → Fin d → F,
      LightProjection.Parameters (F := F) (fracCoord F P) fun j ↦
        aeval (fracCoord F P) (LightProjection.light b j) := by
  let : CharZero F := (algebraMap F Ω).charZero
  exact LightProjection.exists_chart_parameters _ c J P hJ
    (signed_center_test (Ω := Ω) hdim u hu t sgn hs)
end Erdos1083.LightCayley
end File_LightCayley

