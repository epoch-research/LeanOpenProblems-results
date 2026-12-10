import FormalConjecturesUtil

/-! # Generic Cayley centers avoid loci of small transcendence degree

For a generic skew matrix `A`, the relation `A *ᵥ p = q` cannot hold when `p ≠ 0`
and the field containing the two vectors has transcendence degree `< d−1`.
It follows that a generic real-orthogonal chart has no center on a constant projective
locus of dimension less than `d−1` at infinity.  Null vectors are allowed in this argument.
-/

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

/-- A generic alternating matrix cannot map a nonzero vector to another vector over a
field `W` of transcendence degree `< d−1`.  This includes isotropic vectors in algebraic
extensions of the complex rotation function field. -/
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

/-- Fill a skew matrix from its free upper entries. -/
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

/-- Generic Cayley rotation in the determinant-one component. -/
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

/-- No nonzero point of a constant projective locus of dimension less than `d−1` lies
in the generic Cayley center: in a field containing its normalized coordinates the
transcendence degree would have to be at least `d−1`. -/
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

/-- The generic-frame no-center property in either parity. There is just one matrix
for *all* the intermediate fields and coordinate vectors at once. In applications a
normalized point in a constant projective `j`-fold has coordinate field of transcendence
degree at most `j`, so one can take the locus of possible directions at infinity here. -/
theorem exists_frame_det_no_small_center (hd : 0 < d) (u : Edge d → F)
    (hgen : AlgebraicIndependent K u) (sgn : F) (hs : sgn = 1 ∨ sgn = -1) :
    ∃ U : Matrix (Fin d) (Fin d) F, Uᵀ * U = 1 ∧ U.det = sgn ∧
      ∀ (W : IntermediateField K F), Algebra.trdeg K W < ((d - 1 : ℕ) : Cardinal) →
      ∀ x y : Fin d → F, (∀ i, x i ∈ W) → (∀ i, y i ∈ W) → x ≠ 0 → U *ᵥ x ≠ y := by
  classical
  let t : Fin d := ⟨0,hd⟩
  let w (i : Fin d) : F := if i = t then sgn else 1
  let S := Matrix.diagonal w
  have hS : Sᵀ * S = 1 := by
    ext i j; simp only [S, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    by_cases h : i=j
    · subst j; by_cases he : i=t <;> rcases hs with rfl|rfl <;> simp [w, he]
    · simp [h]
  have hSdet : S.det = sgn := by simp [S, Matrix.det_diagonal, w]
  obtain ⟨_,horth,hdet⟩ := cayley_facts u hgen
  refine ⟨cayley u * S, ?_, ?_, ?_⟩
  · rw [Matrix.transpose_mul, mul_assoc, ← mul_assoc (cayley u)ᵀ, horth, one_mul, hS]
  · rw [Matrix.det_mul, hdet, hSdet, one_mul]
  · intro W hW x y hxW hyW hx hy
    have hxS : S *ᵥ x ≠ 0 := by
      intro he; apply hx; have h := congrArg (fun v => Sᵀ *ᵥ v) he
      simpa [Matrix.mulVec_mulVec, hS] using h
    apply not_lt_of_ge (trdeg_of_cayley_collision u hgen W _ y ?_ hyW hxS (by simpa [Matrix.mulVec_mulVec] using hy)) hW
    intro i
    have hsw (i : Fin d) : w i ∈ W := by
      by_cases he : i=t <;> rcases hs with rfl|rfl <;> simp [w, he]
    simpa [S, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, ite_mul] using W.mul_mem (hsw i) (hxW i)

end Erdos1083.CayleyCenter
