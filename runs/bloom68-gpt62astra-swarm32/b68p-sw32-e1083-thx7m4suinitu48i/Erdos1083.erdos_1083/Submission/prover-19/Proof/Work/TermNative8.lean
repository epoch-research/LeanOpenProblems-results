import Submission.Proof.Work.RQEUniversal
import Submission.Proof.Work.RealCoordRank

/-! # Full-slot normalized terminal supports

The blue equation is the homogeneous polynomial of the associated Gram matrix in the *given*
coordinates. Each fixed opposite endpoint gives a linear polynomial in these same slots.
The sign dictionaries use only the unit-coordinate tests and the one quadratic test;
no projection, dimension hypothesis, or choice of lines enters the format bound.
-/

noncomputable section
namespace Erdos1083.TermNative8
open MvPolynomial RQE
open scoped Matrix

variable {ι : Type*}

/-- All homogeneous coordinate tuples having a unit slot (not a fixed-pivot chart). -/
def FullRed (ι : Type*) : Set (ι → ℝ) := {x | 1 ∈ Set.range x}

/-- The normalized tuples on the actual null cone. -/
def FullBlue (Q : QuadraticForm ℝ (ι → ℝ)) : Set (ι → ℝ) :=
  {x | x ∈ FullRed ι ∧ Q x = 0}

section Polynomial
variable [Fintype ι] {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- One test in the variable tuple, with the opposite tuple as coefficients. -/
def dotPoly (a : ι → R) : MvPolynomial ι R := ∑ i, C (a i) * X i

theorem eval₂_dotPoly (g : R →+* S) (a : ι → R) (x : ι → S) :
    eval₂ g x (dotPoly a) = (g ∘ a) ⬝ᵥ x := by simp [dotPoly, dotProduct]

@[simp] theorem eval_dotPoly (a x : ι → R) : eval x (dotPoly a) = a ⬝ᵥ x :=
  eval₂_dotPoly (RingHom.id R) a x

theorem homogeneous_dotPoly (a : ι → R) : (dotPoly a).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X (a i) i

theorem totalDegree_dotPoly (a : ι → R) : (dotPoly a).totalDegree ≤ 1 :=
  (homogeneous_dotPoly a).totalDegree_le

theorem dotPoly_ne_zero {a : ι → R} (ha : a ≠ 0) : dotPoly a ≠ 0 := by
  intro h
  exact ha (dotProduct_eq_zero a fun x => by rw [← eval_dotPoly, h, map_zero])

/-- The matrix polynomial `Xᵀ A X`, also defined for matrices over the coefficient field. -/
def matrixPoly (A : Matrix ι ι R) : MvPolynomial ι R := ∑ i, X i * dotPoly (A i)

theorem eval_matrixPoly (A : Matrix ι ι R) (x : ι → R) :
    eval x (matrixPoly A) = x ⬝ᵥ (A *ᵥ x) := by
  simp [matrixPoly, dotProduct, Matrix.mulVec]

theorem map_matrixPoly (g : R →+* S) (A : Matrix ι ι R) :
    MvPolynomial.map g (matrixPoly A) = matrixPoly (A.map g) := by
  simp [matrixPoly, dotPoly]

theorem homogeneous_matrixPoly (A : Matrix ι ι R) : (matrixPoly A).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X R i).mul (homogeneous_dotPoly (A i))

theorem totalDegree_matrixPoly (A : Matrix ι ι R) : (matrixPoly A).totalDegree ≤ 2 :=
  (homogeneous_matrixPoly A).totalDegree_le

/-- Gram matrix in the coordinate basis; no `DecidableEq` argument for the client. -/
def gram (Q : QuadraticForm ℝ (ι → ℝ)) : Matrix ι ι ℝ := by classical exact Q.toMatrix'

/-- The actual polynomial of the form, in the same slots as `FullBlue`. -/
def quadPoly (Q : QuadraticForm ℝ (ι → ℝ)) : MvPolynomial ι ℝ := matrixPoly (gram Q)

@[simp] theorem eval_quadPoly (Q : QuadraticForm ℝ (ι → ℝ)) (x : ι → ℝ) :
    eval x (quadPoly Q) = Q x := by
  classical
  rw [quadPoly, eval_matrixPoly, ← Matrix.toLinearMap₂'_apply']
  simpa only [gram, QuadraticForm.toMatrix', Matrix.toLinearMap₂'_toMatrix'] using
    Q.associated_eq_self_apply ℝ x

theorem homogeneous_quadPoly (Q : QuadraticForm ℝ (ι → ℝ)) : (quadPoly Q).IsHomogeneous 2 :=
  homogeneous_matrixPoly _

theorem totalDegree_quadPoly (Q : QuadraticForm ℝ (ι → ℝ)) : (quadPoly Q).totalDegree ≤ 2 :=
  totalDegree_matrixPoly _

theorem quadPoly_ne_zero {Q : QuadraticForm ℝ (ι → ℝ)} (hQ : Q ≠ 0) : quadPoly Q ≠ 0 := by
  intro h
  exact hQ (QuadraticMap.ext fun x => by simpa using congrArg (eval x) h)

/-- Lift the polynomial itself, not just its zero set. This also supplies a homogeneous
nonzero relation over `R` if `Q ≠ 0`, since mapping the zero polynomial gives zero. -/
theorem exists_quadPoly_of_gram (g : R →+* ℝ) (Q : QuadraticForm ℝ (ι → ℝ))
    (hg : ∀ i j, gram Q i j ∈ Set.range g) : ∃ p : MvPolynomial ι R,
      MvPolynomial.map g p = quadPoly Q ∧ p.IsHomogeneous 2 := by
  choose a ha using hg
  let A : Matrix ι ι R := Matrix.of a
  have hM : A.map g = gram Q := Matrix.ext fun i j => ha i j
  exact ⟨matrixPoly A, by rw [map_matrixPoly, hM]; rfl, homogeneous_matrixPoly A⟩

end Polynomial

section Format
variable [Fintype ι] {K : Type*} [CommRing K] (g : K →+* ℝ)

/-- A common budget for both supports, fixed before the form and all coefficients. -/
def formatBound (ι : Type*) [Fintype ι] : ℕ := max (Fintype.card ι + 1) 2

private theorem unitTests : ∃ T : Finset (MvPolynomial ι K), T.card ≤ Fintype.card ι ∧
    (∀ p ∈ T, p.totalDegree ≤ 1) ∧ ∀ x y, Matches g T x y → (x ∈ FullRed ι ↔ y ∈ FullRed ι) := by
  classical
  have := g.domain_nontrivial
  let test (i : ι) : MvPolynomial ι K := X i - 1
  refine ⟨Finset.univ.image test, Finset.card_image_le.trans (Finset.card_univ.le), ?_, ?_⟩
  · intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    simpa [test] using totalDegree_sub_C_le (X i : MvPolynomial ι K) 1
  · intro x y hxy
    exact exists_congr fun i => by
      have h := Coeff.zero_iff_of_sign_eq (hxy _ (Finset.mem_image_of_mem test (Finset.mem_univ i)))
      simpa [test, sub_eq_zero] using h

theorem fullRed_hasFormat : HasFormat g (FullRed ι) (formatBound ι) := by
  obtain ⟨T, hc, hd, hT⟩ := unitTests (ι := ι) g
  refine ⟨T, hc.trans ?_, fun p hp => (hd p hp).trans ?_, hT⟩ <;> unfold formatBound <;> omega

/-- Works for any coefficient hom containing the given Gram entries, not just over ℝ. -/
theorem fullBlue_hasFormat_of_gram (Q : QuadraticForm ℝ (ι → ℝ))
    (hg : ∀ i j, gram Q i j ∈ Set.range g) : HasFormat g (FullBlue Q) (formatBound ι) := by
  classical
  obtain ⟨p, hp, hdeg⟩ := exists_quadPoly_of_gram g Q hg
  have ev (x : ι → ℝ) : eval₂ g x p = Q x := by rw [eval₂_eq_eval_map, hp, eval_quadPoly]
  obtain ⟨T, hc, hd, hT⟩ := unitTests (ι := ι) g
  refine ⟨insert p T, (Finset.card_insert_le ..).trans
    ((Nat.succ_le_succ hc).trans (le_max_left ..)), ?_, ?_⟩
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact hdeg.totalDegree_le.trans (le_max_right ..)
    · exact (hd q hq).trans (by unfold formatBound; omega)
  · intro x y hxy
    refine and_congr (hT x y fun p hp => hxy p (Finset.mem_insert_of_mem hp)) ?_
    simpa only [ev] using Coeff.zero_iff_of_sign_eq (hxy _ (Finset.mem_insert_self ..))

theorem fullBlue_hasFormat (Q : QuadraticForm ℝ (ι → ℝ)) :
    HasFormat (RingHom.id ℝ) (FullBlue Q) (formatBound ι) :=
  fullBlue_hasFormat_of_gram _ Q fun _ _ => ⟨_, rfl⟩

/-- One countable extension of any preassigned countable base contains every Gram entry
and works simultaneously for the two actual real supports. In particular take `k := ℚ`. -/
theorem exists_countable_format (k : Type*) [Field k] [Algebra k ℝ] [Countable k]
    (Q : QuadraticForm ℝ (ι → ℝ)) : ∃ L : IntermediateField k ℝ, Countable L ∧
      (∀ i j, gram Q i j ∈ L) ∧ HasFormat (algebraMap L ℝ) (FullRed ι) (formatBound ι) ∧
      HasFormat (algebraMap L ℝ) (FullBlue Q) (formatBound ι) := by
  let a (ij : ι × ι) := gram Q ij.1 ij.2
  let L := RealRank.PointField k a
  have ha (i j : ι) : gram Q i j ∈ L := IntermediateField.subset_adjoin _ _ ⟨(i,j), rfl⟩
  exact ⟨L, RealRank.countable_pointField a, ha, fullRed_hasFormat _,
    fullBlue_hasFormat_of_gram _ Q fun i j => ⟨⟨_, ha i j⟩, rfl⟩⟩

/-- Existential-budget API, also for a merely `Finite` index type. -/
theorem uniform_format (ι : Type*) [Finite ι] : ∃ B : ℕ, ∀ Q : QuadraticForm ℝ (ι → ℝ),
    ∃ L : IntermediateField ℚ ℝ, Countable L ∧ HasFormat (algebraMap L ℝ) (FullRed ι) B ∧
      HasFormat (algebraMap L ℝ) (FullBlue Q) B := by
  let := Fintype.ofFinite ι
  refine ⟨formatBound ι, fun Q => ?_⟩
  obtain ⟨L, hL, _, hf⟩ := exists_countable_format ℚ Q
  exact ⟨L, hL, hf⟩

end Format

section Transport
variable {V : Type*} [AddCommGroup V] [Module ℝ V] (e : V ≃ₗ[ℝ] (ι → ℝ))

/-- Push the form forward by pulling its argument back through the coordinate equivalence. -/
def transport (Q : QuadraticForm ℝ V) : QuadraticForm ℝ (ι → ℝ) := Q.comp e.symm.toLinearMap

@[simp] theorem transport_apply (Q : QuadraticForm ℝ V) (x : ι → ℝ) :
    transport e Q x = Q (e.symm x) := rfl

theorem transport_ne_zero {Q : QuadraticForm ℝ V} (hQ : Q ≠ 0) : transport e Q ≠ 0 := by
  intro h
  apply hQ
  exact QuadraticMap.ext fun v => by
    simpa using congrArg (fun F : QuadraticForm ℝ (ι → ℝ) => F (e v)) h

/-- No need to choose our own representatives: applies directly to any decoded label. -/
theorem mem_fullBlue_iff_null_line (Q : QuadraticForm ℝ V) (x : ι → ℝ) {U : Submodule ℝ V}
    (hU : ℝ ∙ e.symm x = U) :
    x ∈ FullBlue (transport e Q) ↔ x ∈ FullRed ι ∧ ∀ v ∈ U, Q v = 0 := by
  subst U
  change (_ ∧ Q (e.symm x) = 0) ↔ _
  refine and_congr_right fun _ => ⟨?_, fun h => h _ (Submodule.mem_span_singleton_self _)⟩
  intro h v hv
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
  simp [Q.map_smul, h]

/-- Every actual line has a representative on the normalization locus. -/
theorem exists_fullRed_rep (U : Submodule ℝ V) (hU : Module.finrank ℝ U = 1) :
    ∃ x ∈ FullRed ι, ℝ ∙ e.symm x = U := by
  obtain ⟨v, hv, hv₀⟩ := U.ne_bot_iff.mp (Submodule.isAtom_iff_finrank_eq_one.mpr hU).ne_bot
  obtain ⟨i, hi⟩ : ∃ i, e v i ≠ 0 := by
    by_contra! h
    exact hv₀ (e.injective (by rw [map_zero]; exact funext h))
  let w := (e v i)⁻¹ • v
  have hw : e w i = 1 := by simp [w, hi]
  have hw₀ : w ≠ 0 := by intro h; simp [h] at hw
  refine ⟨e w, ⟨i, hw⟩, ?_⟩
  rw [e.symm_apply_apply]
  exact (eq_span_singleton_of_mem_of_finrank_eq_one hU (U.smul_mem _ hv) hw₀).symm

theorem exists_fullBlue_rep (Q : QuadraticForm ℝ V) (U : Submodule ℝ V)
    (hU : Module.finrank ℝ U = 1) (hQ : ∀ v ∈ U, Q v = 0) :
    ∃ x ∈ FullBlue (transport e Q), ℝ ∙ e.symm x = U := by
  obtain ⟨x, hx, he⟩ := exists_fullRed_rep e U hU
  exact ⟨x, (mem_fullBlue_iff_null_line e Q x he).mpr ⟨hx, hQ⟩, he⟩

variable [Fintype ι]

/-- Contragredient coordinates for the dual, using the very same primal equivalence. -/
def dualCoords : Module.Dual ℝ V ≃ₗ[ℝ] (ι → ℝ) := by
  classical exact e.symm.dualMap.trans (dotProductEquiv ℝ ι).symm

theorem dot_dualCoords (q : Module.Dual ℝ V) (x : ι → ℝ) :
    dualCoords e q ⬝ᵥ x = q (e.symm x) := by
  classical exact DFunLike.congr_fun ((dotProductEquiv ℝ ι).apply_symm_apply (e.symm.dualMap q)) x

/-- The polynomial zero test is annihilation of the *original* carriers, not of an
independently chosen pair of coordinate lines. No normalization premise is needed. -/
theorem eval_dotPoly_eq_zero_iff (q : Module.Dual ℝ V) (v : V) :
    eval (e v) (dotPoly (dualCoords e q)) = 0 ↔ (ℝ ∙ q) ≤ (ℝ ∙ v).dualAnnihilator := by
  rw [eval_dotPoly, dot_dualCoords, e.symm_apply_apply, Submodule.span_singleton_le_iff_mem,
    Submodule.mem_dualAnnihilator]
  refine ⟨?_, fun h => h _ (Submodule.mem_span_singleton_self _)⟩
  intro h w hw
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  simp [h]

end Transport
end Erdos1083.TermNative8
