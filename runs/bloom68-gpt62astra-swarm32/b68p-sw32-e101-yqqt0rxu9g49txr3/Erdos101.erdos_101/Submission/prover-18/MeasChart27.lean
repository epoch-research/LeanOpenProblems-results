import Submission.RayMatrixDescent27
import Submission.NumberMenu27

/-!
# Borel detection and choice of arithmetic projective charts
-/

namespace Erdos101.MeasChart

open MeasureTheory

inductive ScalarTerm (J : Type*)
  | var (j : J)
  | rat (a : ℚ)
  | add (x y : ScalarTerm J)
  | mul (x y : ScalarTerm J)
  | inv (x : ScalarTerm J)
  deriving Countable

namespace ScalarTerm

variable {J X : Type*}

instance : Inhabited (ScalarTerm J) := ⟨.rat 0⟩

noncomputable def eval (z : J → ℝ) : ScalarTerm J → ℝ
  | .var j => z j
  | .rat a => a
  | .add x y => eval z x + eval z y
  | .mul x y => eval z x * eval z y
  | .inv x => (eval z x)⁻¹

lemma measurable_eval [MeasurableSpace X] {z : X → J → ℝ} (hz : ∀ j, Measurable fun x ↦ z x j)
    (t : ScalarTerm J) : Measurable fun x ↦ eval (z x) t := by
  induction t with
  | var j => exact hz j
  | rat a => exact measurable_const
  | add x y hx hy => exact hx.add hy
  | mul x y hx hy => exact hx.mul hy
  | inv x hx => exact hx.inv

lemma range_eval (z : J → ℝ) : Set.range (eval z) = (IntermediateField.adjoin ℚ (Set.range z) : Set ℝ) := by
  ext a
  constructor
  · rintro ⟨t, rfl⟩
    induction t with
    | var j => exact IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
    | rat a => exact IntermediateField.algebraMap_mem _ a
    | add x y hx hy => exact add_mem hx hy
    | mul x y hx hy => exact mul_mem hx hy
    | inv x hx => exact inv_mem hx
  · intro h
    induction h using IntermediateField.adjoin_induction with
    | mem x hx => obtain ⟨j,rfl⟩ := hx; exact ⟨.var j, rfl⟩
    | algebraMap x => exact ⟨.rat x, rfl⟩
    | add _ _ _ _ hx hy => obtain ⟨x,rfl⟩ := hx; obtain ⟨y,rfl⟩ := hy; exact ⟨.add x y, rfl⟩
    | mul _ _ _ _ hx hy => obtain ⟨x,rfl⟩ := hx; obtain ⟨y,rfl⟩ := hy; exact ⟨.mul x y, rfl⟩
    | inv _ _ hx => obtain ⟨x,rfl⟩ := hx; exact ⟨.inv x, rfl⟩

end ScalarTerm

variable {R I X : Type*} [Fintype R] [DecidableEq R]

def Chartable (C : IntermediateField ℚ ℝ) (q : Matrix R I ℝ) : Prop :=
  ∃ (A : Matrix R R ℝ) (c : I → ℝ), IsUnit A ∧ (∀ i, c i ≠ 0) ∧ ∀ j i, c i * (A*q) j i ∈ C

private abbrev Vars (C : IntermediateField ℚ ℝ) (R I : Type*) := C ⊕ R × I
private abbrev ST (C : IntermediateField ℚ ℝ) (R I : Type*) := ScalarTerm (Vars C R I)

private def valuation (C : IntermediateField ℚ ℝ) (q : Matrix R I ℝ) : Vars C R I → ℝ :=
  Sum.elim Subtype.val fun p ↦ q p.1 p.2

private noncomputable def readTerm (C : IntermediateField ℚ ℝ) (q : Matrix R I ℝ)
    (t : ST C R I) : ℝ := ScalarTerm.eval (valuation C q) t

private noncomputable def readMatrix (C : IntermediateField ℚ ℝ) (q : Matrix R I ℝ)
    (b : Matrix R R (ST C R I)) : Matrix R R ℝ := b.map (readTerm C q)

private def colOK (C : IntermediateField ℚ ℝ) (q : Matrix R I ℝ) (B : Matrix R R ℝ)
    (i : I) (s : ST C R I) : Prop := readTerm C q s ≠ 0 ∧ ∀ j, readTerm C q s * (B*q) j i ∈ C

private def goodCode (C : IntermediateField ℚ ℝ) (q : Matrix R I ℝ) (b : Matrix R R (ST C R I)) : Prop :=
  IsUnit (readMatrix C q b) ∧ ∀ i, ∃ s : ST C R I, colOK C q (readMatrix C q b) i s

private theorem chartable_iff_code (C : IntermediateField ℚ ℝ) (q : Matrix R I ℝ) :
    Chartable C q ↔ ∃ b : Matrix R R (ST C R I), goodCode C q b := by
  constructor
  · rintro ⟨A,c,hA,hc,hac⟩
    let F := IntermediateField.adjoin ℚ (Set.range (valuation C q))
    let w := Matrix.of fun j i ↦ c i * (A*q) j i
    have hcF {x : ℝ} (hx : x ∈ C) : x ∈ F :=
      IntermediateField.subset_adjoin _ _ ⟨.inl ⟨x,hx⟩, rfl⟩
    have hq j i : q j i ∈ F := IntermediateField.subset_adjoin _ _ ⟨.inr (j,i), rfl⟩
    obtain ⟨B,d,hB,hBF,hdF,hd,hBq⟩ := RayMatrixDescent.exists_reprojection_mem F q w hq
      (fun j i ↦ hcF (hac j i)) A c hA hc (fun _ _ ↦ rfl)
    have rep {y : ℝ} (hy : y ∈ F) : ∃ s, readTerm C q s = y := by
      change y ∈ Set.range (ScalarTerm.eval (valuation C q))
      rwa [ScalarTerm.range_eval]
    choose b hb using fun j r ↦ rep (hBF j r)
    choose s hs using fun i ↦ rep (hdF i)
    have hread : readMatrix C q (Matrix.of b) = B := Matrix.ext hb
    refine ⟨Matrix.of b, ?_⟩
    rw [goodCode, hread]
    exact ⟨hB, fun i ↦ ⟨s i, hs i ▸ hd i, fun j ↦ hs i ▸ hBq j i ▸ hac j i⟩⟩
  · rintro ⟨b,hB,h⟩
    choose s hs using h
    exact ⟨readMatrix C q b, fun i ↦ readTerm C q (s i), hB, fun i ↦ (hs i).1,
      fun j i ↦ (hs i).2 j⟩

section Measurable

variable [MeasurableSpace X] {q : X → Matrix R I ℝ}

omit [Fintype R] [DecidableEq R] in
private lemma measurable_read (C : IntermediateField ℚ ℝ) (hq : ∀ j i, Measurable fun x ↦ q x j i)
    (s : ST C R I) : Measurable (fun x ↦ readTerm C (q x) s) := by
  apply ScalarTerm.measurable_eval _ s
  rintro (a|⟨r,i⟩)
  · exact measurable_const
  · exact hq r i

omit [DecidableEq R] in
private lemma measurableSet_colOK (C : IntermediateField ℚ ℝ) (hC : (C : Set ℝ).Countable)
    (hq : ∀ j i, Measurable fun x ↦ q x j i) {B : X → Matrix R R ℝ}
    (hB : ∀ j r, Measurable fun x ↦ B x j r) (i : I) (s : ST C R I) :
    MeasurableSet {x | colOK C (q x) (B x) i s} := by
  simp only [colOK, Set.ofPred_and]
  apply MeasurableSet.inter
  · exact (isOpen_compl_singleton (x := (0 : ℝ))).measurableSet.preimage (measurable_read C hq s)
  · simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    apply hC.measurableSet.preimage
    apply (measurable_read C hq s).mul
    simp only [Matrix.mul_apply]
    exact Finset.univ.measurable_sum (fun r _ ↦ (hB j r).mul (hq r i))

variable [Countable I]

private lemma measurableSet_code (C : IntermediateField ℚ ℝ) (hC : (C : Set ℝ).Countable)
    (hq : ∀ j i, Measurable fun x ↦ q x j i) (b : Matrix R R (ST C R I)) :
    MeasurableSet {x | goodCode C (q x) b} := by
  have : Countable C := hC
  have hb := fun j r ↦ measurable_read C hq (b j r)
  simp only [goodCode, Set.ofPred_and]
  apply MeasurableSet.inter
  · simp only [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    apply (isOpen_compl_singleton (x := (0 : ℝ))).measurableSet.preimage
    simp only [Matrix.det_apply]
    apply Finset.univ.measurable_sum
    intro σ _
    apply Measurable.const_smul
    exact Finset.univ.measurable_prod (fun i _ ↦ hb (σ i) i)
  · simp only [Set.ofPred_forall, Set.ofPred_exists]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iUnion fun s ↦ measurableSet_colOK C hC hq hb i s

theorem measurableSet_chartable (C : IntermediateField ℚ ℝ) (hC : (C : Set ℝ).Countable)
    (hq : ∀ j i, Measurable fun x ↦ q x j i) : MeasurableSet {x | Chartable C (q x)} := by
  have : Countable C := hC
  have : Countable (Matrix R R (ST C R I)) := inferInstanceAs (Countable (R → R → ST C R I))
  simp only [chartable_iff_code, Set.ofPred_exists]
  exact MeasurableSet.iUnion (measurableSet_code C hC hq)

theorem choose_chart (C : IntermediateField ℚ ℝ) (hC : (C : Set ℝ).Countable)
    (hq : ∀ j i, Measurable fun x ↦ q x j i) (h : ∀ x, Chartable C (q x)) :
    ∃ (B : X → Matrix R R ℝ) (d : X → I → ℝ),
      (∀ j r, Measurable fun x ↦ B x j r) ∧ (∀ i, Measurable fun x ↦ d x i) ∧
      ∀ x, IsUnit (B x) ∧ (∀ i, d x i ≠ 0) ∧ ∀ j i, d x i * (B x * q x) j i ∈ C := by
  classical
  have : Countable C := hC
  have : Countable (Matrix R R (ST C R I)) := inferInstanceAs (Countable (R → R → ST C R I))
  have : Nonempty (Matrix R R (ST C R I)) := ⟨Matrix.of fun _ _ ↦ .rat 0⟩
  obtain ⟨ef, hef⟩ := exists_surjective_nat (Matrix R R (ST C R I))
  let code (n : ℕ) (x : X) := goodCode C (q x) (ef n)
  have hcode (x : X) : ∃ n, code n x := by
    obtain ⟨b,hb⟩ := (chartable_iff_code C (q x)).mp (h x)
    obtain ⟨n,rfl⟩ := hef b
    exact ⟨n,hb⟩
  let B (x : X) := readMatrix C (q x) (ef (Nat.find (hcode x)))
  have hB (x : X) : IsUnit (B x) ∧ ∀ i, ∃ s : ST C R I, colOK C (q x) (B x) i s :=
    Nat.find_spec (hcode x)
  have hBmeas (j r : R) : Measurable (fun x ↦ B x j r) :=
    Measurable.find (f := fun n x ↦ readTerm C (q x) (ef n j r))
      (fun _ ↦ measurable_read C hq _) (fun n ↦ measurableSet_code C hC hq (ef n)) hcode
  obtain ⟨es, hes⟩ := exists_surjective_nat (ST C R I)
  let good (i : I) (n : ℕ) (x : X) := colOK C (q x) (B x) i (es n)
  have hgood (i : I) (x : X) : ∃ n, good i n x := by
    obtain ⟨s,hs⟩ := (hB x).2 i
    obtain ⟨n,rfl⟩ := hes s
    exact ⟨n,hs⟩
  let d (x : X) (i : I) := readTerm C (q x) (es (Nat.find (hgood i x)))
  refine ⟨B,d,hBmeas,fun i ↦ Measurable.find (f := fun n x ↦ readTerm C (q x) (es n))
    (fun _ ↦ measurable_read C hq _) (fun _ ↦ measurableSet_colOK C hC hq hBmeas i _) (hgood i), ?_⟩
  intro x
  have hcol (i : I) : d x i ≠ 0 ∧ ∀ j, d x i * (B x * q x) j i ∈ C :=
    Nat.find_spec (hgood i x)
  exact ⟨(hB x).1, fun i ↦ (hcol i).1, fun j i ↦ (hcol i).2 j⟩

end Measurable


omit [DecidableEq R] in
/-- Matrix multiplication across a relabelling and a family of column scalings. -/
private lemma leftMul_relab {J : Type*} (q : Matrix R I ℝ) (q' : Matrix R J ℝ) (p : J → I)
    (s : J → ℝ) (T B : Matrix R R ℝ) (h : ∀ j i, q' j i = s i * (T*q) j (p i))
    (j : R) (i : J) : (B*q') j i = s i * ((B*T)*q) j (p i) := by
  classical
  rw [Matrix.mul_assoc, Matrix.mul_apply (M := B) (N := q'), Matrix.mul_apply (M := B) (N := T*q), Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [h]; ring

/-- Real projective frame changes, even with relabelling, do not change the set of admissible
number fields. The forward implication alone works for an arbitrary map of label sets. -/
lemma chartable_relab {J : Type*} (C : IntermediateField ℚ ℝ) {q : Matrix R I ℝ}
    {q' : Matrix R J ℝ} (T : Matrix R R ℝ) (hT : IsUnit T) (p : J → I) (s : J → ℝ)
    (hs : ∀ i, s i ≠ 0) (h : ∀ j i, q' j i = s i * (T*q) j (p i)) :
    Chartable C q → Chartable C q' := by
  rintro ⟨A,c,hA,hc,hAC⟩
  refine ⟨A*T⁻¹, fun i ↦ c (p i) / s i, hA.mul (Matrix.isUnit_nonsing_inv_iff.mpr hT),
    fun i ↦ div_ne_zero (hc _) (hs _), fun j i ↦ ?_⟩
  rw [leftMul_relab q q' p s T (A*T⁻¹) h, Matrix.mul_assoc A T⁻¹ T,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det T).mp hT), Matrix.mul_one,
    ← mul_assoc, div_mul_cancel₀ _ (hs i)]
  exact hAC j (p i)

lemma chartable_relab_iff {J : Type*} (C : IntermediateField ℚ ℝ) {q : Matrix R I ℝ}
    {q' : Matrix R J ℝ} (T : Matrix R R ℝ) (hT : IsUnit T) (p : J ≃ I) (s : J → ℝ)
    (hs : ∀ i, s i ≠ 0) (h : ∀ j i, q' j i = s i * (T*q) j (p i)) :
    Chartable C q ↔ Chartable C q' := by
  refine ⟨chartable_relab C T hT p s hs h,
    chartable_relab C T⁻¹ (Matrix.isUnit_nonsing_inv_iff.mpr hT) p.symm
      (fun i ↦ (s (p.symm i))⁻¹) (fun i ↦ inv_ne_zero (hs _)) ?_⟩
  intro j i
  rw [leftMul_relab q q' p s T T⁻¹ h, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det T).mp hT),
    p.apply_symm_apply, Matrix.one_mul, inv_mul_cancel_left₀ (hs _)]

section NumberField

variable [MeasurableSpace X] [Countable I] {q : X → Matrix R I ℝ}


end NumberField

end Erdos101.MeasChart
