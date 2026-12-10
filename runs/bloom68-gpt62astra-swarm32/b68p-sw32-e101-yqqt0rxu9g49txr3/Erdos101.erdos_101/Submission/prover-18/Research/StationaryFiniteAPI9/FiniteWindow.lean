import FormalConjecturesUtil
import Submission.Research.StationaryFiniteAPI9.ClassicRect

/-!
# Finite rooted line and four-event windows

Use the Lebesgue probability `ClassicRect.squareLaw R` on `Q_R = [-R,R]²`, `R > 0`.
Coordinates are physical coordinates (after any choice of length unit). In the graph
chart a line is `(m,b)` for `y = m*x+b`. At the sampled center `c=(u,v)`, the line
becomes `(m,b+m*u-v)` and a point `p` becomes `p-c`. Labels are counted with their
multiplicities. None of the estimates use a random point/line process as an input.

* A strip with `|b+m*u-v| ≤ B` occupies at most `(2*R)*(2*B)` of `Q_R`.
  Thus `n` lines give expected count at most `n*B/R`; no slope bound is required.
* If the designated marks lie in `Q_(R-r)` and are pairwise more than `2*r` apart
  in the product metric, the probability that a root sees one in the **closed**
  square `Q_r` is exactly `#marks * (r/R)^2`.
* In every translate of `Q_L`, the number of such separated marks is at most
  `((L+r)/r)^2`. Four-event decorations can carry their incident lines through rooting.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace StationaryFiniteAPI9.FiniteWindow

open StationaryFiniteAPI9.ClassicRect

/-- `(m,b)` represents the physical line `y = m*x + b` in the nonvertical chart. -/
abbrev GraphLine := ℝ × ℝ

def OnLine (ℓ : GraphLine) (p : Plane) : Prop := p.2 = ℓ.1 * p.1 + ℓ.2

/-- Coordinates of the same line when the origin is moved to the physical point `c`. -/
def rootLine (c : Plane) (ℓ : GraphLine) : GraphLine := (ℓ.1, ℓ.2 + ℓ.1 * c.1 - c.2)

@[simp] theorem rootLine_zero (ℓ : GraphLine) : rootLine 0 ℓ = ℓ := by simp [rootLine]

theorem rootLine_add (c d : Plane) (ℓ : GraphLine) :
    rootLine (c + d) ℓ = rootLine d (rootLine c ℓ) := by
  ext <;> simp [rootLine]
  ring

theorem rootLine_injective (c : Plane) : Function.Injective (rootLine c) := by
  intro a b hab
  simpa [← rootLine_add] using congrArg (rootLine (-c)) hab

theorem continuous_rootLine_center (ℓ : GraphLine) : Continuous (fun c ↦ rootLine c ℓ) := by
  unfold rootLine; fun_prop

@[simp] theorem onLine_root_iff (c p : Plane) (ℓ : GraphLine) :
    OnLine (rootLine c ℓ) (p - c) ↔ OnLine ℓ p := by
  simp only [OnLine, rootLine, Prod.fst_sub, Prod.snd_sub, mul_sub]
  constructor <;> intro h <;> linarith

/-- A designated position with four *geometrically distinct* lines of the given family
through it. No assumption is made here about other, undesignated incidences. -/
structure FourEvent {ι : Type*} (line : ι → GraphLine) where
  pos : Plane
  slot : Fin 4 → ι
  distinct : Function.Injective (line ∘ slot)
  incident : ∀ j, OnLine (line (slot j)) pos

/-- Root position and lines together, keeping all four labels. -/
def FourEvent.root {ι : Type*} {line : ι → GraphLine} (e : FourEvent line) (c : Plane) :
    FourEvent (rootLine c ∘ line) where
  pos := e.pos - c
  slot := e.slot
  distinct := (rootLine_injective c).comp e.distinct
  incident j := (onLine_root_iff _ _ _).2 (e.incident j)

@[simp] theorem FourEvent.root_pos {ι : Type*} {line : ι → GraphLine} (e : FourEvent line) (c : Plane) :
    (e.root c).pos = e.pos - c := rfl

@[simp] theorem FourEvent.root_slot {ι : Type*} {line : ι → GraphLine} (e : FourEvent line) (c : Plane) :
    (e.root c).slot = e.slot := rfl

/-- The standard product metric on `Plane` is the max metric, so these squares are
actual compact closed balls, not Euclidean disks. -/
theorem square_eq_closedBall (L : ℝ) (p : Plane) : square L p = Metric.closedBall p L := by
  rw [square, ← Real.closedBall_eq_Icc, ← Real.closedBall_eq_Icc, closedBall_prod_same]

theorem sub_mem_square_zero_iff (p c : Plane) (L : ℝ) :
    p - c ∈ square L 0 ↔ c ∈ square L p := by
  rw [square_eq_closedBall, square_eq_closedBall, Metric.mem_closedBall, Metric.mem_closedBall,
    dist_zero_right, ← dist_eq_norm, dist_comm]

/-- The law really is normalized area, for *any* event of centers. -/
theorem squareLaw_real {R : ℝ} (hR : 0 < R) (A : Set Plane) :
    (squareLaw R : Measure Plane).real A = volume.real (square R 0 ∩ A) / (2 * R) ^ 2 := by
  rw [squareLaw_toMeasure hR, measureReal_def,
    ProbabilityTheory.cond_apply (measurableSet_square R 0), ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, volumeReal_square hR.le, div_eq_inv_mul, measureReal_def]

/-- Active translation by `v` is rooting at `-v`: its line intercept has the opposite sign shift. -/
theorem rootLine_neg (v : Plane) (ℓ : GraphLine) :
    rootLine (-v) ℓ = (ℓ.1, ℓ.2 + v.2 - ℓ.1 * v.1) := by
  ext <;> simp [rootLine]
  ring

private theorem measurePreserving_squareLaw_of_preimage {R : ℝ} (hR : 0 < R) {f : Plane → Plane}
    (hf : MeasurePreserving f volume volume) (hpre : f ⁻¹' square R 0 = square R 0) :
    MeasurePreserving f (squareLaw R : Measure Plane) (squareLaw R : Measure Plane) := by
  have h := hf.restrict_preimage (measurableSet_square R 0)
  rw [hpre] at h
  rw [squareLaw_toMeasure hR, ProbabilityTheory.cond]
  exact h.smul_measure _

/-- Negating the sampled center, e.g. to use an active-translation orbit law, does not change its law. -/
theorem measurePreserving_neg_squareLaw {R : ℝ} (hR : 0 < R) :
    MeasurePreserving Neg.neg (squareLaw R : Measure Plane) (squareLaw R : Measure Plane) := by
  apply measurePreserving_squareLaw_of_preimage hR volume.measurePreserving_neg
  rw [square_eq_closedBall]
  ext p; simp [Metric.mem_closedBall, dist_zero_right]

theorem integral_neg_squareLaw {R : ℝ} (hR : 0 < R) (f : Plane → ℝ) :
    (∫ c, f (-c) ∂(squareLaw R)) = ∫ c, f c ∂(squareLaw R) :=
  (measurePreserving_neg_squareLaw hR).integral_comp (MeasurableEquiv.neg Plane).measurableEmbedding f

/-- Optional second graph chart for vertical/steep lines: use `(y,x)` if `swapXY = true`,
so `(m,b)` there describes `x = m*y + b`. The sampling square is unchanged. -/
def axes (swapXY : Bool) (p : Plane) : Plane := if swapXY then p.swap else p

theorem measurePreserving_axes_squareLaw {R : ℝ} (hR : 0 < R) (swapXY : Bool) :
    MeasurePreserving (axes swapXY) (squareLaw R : Measure Plane) (squareLaw R : Measure Plane) := by
  cases swapXY
  · exact MeasurePreserving.id _
  · change MeasurePreserving Prod.swap _ _
    apply measurePreserving_squareLaw_of_preimage hR
    · rw [Measure.volume_eq_prod]; exact Measure.measurePreserving_swap
    · rw [square_zero]; ext p; simp [and_comm]

section Counts

variable {ι α : Type*}

/-- Finite labels whose tests pass at `x`. This counts repeated data under different labels. -/
def labelsAt (I : Finset ι) (A : ι → Set α) (x : α) : Finset ι := by
  classical exact I.filter (fun i ↦ x ∈ A i)

@[simp] theorem mem_labelsAt {I : Finset ι} {A : ι → Set α} {x : α} {i : ι} :
    i ∈ labelsAt I A x ↔ i ∈ I ∧ x ∈ A i := by classical simp [labelsAt]

private theorem cast_card_labelsAt (I : Finset ι) (A : ι → Set α) (x : α) :
    ((labelsAt I A x).card : ℝ) = ∑ i ∈ I, (A i).indicator (1 : α → ℝ) x := by
  classical simp only [labelsAt, Finset.natCast_card_filter, Set.indicator, Pi.one_apply]

variable [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]

/-- Finite label counts are integrable, without an intensity hypothesis. -/
theorem integrable_card_labelsAt (I : Finset ι) (A : ι → Set α) (hA : ∀ i ∈ I, MeasurableSet (A i)) :
    Integrable (fun x ↦ ((labelsAt I A x).card : ℝ)) μ := by
  simp_rw [cast_card_labelsAt]
  exact integrable_finsetSum I fun i hi ↦ (integrable_const (1 : ℝ)).indicator (hA i hi)

/-- Finite linearity of expectation, including measurability and integrability of the tests. -/
theorem integral_card_labelsAt (I : Finset ι) (A : ι → Set α) (hA : ∀ i ∈ I, MeasurableSet (A i)) :
    (∫ x, ((labelsAt I A x).card : ℝ) ∂μ) = ∑ i ∈ I, μ.real (A i) := by
  simp_rw [cast_card_labelsAt]
  rw [integral_finsetSum I (f := fun i ↦ (A i).indicator (1 : α → ℝ))
    (fun i hi ↦ (integrable_const (1 : ℝ)).indicator (hA i hi))]
  exact Finset.sum_congr rfl fun i hi ↦ integral_indicator_one (hA i hi)

end Counts

/-- Full slope chart with intercept restricted to the closed band `[-B,B]`. -/
def interceptBand (B : ℝ) : Set GraphLine := Prod.snd ⁻¹' Icc (-B) B

theorem measurableSet_interceptBand (B : ℝ) : MeasurableSet (interceptBand B) :=
  measurable_snd measurableSet_Icc

/-- Centers for which `ℓ` has rooted intercept in `[-B,B]`. -/
def strip (B : ℝ) (ℓ : GraphLine) : Set Plane := (fun c ↦ rootLine c ℓ) ⁻¹' interceptBand B

theorem mem_strip {B : ℝ} {c : Plane} {ℓ : GraphLine} :
    c ∈ strip B ℓ ↔ |ℓ.2 + ℓ.1 * c.1 - c.2| ≤ B := abs_le.symm

/-- At fixed first coordinate the second coordinate is a translated reflection of the
Lebesgue line. Hence `(u,v) ↦ (u,b+m*u-v)` preserves product Lebesgue measure. -/
theorem measurePreserving_intercept (ℓ : GraphLine) :
    MeasurePreserving (fun c : Plane ↦ (c.1, (rootLine c ℓ).2)) volume volume := by
  rw [Measure.volume_eq_prod]
  apply (MeasurePreserving.id (volume : Measure ℝ)).skew_product
    (g := fun u v : ℝ ↦ ℓ.2 + ℓ.1 * u - v)
  · change Measurable (fun c : Plane ↦ ℓ.2 + ℓ.1 * c.1 - c.2); fun_prop
  · exact ae_of_all _ fun u ↦ (volume.measurePreserving_sub_left (ℓ.2 + ℓ.1 * u)).map_eq

/-- A slope-independent strip bound with the sharp rectangle constant. -/
theorem volumeReal_square_inter_strip_le {R B : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) (ℓ : GraphLine) :
    volume.real (square R 0 ∩ strip B ℓ) ≤ (2 * R) * (2 * B) := by
  let T : Plane → Plane := fun c ↦ (c.1, (rootLine c ℓ).2)
  let D : Set Plane := Icc (-R) R ×ˢ Icc (-B) B
  have hD : MeasurableSet D := measurableSet_Icc.prod measurableSet_Icc
  have hDc : IsCompact D := isCompact_Icc.prod isCompact_Icc
  have hT : MeasurePreserving T volume volume := measurePreserving_intercept ℓ
  have hsub : square R 0 ∩ strip B ℓ ⊆ T ⁻¹' D := by
    rintro c ⟨hs, hb⟩
    rw [square_zero] at hs
    exact ⟨hs.1, hb⟩
  calc
    _ ≤ volume.real (T ⁻¹' D) := measureReal_mono hsub (by
      rw [hT.measure_preimage hD.nullMeasurableSet]; exact hDc.measure_ne_top)
    _ = volume.real D := hT.measureReal_preimage hD.nullMeasurableSet
    _ = _ := by
      rw [Measure.volume_eq_prod, measureReal_prod_prod,
        Real.volume_real_Icc_of_le (by linarith : -R ≤ R),
        Real.volume_real_Icc_of_le (by linarith : -B ≤ B)]; ring

theorem squareLaw_strip_le {R B : ℝ} (hR : 0 < R) (hB : 0 ≤ B) (ℓ : GraphLine) :
    (squareLaw R : Measure Plane).real (strip B ℓ) ≤ B / R := by
  rw [squareLaw_real hR]
  calc
    _ ≤ ((2 * R) * (2 * B)) / (2 * R) ^ 2 :=
      div_le_div_of_nonneg_right (volumeReal_square_inter_strip_le hR.le hB ℓ) (sq_nonneg _)
    _ = _ := by field_simp

/-- Labels whose rooted graph line belongs to `K`. -/
def linesIn {ι : Type*} (I : Finset ι) (line : ι → GraphLine) (K : Set GraphLine) (c : Plane) : Finset ι :=
  labelsAt I (fun i ↦ (fun z ↦ rootLine z (line i)) ⁻¹' K) c

@[simp] theorem mem_linesIn {ι : Type*} {I : Finset ι} {line : ι → GraphLine}
    {K : Set GraphLine} {c : Plane} {i : ι} :
    i ∈ linesIn I line K c ↔ i ∈ I ∧ rootLine c (line i) ∈ K := mem_labelsAt

/-- Any Borel test region inside the intercept band (e.g. a compact slope-intercept
rectangle, or the entire band) has first moment at most `#I * B/R`. -/
theorem integral_card_linesIn_le {ι : Type*} (I : Finset ι) (line : ι → GraphLine)
    {R B : ℝ} (hR : 0 < R) (hB : 0 ≤ B) {K : Set GraphLine} (hK : MeasurableSet K)
    (hKB : K ⊆ interceptBand B) :
    (∫ c, ((linesIn I line K c).card : ℝ) ∂(squareLaw R)) ≤ I.card * (B / R) := by
  unfold linesIn
  rw [integral_card_labelsAt _ _ _ (fun i _ ↦ (continuous_rootLine_center (line i)).measurable hK)]
  calc
    _ ≤ ∑ _i ∈ I, B / R := Finset.sum_le_sum fun i _ ↦
      (measureReal_mono (preimage_mono hKB)).trans (squareLaw_strip_le hR hB (line i))
    _ = _ := by simp

/-- Linear-size families have uniform first moments: the constant is exactly `C` for
an intercept band of radius `B`. No bound on the slopes or intercepts of the input. -/
theorem integral_card_linesIn_le_of_card {ι : Type*} (I : Finset ι) (line : ι → GraphLine)
    {R B C : ℝ} (hR : 0 < R) (hB : 0 ≤ B) (hI : (I.card : ℝ) ≤ C * R)
    {K : Set GraphLine} (hK : MeasurableSet K) (hKB : K ⊆ interceptBand B) :
    (∫ c, ((linesIn I line K c).card : ℝ) ∂(squareLaw R)) ≤ C * B := by
  calc
    _ ≤ I.card * (B / R) := integral_card_linesIn_le I line hR hB hK hKB
    _ ≤ (C * R) * (B / R) := mul_le_mul_of_nonneg_right hI (div_nonneg hB hR.le)
    _ = _ := by field_simp

/-- In particular the carrier of the test is compact for compact slope sets. -/
theorem integral_card_compactBand_le {ι : Type*} (I : Finset ι) (line : ι → GraphLine)
    {R L C : ℝ} (hR : 0 < R) (hL : 0 ≤ L) (hI : (I.card : ℝ) ≤ C * R)
    {S : Set ℝ} (hS : IsCompact S) :
    (∫ c, ((linesIn I line (S ×ˢ Icc (-L) L) c).card : ℝ) ∂(squareLaw R)) ≤ C * L :=
  integral_card_linesIn_le_of_card I line hR hL hI (hS.prod isCompact_Icc).measurableSet
    (fun _ h ↦ h.2)

/-- Markov tail bound under the *same* sampling law, for use with compact-window cutoffs. -/
theorem squareLaw_lineCount_tail_le {ι : Type*} (I : Finset ι) (line : ι → GraphLine)
    {R B C t : ℝ} (hR : 0 < R) (hB : 0 ≤ B) (hI : (I.card : ℝ) ≤ C * R) (ht : 0 < t)
    {K : Set GraphLine} (hK : MeasurableSet K) (hKB : K ⊆ interceptBand B) :
    (squareLaw R : Measure Plane).real {c | t ≤ ((linesIn I line K c).card : ℝ)} ≤ C * B / t := by
  apply (le_div_iff₀ ht).2
  rw [mul_comm]
  apply (mul_meas_ge_le_integral_of_nonneg (f := fun c ↦ ((linesIn I line K c).card : ℝ))
    (ae_of_all _ (fun _ ↦ Nat.cast_nonneg _))
    (integrable_card_labelsAt _ I _ (fun i _ ↦ (continuous_rootLine_center (line i)).measurable hK)) t).trans
  exact integral_card_linesIn_le_of_card I line hR hB hI hK hKB

/-- Counts can also mix the two graph charts label-by-label, so vertical lines need not be omitted.
Use `swapXY i = true` for a label written `x = m*y + b`, including `m = 0` for a vertical line. -/
theorem integral_card_mixedCharts_le {ι : Type*} (I : Finset ι) (line : ι → GraphLine) (swapXY : ι → Bool)
    {R B C : ℝ} (hR : 0 < R) (hB : 0 ≤ B) (hI : (I.card : ℝ) ≤ C * R)
    {K : Set GraphLine} (hK : MeasurableSet K) (hKB : K ⊆ interceptBand B) :
    (∫ c, ((labelsAt I (fun i ↦ {v | rootLine (axes (swapXY i) v) (line i) ∈ K}) c).card : ℝ)
      ∂(squareLaw R)) ≤ C * B := by
  let A := fun i ↦ (fun c ↦ rootLine c (line i)) ⁻¹' K
  have hA (i : ι) : MeasurableSet (A i) := (continuous_rootLine_center (line i)).measurable hK
  have hT (i : ι) := measurePreserving_axes_squareLaw hR (swapXY i)
  change (∫ c, ((labelsAt I (fun i ↦ axes (swapXY i) ⁻¹' A i) c).card : ℝ) ∂(squareLaw R)) ≤ _
  rw [integral_card_labelsAt _ _ _ (fun i _ ↦ (hT i).measurable (hA i))]
  simp_rw [(hT _).measureReal_preimage (hA _).nullMeasurableSet]
  have hsum := integral_card_labelsAt (squareLaw R : Measure Plane) I A (fun i _ ↦ hA i)
  rw [← hsum]
  exact integral_card_linesIn_le_of_card I line hR hB hI hK hKB

/-- All graph lines meeting the physical root square (not an intercept test by definition). -/
def meetingSquare (L : ℝ) : Set GraphLine := {ℓ | ∃ p ∈ square L 0, OnLine ℓ p}

theorem isClosed_meetingSquare (L : ℝ) : IsClosed (meetingSquare L) := by
  let W := square L 0
  let : CompactSpace W := isCompact_iff_compactSpace.mp (isCompact_square L 0)
  let D : Set (GraphLine × W) := {z | OnLine z.1 (z.2 : Plane)}
  have hD : IsClosed D := isClosed_eq (by fun_prop) (by fun_prop)
  have heq : meetingSquare L = Prod.fst '' D := by
    ext ℓ
    constructor
    · rintro ⟨p, hp, hℓ⟩; exact ⟨(ℓ, ⟨p, hp⟩), hℓ, rfl⟩
    · rintro ⟨⟨ℓ, p⟩, h, rfl⟩; exact ⟨p, p.2, h⟩
  rw [heq]
  exact isClosedMap_fst_of_compactSpace D hD

theorem mem_interceptBand_of_meetingSquare {M L : ℝ} {ℓ : GraphLine}
    (hm : |ℓ.1| ≤ M) (hℓ : ℓ ∈ meetingSquare L) : ℓ ∈ interceptBand ((1 + M) * L) := by
  obtain ⟨p, hp, he⟩ := hℓ
  rw [square_zero] at hp
  have hx : |p.1| ≤ L := abs_le.mpr hp.1
  have hy : |p.2| ≤ L := abs_le.mpr hp.2
  apply abs_le.mp
  calc
    |ℓ.2| = |p.2 - ℓ.1 * p.1| := by rw [he, add_sub_cancel_left]
    _ ≤ |p.2| + |ℓ.1 * p.1| := abs_sub _ _
    _ ≤ L + M * L := by
      rw [abs_mul]; exact add_le_add hy (mul_le_mul hm hx (abs_nonneg _) ((abs_nonneg _).trans hm))
    _ = _ := by ring

/-- With bounded slopes, a local *physical* square sees at most `C*(1+M)*L` lines
in expectation. There is no assumption about how these lines meet one another. -/
theorem integral_card_meetingSquare_le {ι : Type*} (I : Finset ι) (line : ι → GraphLine)
    {R L C M : ℝ} (hR : 0 < R) (hL : 0 ≤ L) (hM : 0 ≤ M) (hm : ∀ i ∈ I, |(line i).1| ≤ M)
    (hI : (I.card : ℝ) ≤ C * R) :
    (∫ c, ((linesIn I line (meetingSquare L) c).card : ℝ) ∂(squareLaw R)) ≤ C * ((1 + M) * L) := by
  let K : Set GraphLine := meetingSquare L ∩ Prod.fst ⁻¹' Icc (-M) M
  have heq (c : Plane) : linesIn I line (meetingSquare L) c = linesIn I line K c := by
    ext i
    simp only [linesIn, mem_labelsAt, mem_preimage, K, mem_inter_iff]
    exact ⟨fun ⟨hi, ht⟩ ↦ ⟨hi, ht, abs_le.mp (hm i hi)⟩, fun h ↦ ⟨h.1, h.2.1⟩⟩
  simp_rw [heq]
  exact integral_card_linesIn_le_of_card I line hR (by positivity) hI
    ((isClosed_meetingSquare L).measurableSet.inter (measurable_fst measurableSet_Icc))
    (fun _ h ↦ mem_interceptBand_of_meetingSquare (abs_le.mpr h.2) h.1)

section Marks

variable {τ : Type*}

/-- Mark labels lying in the radius-`L` closed square after rooting at `c`. -/
def marksIn (E : Finset τ) (pos : τ → Plane) (L : ℝ) (c : Plane) : Finset τ :=
  labelsAt E (fun i ↦ square L (pos i)) c

theorem mem_marksIn {E : Finset τ} {pos : τ → Plane} {L : ℝ} {c : Plane} {i : τ} :
    i ∈ marksIn E pos L c ↔ i ∈ E ∧ pos i - c ∈ square L 0 := by
  rw [marksIn, mem_labelsAt, sub_mem_square_zero_iff]

/-- The event in center space that some designated position is in the rooted closed window. -/
def markHit (E : Finset τ) (pos : τ → Plane) (L : ℝ) : Set Plane :=
  {c | ∃ i ∈ E, pos i - c ∈ square L 0}

theorem markHit_eq_union (E : Finset τ) (pos : τ → Plane) (r : ℝ) :
    markHit E pos r = ⋃ i ∈ E, square r (pos i) := by
  ext c; simp only [markHit, mem_ofPred_eq, mem_iUnion, sub_mem_square_zero_iff, exists_prop]

theorem isCompact_markHit (E : Finset τ) (pos : τ → Plane) (r : ℝ) : IsCompact (markHit E pos r) := by
  rw [markHit_eq_union]; exact E.finite_toSet.isCompact_biUnion fun i _ ↦ isCompact_square _ _

theorem markHit_mono {E F : Finset τ} {pos : τ → Plane} {r L : ℝ} (hEF : E ⊆ F) (hrL : r ≤ L) :
    markHit E pos r ⊆ markHit F pos L := by
  rintro c ⟨i, hi, hp⟩
  refine ⟨i, hEF hi, ?_⟩
  rw [square_eq_closedBall] at hp ⊢
  exact Metric.closedBall_subset_closedBall hrL hp

/-- Separation in the max metric between different labels of `E`. Strict `2*r` is used
so even *closed* radius-`r` neighborhoods are disjoint. -/
def SeparatedAt (E : Finset τ) (pos : τ → Plane) (r : ℝ) : Prop :=
  (E : Set τ).Pairwise fun i j ↦ 2 * r < dist (pos i) (pos j)

theorem SeparatedAt.disjoint {E : Finset τ} {pos : τ → Plane} {r : ℝ}
    (hs : SeparatedAt E pos r) : (E : Set τ).PairwiseDisjoint (fun i ↦ square r (pos i)) := by
  intro i hi j hj hne
  change Disjoint (square r (pos i)) (square r (pos j))
  rw [square_eq_closedBall, square_eq_closedBall]
  exact Metric.closedBall_disjoint_closedBall (by simpa [two_mul] using hs hi hj hne)

theorem square_subset_of_mem {L r : ℝ} {p c : Plane} (hp : p ∈ square L c) :
    square r p ⊆ square (L + r) c := by
  rw [square_eq_closedBall, Metric.mem_closedBall] at hp
  rw [square_eq_closedBall, square_eq_closedBall]
  exact Metric.closedBall_subset_closedBall' (by linarith)

theorem square_subset_of_inner {R r : ℝ} {p : Plane} (hp : p ∈ square (R - r) 0) :
    square r p ⊆ square R 0 := by simpa using square_subset_of_mem (r := r) hp

/-- The (unnormalized) area of the hit event, via genuinely disjoint neighborhoods. -/
theorem volumeReal_markHit {E : Finset τ} {pos : τ → Plane} {r : ℝ} (hr : 0 ≤ r)
    (hs : SeparatedAt E pos r) : volume.real (markHit E pos r) = E.card * (2 * r) ^ 2 := by
  rw [markHit_eq_union, measureReal_biUnion_finset hs.disjoint
    (fun i _ ↦ measurableSet_square r (pos i)) (fun i _ ↦ (isCompact_square r (pos i)).measure_ne_top)]
  simp [volumeReal_square hr]

/-- Exact probability for a single designated inner mark. -/
theorem squareLaw_inner_square {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r) {p : Plane}
    (hp : p ∈ square (R - r) 0) : (squareLaw R : Measure Plane).real (square r p) = (r / R) ^ 2 := by
  rw [squareLaw_real hR, inter_eq_right.mpr (square_subset_of_inner hp), volumeReal_square hr]
  field_simp

/-- Exact expectation for inner marks; this identity does not require separation. -/
theorem integral_card_marksIn (E : Finset τ) (pos : τ → Plane) {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r)
    (hin : ∀ i ∈ E, pos i ∈ square (R - r) 0) :
    (∫ c, ((marksIn E pos r c).card : ℝ) ∂(squareLaw R)) = E.card * (r / R) ^ 2 := by
  unfold marksIn
  rw [integral_card_labelsAt _ _ _ (fun _ _ ↦ measurableSet_square _ _)]
  rw [Finset.sum_congr rfl (fun i hi ↦ squareLaw_inner_square hR hr (hin i hi))]
  simp

/-- All inner neighborhoods are in the sampling square, so their full disjoint area counts. -/
theorem squareLaw_markHit {E : Finset τ} {pos : τ → Plane} {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r)
    (hin : ∀ i ∈ E, pos i ∈ square (R - r) 0) (hs : SeparatedAt E pos r) :
    (squareLaw R : Measure Plane).real (markHit E pos r) = E.card * (r / R) ^ 2 := by
  rw [markHit_eq_union, measureReal_biUnion_finset hs.disjoint (fun _ _ ↦ measurableSet_square _ _),
    Finset.sum_congr rfl (fun i hi ↦ squareLaw_inner_square hR hr (hin i hi))]
  simp

/-- A quadratic lower bound on the number of separated inner marks yields a lower
bound *independent of `R`* on the probability of seeing a mark in `Q_r`. -/
theorem le_squareLaw_markHit {E : Finset τ} {pos : τ → Plane} {R r κ : ℝ} (hR : 0 < R) (hr : 0 ≤ r)
    (hE : κ * R ^ 2 ≤ E.card) (hin : ∀ i ∈ E, pos i ∈ square (R - r) 0) (hs : SeparatedAt E pos r) :
    κ * r ^ 2 ≤ (squareLaw R : Measure Plane).real (markHit E pos r) := by
  rw [squareLaw_markHit hR hr hin hs]
  calc
    _ = (κ * R ^ 2) * (r / R) ^ 2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hE (sq_nonneg _)

theorem squareLaw_markHit_pos {E : Finset τ} {pos : τ → Plane} {R r κ : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hκ : 0 < κ) (hE : κ * R ^ 2 ≤ E.card)
    (hin : ∀ i ∈ E, pos i ∈ square (R - r) 0) (hs : SeparatedAt E pos r) :
    0 < (squareLaw R : Measure Plane).real (markHit E pos r) :=
  lt_of_lt_of_le (by positivity) (le_squareLaw_markHit hR hr.le hE hin hs)

/-- Packing is pointwise for **every** center and every physical test radius. No inner
square or sampling law enters this estimate. -/
theorem card_marksIn_le {E : Finset τ} {pos : τ → Plane} {r : ℝ} (hr : 0 < r)
    (hs : SeparatedAt E pos r) (c : Plane) {L : ℝ} (hL : 0 ≤ L) :
    ((marksIn E pos L c).card : ℝ) ≤ ((L + r) / r) ^ 2 := by
  let F := marksIn E pos L c
  have hsep : SeparatedAt F pos r := fun _ hi _ hj hij ↦
    hs (mem_marksIn.mp hi).1 (mem_marksIn.mp hj).1 hij
  have hsub : markHit F pos r ⊆ square (L + r) c := by
    rw [markHit_eq_union]
    apply iUnion₂_subset
    intro i hi
    have hc := (mem_labelsAt.mp hi).2
    have hp : pos i ∈ square L c := by
      rw [square_eq_closedBall] at hc ⊢; exact Metric.mem_closedBall_comm.mp hc
    exact square_subset_of_mem hp
  have harea := measureReal_mono hsub ((isCompact_square (L + r) c).measure_ne_top (μ := volume))
  rw [volumeReal_markHit hr.le hsep, volumeReal_square (add_nonneg hL hr.le)] at harea
  change (F.card : ℝ) ≤ _
  rw [div_pow, le_div_iff₀ (by positivity : 0 < r ^ 2)]
  nlinarith

end Marks

/-- A weak separation threshold `s > 0` allows closed neighborhoods of radius `s/3`. -/
theorem separatedAt_third {τ : Type*} {E : Finset τ} {pos : τ → Plane} {s : ℝ} (hs : 0 < s)
    (hsep : (E : Set τ).Pairwise fun i j ↦ s ≤ dist (pos i) (pos j)) : SeparatedAt E pos (s / 3) :=
  fun _ hi _ hj hij ↦ lt_of_lt_of_le (by linarith) (hsep hi hj hij)

/-- Joint finite-patch endpoint. The same random root is used for all lines and events.
For a uniform weak separation `s`, use the fixed closed radius `s/3`, giving the positive
probability floor `κ*(s/3)^2`. Every hit is an actual designated event with four distinct
incident lines of the rooted family (`FourEvent.root`), not just a surrogate position. -/
theorem fourEvent_window_bounds {ι τ : Type*} [Fintype ι] (line : ι → GraphLine)
    (E : Finset τ) (event : τ → FourEvent line) {R s C κ : ℝ}
    (hR : 0 < R) (hs : 0 < s) (hκ : 0 < κ)
    (hI : (Fintype.card ι : ℝ) ≤ C * R) (hE : κ * R ^ 2 ≤ E.card)
    (hin : ∀ i ∈ E, (event i).pos ∈ square (R - s / 3) 0)
    (hsep : (E : Set τ).Pairwise fun i j ↦ s ≤ dist (event i).pos (event j).pos) :
    (∀ L : ℝ, 0 ≤ L → ∀ S : Set ℝ, IsCompact S →
      (∫ c, ((linesIn Finset.univ line (S ×ˢ Icc (-L) L) c).card : ℝ) ∂(squareLaw R)) ≤ C * L) ∧
    0 < κ * (s / 3) ^ 2 ∧
    κ * (s / 3) ^ 2 ≤ (squareLaw R : Measure Plane).real
      {c | ∃ i ∈ E, ((event i).root c).pos ∈ square (s / 3) 0} ∧
    ∀ (c : Plane) (L : ℝ), 0 ≤ L →
      ((marksIn E (fun i ↦ (event i).pos) L c).card : ℝ) ≤ ((L + s / 3) / (s / 3)) ^ 2 := by
  have hsep' := separatedAt_third (pos := fun i ↦ (event i).pos) hs hsep
  exact ⟨fun _ hL _ hS ↦ integral_card_compactBand_le _ line hR hL (by simpa using hI) hS,
    by positivity, le_squareLaw_markHit hR (by positivity) hE hin hsep',
    fun c _ hL ↦ card_marksIn_le (by positivity) hsep' c hL⟩

#print axioms measurePreserving_neg_squareLaw
#print axioms FourEvent.root
#print axioms volumeReal_square_inter_strip_le
#print axioms integral_card_compactBand_le
#print axioms squareLaw_lineCount_tail_le
#print axioms integral_card_mixedCharts_le
#print axioms integral_card_meetingSquare_le
#print axioms integral_card_marksIn
#print axioms squareLaw_markHit
#print axioms card_marksIn_le
#print axioms fourEvent_window_bounds

end StationaryFiniteAPI9.FiniteWindow
