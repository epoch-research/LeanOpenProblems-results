import Submission.WindowClip25
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Finite coordinate tests for the width-scaled camera model

`coordRow` has three blocks, with one row per lift coordinate in each block.
`rowSum` uses only labels in a given finite window; it never enumerates the ambient
label type. `widthRow` scales the **whole** second component of `WindowClip25.model`.
The tests instead use a unit second-coordinate row. These conventions are equivalent
at nonzero width, by rescaling the second linear functional alone.
-/

namespace Erdos101.ModelRows25

open Erdos101.WindowGeom25 Erdos101.WindowClip25 Erdos101.ModelResidual

noncomputable section

universe v
variable {I E J K : Type*} {V : Type v} [AddCommGroup V] [Module ℝ V]

/-- The three parameter blocks `(L,H,N)` of the camera. -/
inductive Block | L | H | N deriving DecidableEq

instance : Fintype Block := ⟨{.L, .H, .N}, fun s => by cases s <;> simp⟩

abbrev Test (J : Type*) := Block × J
abbrev Row (I : Type*) := I → ℝ × ℝ

theorem card_test [Fintype J] : Fintype.card (Test J) = 3 * Fintype.card J := by
  rw [Fintype.card_prod]; rfl

/-- Pair data against one coefficient row on exactly the retained roster. -/
def rowSum (W : Finset I) (z r : Row I) : ℝ :=
  ∑ i ∈ W, ((z i).1 * (r i).1 + (z i).2 * (r i).2)

/-- The three tests for coordinate `j` are `qᵢⱼ` times `(1,0)`, `(0,1)`, `(mᵢ,bᵢ/R)`. -/
def coordRow (m b : I → ℝ) (q : I → J → ℝ) (R : ℝ) : Test J → Row I
  | (.L, j), i => (q i j, 0)
  | (.H, j), i => (0, q i j)
  | (.N, j), i => (m i * q i j, (b i / R) * q i j)

def RowsZero (W : Finset I) (z : Row I) (m b : I → ℝ) (q : I → J → ℝ) (R : ℝ) : Prop :=
  ∀ t : Test J, rowSum W z (coordRow m b q R t) = 0

/-- A finite active subtype roster may be pushed into its ambient name type;
no choice or default values on inactive labels enter the pairing. -/
theorem rowSum_map {I' : Type*} (e : I ↪ I') (W : Finset I) (z r : Row I') :
    rowSum (W.map e) z r = rowSum W (z ∘ e) (r ∘ e) := by simp [rowSum]

theorem rowsZero_map {I' : Type*} (e : I ↪ I') (W : Finset I) (z : Row I')
    (m b : I' → ℝ) (q : I' → J → ℝ) (R : ℝ) :
    RowsZero (W.map e) z m b q R ↔ RowsZero W (z ∘ e) (m ∘ e) (b ∘ e) (q ∘ e) R := by
  unfold RowsZero; apply forall_congr'; rintro ⟨s, j⟩
  rw [rowSum_map]; cases s <;> rfl

/-- A test expressed in the chart with offset `b/R`; its second functional is free. -/
def testRow (m b : I → ℝ) (Q : I → V) (R : ℝ) (p : Params V) : Row I := fun i =>
  (p.1 (Q i) + m i * p.2.2 (Q i), p.2.1 (Q i) + (b i / R) * p.2.2 (Q i))

/-- The actual scaled observation of an *unscaled* model parameter `(L,H,N)`.
In particular the `H` term as well as the `bN` term is divided by the width. -/
def widthRow (m b : I → ℝ) (Q : I → V) (R : ℝ) (p : Params V) : Row I := fun i =>
  (p.1 (Q i) + m i * p.2.2 (Q i), p.2.1 (Q i) / R + (b i / R) * p.2.2 (Q i))

section Algebra

variable (W : Finset I) (z : Row I) (m b : I → ℝ) (Q : I → V) (R : ℝ)

/-- The scalar weight on `Q i` in each of the three vector moments. -/
private def coeff : Block → I → ℝ
  | .L, i => (z i).1
  | .H, i => (z i).2
  | .N, i => (z i).1 * m i + (z i).2 * (b i / R)

private def moment (s : Block) : V := ∑ i ∈ W, coeff z m b R s i • Q i

private theorem rowSum_coord (C : V →ₗ[ℝ] (J → ℝ)) (s : Block) (j : J) :
    rowSum W z (coordRow m b (fun i => C (Q i)) R (s, j)) =
      C (moment W z m b Q R s) j := by
  simp only [rowSum, moment, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  cases s <;> simp [coordRow, coeff]
  ring

private theorem rowSum_test (p : Params V) : rowSum W z (testRow m b Q R p) =
    p.1 (moment W z m b Q R .L) + p.2.1 (moment W z m b Q R .H) +
      p.2.2 (moment W z m b Q R .N) := by
  simp only [rowSum, moment, map_sum, map_smul, smul_eq_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  dsimp [testRow, coeff]; ring

private def inBlock (ℓ : Module.Dual ℝ V) : Block → Params V
  | .L => (ℓ, 0, 0)
  | .H => (0, ℓ, 0)
  | .N => (0, 0, ℓ)

private theorem coordRow_eq_test (C : V →ₗ[ℝ] (J → ℝ)) (s : Block) (j : J) :
    coordRow m b (fun i => C (Q i)) R (s, j) =
      testRow m b Q R (inBlock ((LinearMap.proj j).comp C) s) := by
  funext i
  cases s <;> simp [coordRow, testRow, inBlock]

/-- Pulling tests back to the original dual does not require an injective chart. -/
theorem rowsZero_of_test (C : V →ₗ[ℝ] (J → ℝ))
    (h : ∀ p, rowSum W z (testRow m b Q R p) = 0) :
    RowsZero W z m b (fun i => C (Q i)) R := by
  rintro ⟨s, j⟩
  rw [coordRow_eq_test m b Q R C]
  exact h _

/-- Testing the coordinates of any injective linear readout detects all three
vector moments, hence tests against *all* dual parameters. No rank condition on
`Q` on or off `W`, no independence condition on the rows, and no finiteness of `I`. -/
theorem rowsZero_iff_test (C : V →ₗ[ℝ] (J → ℝ)) (hC : Function.Injective C) :
    RowsZero W z m b (fun i => C (Q i)) R ↔ ∀ p, rowSum W z (testRow m b Q R p) = 0 := by
  constructor
  · intro h p
    have hm (s : Block) : moment W z m b Q R s = 0 := by
      apply hC
      ext j
      rw [← rowSum_coord W z m b Q R C, map_zero]
      exact h (s, j)
    simp [rowSum_test, hm]
  · exact rowsZero_of_test W z m b Q R C

/-- In particular the three blocks remain zero when the lift is replaced by `A ∘ Q`.
The new coordinate tests may be redundant, or even all zero. -/
theorem rowsZero_rechart (C : V →ₗ[ℝ] (J → ℝ)) (hC : Function.Injective C)
    (h : RowsZero W z m b (fun i => C (Q i)) R) (A : V →ₗ[ℝ] (K → ℝ)) :
    RowsZero W z m b (fun i => A (Q i)) R :=
  rowsZero_of_test W z m b Q R A ((rowsZero_iff_test W z m b Q R C hC).1 h)

/-- Null tests push forward along *any* linear rechart, not only isomorphisms.
`A` may be chosen after the sample and the width have been fixed. -/
theorem rechart_of_rowsZero (C : V →ₗ[ℝ] (J → ℝ)) (hC : Function.Injective C)
    (h : RowsZero W z m b (fun i => C (Q i)) R)
    {V' : Type*} [AddCommGroup V'] [Module ℝ V'] (A : V →ₗ[ℝ] V') (p : Params V') :
    rowSum W z (testRow m b (fun i => A (Q i)) R p) = 0 :=
  (rowsZero_iff_test W z m b Q R C hC).1 h (p.1.comp A, p.2.1.comp A, p.2.2.comp A)

/-- Conversely, all rechart tests include the identity chart. An individual
non-injective `A` need not detect the original model. -/
theorem rowsZero_iff_all_recharts (C : V →ₗ[ℝ] (J → ℝ)) (hC : Function.Injective C) :
    RowsZero W z m b (fun i => C (Q i)) R ↔
    ∀ (V' : Type v) [AddCommGroup V'] [Module ℝ V'] (A : V →ₗ[ℝ] V') (p : Params V'),
      rowSum W z (testRow m b (fun i => A (Q i)) R p) = 0 := by
  constructor
  · intro h V' _ _ A p
    exact rechart_of_rowsZero W z m b Q R C hC h A p
  · intro h
    exact (rowsZero_iff_test W z m b Q R C hC).2 (fun p => h V LinearMap.id p)

/-- The two second-parameter conventions have the same tests at nonzero width. -/
theorem all_width_iff_test (hR : R ≠ 0) :
    (∀ p, rowSum W z (widthRow m b Q R p) = 0) ↔ ∀ p, rowSum W z (testRow m b Q R p) = 0 := by
  constructor
  · intro h p
    have he : testRow m b Q R p = widthRow m b Q R (p.1, R • p.2.1, p.2.2) := by
      funext i; simp [widthRow, testRow, hR]
    rw [he]; apply h
  · intro h p
    have he : widthRow m b Q R p = testRow m b Q R (p.1, R⁻¹ • p.2.1, p.2.2) := by
      funext i; simp [widthRow, testRow, div_eq_inv_mul]
    rw [he]; apply h

/-- Coordinate tests are equivalent to orthogonality to the exact width-scaled model. -/
theorem rowsZero_iff_width (C : V →ₗ[ℝ] (J → ℝ)) (hC : Function.Injective C) (hR : R ≠ 0) :
    RowsZero W z m b (fun i => C (Q i)) R ↔ ∀ p, rowSum W z (widthRow m b Q R p) = 0 :=
  (rowsZero_iff_test W z m b Q R C hC).trans (all_width_iff_test W z m b Q R hR).symm

end Algebra

section Model

variable (G : Geometry I E) (Q : I → V) (W : Finset I) (z : Row I) (R : ℝ)

/-- Comparison with the actual `scaledArray` used for projection in ModelResidual. -/
theorem widthRow_eq_scaledArray (p : Params V) (i : W) :
    widthRow G.m G.b Q R p i = scaledArray W R (model G Q p) i := by
  rw [scaledArray_apply]
  refine Prod.ext rfl ?_
  change _ / R + _ / R * _ = (_ + _ * _) / R
  ring

/-- Literal right-hand side of `ArraySpec.orthogonal` for `WindowClip25.model`,
with a full-label array restricted to `W`. -/
theorem rowsZero_iff_orthogonal (C : V →ₗ[ℝ] (J → ℝ)) (hC : Function.Injective C) (hR : R ≠ 0) :
    RowsZero W z G.m G.b (fun i => C (Q i)) R ↔ ∀ p : Params V,
      (∑ i : W, ((z i).1 * (model G Q p i).1 + (z i).2 * ((model G Q p i).2 / R))) = 0 := by
  rw [rowsZero_iff_width W z G.m G.b Q R C hC hR]
  apply forall_congr'
  intro p
  rw [rowSum, ← Finset.sum_coe_sort]
  simp only [widthRow_eq_scaledArray, scaledArray_apply]

/-- Three blocks with exactly `finrank ℝ V` columns apiece, without requiring a
coordinate description of `V` as input. Any supplied basis works via `rowsZero_iff_orthogonal`. -/
theorem finBasisRows_iff_orthogonal [FiniteDimensional ℝ V] (hR : R ≠ 0) :
    RowsZero W z G.m G.b (fun i => (Module.finBasis ℝ V).equivFun (Q i)) R ↔ ∀ p : Params V,
      (∑ i : W, ((z i).1 * (model G Q p i).1 + (z i).2 * ((model G Q p i).2 / R))) = 0 :=
  rowsZero_iff_orthogonal G Q W z R _ (Module.finBasis ℝ V).equivFun.injective hR

/-- Plain-coordinate API, in particular for `J = Fin d`. -/
theorem piRows_iff_orthogonal (q : I → J → ℝ) (hR : R ≠ 0) :
    RowsZero W z G.m G.b q R ↔ ∀ p : Params (J → ℝ),
      (∑ i : W, ((z i).1 * (model G q p i).1 + (z i).2 * ((model G q p i).2 / R))) = 0 :=
  rowsZero_iff_orthogonal G q W z R LinearMap.id (fun _ _ h => h) hR

/-- Direct consumer of the actual normalized window residual. Off-window values
of its zero extension are never used in the pairing. -/
theorem rowsZero_of_arraySpec {w : Row I} {u : W → ℝ × ℝ}
    (H : ArraySpec (model G Q) w W R u) (hR : R ≠ 0)
    (C : V →ₗ[ℝ] (J → ℝ)) :
    RowsZero W (extendArray W u) G.m G.b (fun i => C (Q i)) R := by
  apply rowsZero_of_test W _ G.m G.b Q R C
  intro p
  rw [rowSum, ← Finset.sum_coe_sort]
  simpa only [extend_mem _ _ (Subtype.coe_prop _), testRow, LinearMap.id_apply] using
    orthogonal_rechart G H hR (LinearMap.id : V →ₗ[ℝ] V) p

end Model

section Reads

variable {Ω : Type*} (W : Ω → Finset I) (m b : Ω → I → ℝ) (q : Ω → I → J → ℝ) (R : Ω → ℝ)

/-- Total finite-support reads, in selector argument order `test → sample → label → ℝ²`.
No dependent active-name types in the random data; values outside `W ω` are zero. -/
def rowRead (t : Test J) (ω : Ω) (i : I) : ℝ × ℝ :=
  open Classical in if i ∈ W ω then coordRow (m ω) (b ω) (q ω) (R ω) t i else 0

@[simp] theorem rowRead_mem (t : Test J) (ω : Ω) (i : I) (hi : i ∈ W ω) :
    rowRead W m b q R t ω i = coordRow (m ω) (b ω) (q ω) (R ω) t i := if_pos hi

@[simp] theorem rowRead_notMem (t : Test J) (ω : Ω) (i : I) (hi : i ∉ W ω) :
    rowRead W m b q R t ω i = 0 := if_neg hi

@[simp] theorem rowSum_rowRead (z : Row I) (t : Test J) (ω : Ω) :
    rowSum (W ω) z (rowRead W m b q R t ω) =
      rowSum (W ω) z (coordRow (m ω) (b ω) (q ω) (R ω) t) := by
  apply Finset.sum_congr rfl
  intro i hi; rw [rowRead_mem _ _ _ _ _ _ _ _ hi]

theorem rowRead_iff_rowsZero (z : Row I) (ω : Ω) :
    (∀ t, rowSum (W ω) z (rowRead W m b q R t ω) = 0) ↔
      RowsZero (W ω) z (m ω) (b ω) (q ω) (R ω) := by simp only [rowSum_rowRead, RowsZero]

end Reads

section Borel

variable {Ω : Type*} [MeasurableSpace Ω] {W : Ω → Finset I} {m b : Ω → I → ℝ}
  {q : Ω → I → J → ℝ} {R : Ω → ℝ}

/-- Coefficient reads use just multiplication and division of scalar observables. -/
theorem measurable_coordRow (hm : ∀ i, Measurable fun ω => m ω i)
    (hb : ∀ i, Measurable fun ω => b ω i) (hq : ∀ i j, Measurable fun ω => q ω i j)
    (hR : Measurable R) (t : Test J) (i : I) :
    Measurable fun ω => coordRow (m ω) (b ω) (q ω) (R ω) t i := by
  obtain ⟨s, j⟩ := t
  cases s with
  | L => exact (hq i j).prodMk measurable_const
  | H => exact measurable_const.prodMk (hq i j)
  | N => exact ((hm i).mul (hq i j)).prodMk (((hb i).div hR).mul (hq i j))

/-- Actual clipped/scaled row reads are Borel, not an assumption on an unspecified
family of rows. `Measurable W` is equivalent to measurability of the membership bits. -/
theorem measurable_rowRead (hW : Measurable W) (hm : ∀ i, Measurable fun ω => m ω i)
    (hb : ∀ i, Measurable fun ω => b ω i) (hq : ∀ i j, Measurable fun ω => q ω i j)
    (hR : Measurable R) (t : Test J) (i : I) : Measurable fun ω => rowRead W m b q R t ω i := by
  classical
  exact Measurable.ite (hW (measurableSet_mem_finset i)) (measurable_coordRow hm hb hq hR t i)
    measurable_const

/-- The same read at a measurably chosen name in any countable discrete label space. -/
theorem measurable_rowRead_at [Countable I] [MeasurableSpace I] [MeasurableSingletonClass I]
    (hW : Measurable W) (hm : ∀ i, Measurable fun ω => m ω i) (hb : ∀ i, Measurable fun ω => b ω i)
    (hq : ∀ i j, Measurable fun ω => q ω i j) (hR : Measurable R) (t : Test J)
    {name : Ω → I} (hn : Measurable name) : Measurable fun ω => rowRead W m b q R t ω (name ω) := by
  have h : Measurable fun x : Ω × I => rowRead W m b q R t x.1 x.2 :=
    measurable_from_prod_countable_left (measurable_rowRead hW hm hb hq hR t)
  exact h.comp (measurable_id.prodMk hn)

/-- Borel change of test coordinates, including width- or sample-dependent matrices.
Only entries on the fixed standard basis have to be read measurably. -/
theorem measurable_rechart_coord [Fintype J] {A : Ω → (J → ℝ) →ₗ[ℝ] (K → ℝ)}
    (hA : ∀ j k, Measurable fun ω => A ω ((Pi.basisFun ℝ J) j) k)
    (hq : ∀ i j, Measurable fun ω => q ω i j) (i : I) (k : K) :
    Measurable fun ω => A ω (q ω i) k := by
  have he (ω : Ω) : (∑ j, q ω i j * A ω ((Pi.basisFun ℝ J) j) k) = A ω (q ω i) k := by
    have h := congrArg (fun v => A ω v k) ((Pi.basisFun ℝ J).sum_repr (q ω i))
    simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.basisFun_repr] using h
  simp_rw [← he]
  exact Finset.univ.measurable_fun_sum fun j _ => (hq i j).mul (hA j k)

/-- For countable labels, freezing the random window on each of its countably many
possible values gives Borel finite sums. No measurable structure or enumeration on `I`. -/
theorem measurable_rowSum [Countable I] {z r : Ω → Row I} (hW : Measurable W)
    (hz : ∀ i, Measurable fun ω => z ω i) (hr : ∀ i, Measurable fun ω => r ω i) :
    Measurable fun ω => rowSum (W ω) (z ω) (r ω) := by
  have h : Measurable fun x : Ω × Finset I => rowSum x.2 (z x.1) (r x.1) := by
    apply measurable_from_prod_countable_left
    intro S
    exact S.measurable_fun_sum fun i _ =>
      ((hz i).fst.mul (hr i).fst).add ((hz i).snd.mul (hr i).snd)
  exact h.comp (measurable_id.prodMk hW)

/-- Joint Borel row-fit relation on the sample and the whole candidate array.
Works for any countable collection of rows, e.g. a sum of model and other tests. -/
theorem measurableSet_rowFit [Countable I] {T : Type*} [Countable T] {a : T → Ω → Row I}
    (hW : Measurable W) (ha : ∀ t i, Measurable fun ω => a t ω i) :
    MeasurableSet {x : Ω × Row I | ∀ t, rowSum (W x.1) x.2 (a t x.1) = 0} := by
  refine (Measurable.forall fun t => ?_).setOf
  exact (measurable_rowSum (hW.comp measurable_fst) (fun i => (measurable_pi_apply i).comp measurable_snd)
    (fun i => (ha t i).comp measurable_fst)).eq_const 0

/-- The *full* uncountable-parameter orthogonality field for the actual camera is
a Borel relation via an injective coordinate readout. Even the readout may depend
on the sample. Only its scalar values on `Q`, and the `m,b,W,R` data, are needed. -/
theorem measurableSet_chartOrthogonal [Countable I] [Countable J] {G : Ω → Geometry I E}
    {Q : Ω → I → V} {C : Ω → V →ₗ[ℝ] (J → ℝ)} (hC : ∀ ω, Function.Injective (C ω))
    (hW : Measurable W) (hm : ∀ i, Measurable fun ω => (G ω).m i)
    (hb : ∀ i, Measurable fun ω => (G ω).b i) (hq : ∀ i j, Measurable fun ω => C ω (Q ω i) j)
    (hR : Measurable R) (hn : ∀ ω, R ω ≠ 0) :
    MeasurableSet {x : Ω × Row I | ∀ p : Params V,
      (∑ i : W x.1, ((x.2 i).1 * (model (G x.1) (Q x.1) p i).1 +
        (x.2 i).2 * ((model (G x.1) (Q x.1) p i).2 / R x.1))) = 0} := by
  convert measurableSet_rowFit hW (measurable_rowRead hW hm hb hq hR) using 1
  ext ⟨ω, z⟩
  exact (rowsZero_iff_orthogonal (G ω) (Q ω) (W ω) z (R ω) (C ω) (hC ω) (hn ω)).symm.trans
    (rowRead_iff_rowsZero W (fun u => (G u).m) (fun u => (G u).b) (fun u i => C u (Q u i)) R z ω).symm

/-- The plain `J → ℝ` version needs only the given Borel coordinate reads. -/
theorem measurableSet_orthogonal [Countable I] [Countable J] {G : Ω → Geometry I E}
    (hW : Measurable W) (hm : ∀ i, Measurable fun ω => (G ω).m i)
    (hb : ∀ i, Measurable fun ω => (G ω).b i) (hq : ∀ i j, Measurable fun ω => q ω i j)
    (hR : Measurable R) (hn : ∀ ω, R ω ≠ 0) :
    MeasurableSet {x : Ω × Row I | ∀ p : Params (J → ℝ),
      (∑ i : W x.1, ((x.2 i).1 * (model (G x.1) (q x.1) p i).1 +
        (x.2 i).2 * ((model (G x.1) (q x.1) p i).2 / R x.1))) = 0} :=
  measurableSet_chartOrthogonal (C := fun _ => LinearMap.id) (fun _ _ _ h => h) hW hm hb hq hR hn

end Borel

end

end Erdos101.ModelRows25
