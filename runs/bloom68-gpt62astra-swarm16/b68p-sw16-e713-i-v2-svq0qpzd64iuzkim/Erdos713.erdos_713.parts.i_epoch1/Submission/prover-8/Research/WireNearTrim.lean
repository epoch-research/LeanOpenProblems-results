import Submission.Research.OrdinaryProfile
import Submission.Research.ChartFinite
import Submission.Research.FoldCount
import Submission.WireTransfer.Frame

/-!
# Near-full ordinary graphs as capped wire geometries

A near-full ordinary `C₄`-free graph on `q²` vertices admits an oriented
subrelation of adjacency. Its two degrees are capped by `q`, it retains the
density required by the chart estimates, and its *sum* of missing ordered
point-pair and line-pair counts is as small as prescribed. No symmetry is
required of the subrelation. Missing pairs here include isolated diagonals.
-/

namespace Erdos713.WireNearTrim

open FanoChart
open scoped Classical

/-- All the guarantees refer to the **same** trimmed relation `J`. -/
structure IsNearTrim {P : Type*} [Fintype P] (G : SimpleGraph P) (q : ℕ)
    (δ : ℝ) (J : P → P → Prop) : Prop where
  sub : J ≤ G.Adj
  noC4 : Trim.NoC4 J
  point_cap : ∀ p, Trim.degree J p ≤ q
  line_cap : ∀ l, Trim.degree (Trim.transpose J) l ≤ q
  missing : ((Trim.missingPairs J).card : ℝ) + (Trim.missingPairs (Trim.transpose J)).card ≤
    δ * (q : ℝ)^4
  retained : (1 - 1 / (2 : ℝ)^50) * (q : ℝ)^3 ≤ Trim.incidences J
  incidences_le : Trim.incidences J ≤ q^3

namespace IsNearTrim

variable {P : Type*} [Fintype P] {G : SimpleGraph P} {q : ℕ} {δ : ℝ}
  {J : P → P → Prop} (h : IsNearTrim G q δ J)

/-- Use the actual capped relation, with port numbers chosen by `Geometry.ofCapped`. -/
noncomputable def geometry : Geometry P P q :=
  Geometry.ofCapped J h.noC4 h.point_cap h.line_cap

@[simp] theorem geometry_I : h.geometry.I = J := rfl

include h in
/-- Trimming cannot introduce a loop, including when `J` is asymmetric. -/
theorem loopless (p : P) : ¬ J p p := fun hp ↦ (h.sub p p hp).ne rfl

end IsNearTrim

/-- Reserve a quadratic fraction `t²/64` for the initial deficit. The lower
bound on `x` absorbs the `x⁵` term in the squared trimming loss. -/
private theorem root_le {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t)
    (hlarge : 1 ≤ t^2 / 64 * x) :
    √(x^2 * (2 * x * (t^2 / 64 * x^3) + x^3)) ≤ t / 4 * x^3 := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  linarith only [mul_le_mul_of_nonneg_right hlarge (pow_nonneg hx 5),
    mul_nonneg (sq_nonneg t) (pow_nonneg hx 6)]

/-- Explicit scale version, valid on any label type of cardinality `q²`.
Take `η = t²/64` and require `η q ≥ 1`. -/
theorem exists_nearTrim_of_scale {P : Type*} [Fintype P] {q : ℕ}
    (hP : Fintype.card P = q^2) {t δ : ℝ} (ht : 0 ≤ t)
    (hsmall : t ≤ 1 / (2 : ℝ)^50) (hδ : 5*t ≤ δ)
    (hlarge : 1 ≤ t^2 / 64 * (q : ℝ)) (G : SimpleGraph P)
    (hC4 : (SimpleGraph.cycleGraph 4).Free G)
    (he : (1 - t^2 / 64) * (q : ℝ)^3 ≤ 2 * (G.edgeFinset.card : ℝ)) :
    ∃ J : P → P → Prop, IsNearTrim G q δ J := by
  have hx : 0 ≤ (q : ℝ) := Nat.cast_nonneg _
  have ht1 : t ≤ 1 := hsmall.trans (by norm_num)
  have hη : t^2 / 64 ≤ t / 2 := by
    linarith only [mul_le_mul_of_nonneg_left ht1 ht, ht]
  have hI := (OrdinaryProfile.c4Free_iff_noC4 G).mp hC4
  have hcount : (Trim.incidences G.Adj : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast OrdinaryProfile.incidences_adj G
  have hm : (q : ℝ)^3 - t^2 / 64 * (q : ℝ)^3 ≤ Trim.incidences G.Adj := by
    rw [hcount]; linarith only [he]
  obtain ⟨_, _, J, hJI, hJ, hp, hl, hret, hcap, hmp, hml⟩ :=
    Trim.trim hI hP hP hm
  have hkeep : (1 - t) * (q : ℝ)^3 ≤ Trim.incidences J := by
    linarith only [hret, root_le hx ht hlarge, mul_le_mul_of_nonneg_right hη (pow_nonneg hx 3)]
  refine ⟨J, hJI, hJ, hp, hl, ?_, ?_, hcap⟩
  · have hsum := (Nat.cast_le (α := ℝ)).mpr (add_le_add hmp hml)
    push_cast [Nat.cast_sub hcap] at hsum
    -- Each side misses at most `2q` times the actual deficit, plus `q³`.
    linarith only [hsum, mul_le_mul_of_nonneg_left hkeep hx,
      mul_le_mul_of_nonneg_right hlarge (pow_nonneg hx 3),
      mul_le_mul_of_nonneg_right hη (pow_nonneg hx 4),
      mul_le_mul_of_nonneg_right hδ (pow_nonneg hx 4)]
  · exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hsmall 1) (pow_nonneg hx 3)).trans hkeep

/-- Finite interface: both the input tolerance and cutoff are uniform in the
graph. In particular `q` need not be a prime power. -/
theorem exists_nearTrim {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ q : ℕ, N ≤ q → ∀ G : SimpleGraph (Fin (q^2)),
      (SimpleGraph.cycleGraph 4).Free G →
      (1 - η) * (q : ℝ)^3 ≤ 2 * (G.edgeFinset.card : ℝ) →
      ∃ J : Fin (q^2) → Fin (q^2) → Prop, IsNearTrim G q δ J := by
  let t := min (δ / 5) (1 / (2 : ℝ)^50)
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  let η := t^2 / 64
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨N, hN⟩ := exists_nat_ge (1 / η)
  refine ⟨η, hη, N, ?_⟩
  intro q hq G hC4 he
  have hlarge : 1 ≤ (q : ℝ) * η := (div_le_iff₀ hη).mp (hN.trans (by exact_mod_cast hq))
  apply exists_nearTrim_of_scale (Fintype.card_fin _) ht.le (min_le_right _ _) _ _ G hC4 he
  · linarith only [show t ≤ δ / 5 from min_le_left _ _]
  · simpa only [mul_comm] using hlarge

/-- An off-diagonal missing-join budget may drop the isolated diagonal pairs
included in `Trim.missingPairs`. There is no degree or rectangle hypothesis. -/
theorem card_missing_distinct_le {P L : Type*} [Fintype P] [Fintype L] (J : P → L → Prop) :
    Nat.card {e : P × P // e.1 ≠ e.2 ∧ ¬ ∃ l, J e.1 l ∧ J e.2 l} ≤ (Trim.missingPairs J).card := by
  let f (e : {e : P × P // e.1 ≠ e.2 ∧ ¬ ∃ l, J e.1 l ∧ J e.2 l}) : ↥(Trim.missingPairs J) :=
    ⟨e.val, Trim.mem_missingPairs.mpr e.property.2⟩
  have hf : Function.Injective f := fun _ _ he ↦ Subtype.ext (congrArg (fun u : ↥(Trim.missingPairs J) ↦ u.val) he)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using Nat.card_le_card_of_injective f hf

/- Actual wire planes and ordinary frames. -/

/-- Forget the chosen port numbers but retain their two cardinal bounds. The
incidence relation is unchanged, even for a nonsymmetric geometry. -/
def toPlane {P : Type*} [Fintype P] {q : ℕ} (Γ : Geometry P P q) : WT.Plane P q where
  I := Γ.I
  line_unique := Γ.join_unique
  point_cap p := by
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective (Γ.pport p) (Γ.pport p).injective
  line_cap l := by
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective (Γ.lport l) (Γ.lport l).injective

@[simp] theorem toPlane_I {P : Type*} [Fintype P] {q : ℕ} (Γ : Geometry P P q) :
    (toPlane Γ).I = Γ.I := rfl

/-- Direct projection of a near trim to a wire plane on the original vertices. -/
noncomputable def IsNearTrim.plane {P : Type*} [Fintype P] {G : SimpleGraph P}
    {q : ℕ} {δ : ℝ} {J : P → P → Prop} (h : IsNearTrim G q δ J) : WT.Plane P q :=
  toPlane h.geometry

@[simp] theorem IsNearTrim.plane_I {P : Type*} [Fintype P] {G : SimpleGraph P}
    {q : ℕ} {δ : ℝ} {J : P → P → Prop} (h : IsNearTrim G q δ J) : h.plane.I = J := rfl

/-- All 56 entries agree, with no change of the ordered point or line roles. -/
theorem edge_iff_edgeP : ∀ (i : Fin 7) (j : Fin 8), AntiWitness.Edge i j ↔ WT.edgeP i j := by
  decide

/-- An exact occurrence can forget its nonedge tests, but must supply ordinary
cross-role separation before it is a wire frame. -/
def occurrenceToFrame {P : Type*} {J : P → P → Prop} (F : AntiWitness.Occurrence J)
    (hsep : ∀ i j, F.pts i ≠ F.lines j) : WT.Frame J where
  pt := F.pts
  ln := F.lines
  inc i j h := F.incident ((edge_iff_edgeP i j).mpr h)
  sep := hsep

/-- No multiplicity is lost by treating separated exact occurrences as frames. -/
def separatedOccurrenceEmbedding {P : Type*} (J : P → P → Prop) :
    {F : AntiWitness.Occurrence J // ∀ i j, F.pts i ≠ F.lines j} ↪ WT.Frame J where
  toFun F := occurrenceToFrame F.val F.property
  inj' := by
    intro F H he
    apply Subtype.ext
    apply AntiWitness.Occurrence.toPositive_injective J
    exact AntiWitness.PositiveAssignment.ext (congrArg WT.Frame.pt he) (congrArg WT.Frame.ln he)

theorem card_separatedOccurrence_le {P : Type*} [Fintype P] (J : P → P → Prop) :
    Nat.card {F : AntiWitness.Occurrence J // ∀ i j, F.pts i ≠ F.lines j} ≤ Nat.card (WT.Frame J) :=
  Nat.card_le_card_of_injective _ (separatedOccurrenceEmbedding J).injective

theorem fintype_card_separatedOccurrence_le {P : Type*} [Fintype P] (J : P → P → Prop) :
    Fintype.card {F : AntiWitness.Occurrence J // ∀ i j, F.pts i ≠ F.lines j} ≤
      Fintype.card (WT.Frame J) :=
  Fintype.card_le_of_embedding (separatedOccurrenceEmbedding J)

end Erdos713.WireNearTrim
