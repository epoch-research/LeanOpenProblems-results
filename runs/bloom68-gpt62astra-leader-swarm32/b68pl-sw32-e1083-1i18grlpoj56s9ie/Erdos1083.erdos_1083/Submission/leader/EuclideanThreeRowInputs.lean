import Submission.PhysicalRows
import Submission.AngularFieldRank

/-! # Finite good-pin input and retained physical rows in Euclidean three-space

`GoodPins` only tests curves on the **distinct affine-patch directions**; it does not
assume a curve bound counting repeated endpoints. `PatchSelectors` is the separate CI /
unit-direction input. Density and all fiber bounds below are proved, not fields of either
input. All subrows use actual physical unit displacements, with both signs allowed.
-/

noncomputable section
namespace Erdos1083.EuclideanThreeRows
open Finset MvPolynomial
open scoped EuclideanGeometry
attribute [local instance low] Classical.propDecidable

abbrev Point := ℝ^3

/-- The fixed rich-line cutoff. -/
abbrev cutoff : ℕ := 100000000

/-- The physical unit displacement, oriented from the pin to the endpoint. -/
abbrev direction (p x : Point) : Point := PhysicalRows.unitVec (x-p)

/-- The real affine chart of a displacement; used only with nonzero zeroth coordinate. -/
abbrev chart (p x : Point) : Fin 2 → ℝ := fun j ↦ (x-p) j.succ / (x-p) 0

/-- Denominator-zero endpoints to be excluded at this particular pin. -/
def excluded (Q : Finset Point) (p : Point) : Finset Point := Q.filter fun x ↦ (x-p) 0 = 0

/-- Distinct affine chart values of endpoints outside the missing hyperplane. -/
def patch (Q : Finset Point) (p : Point) : Finset (Fin 2 → ℝ) :=
  (Q.filter fun x ↦ (x-p) 0 ≠ 0).image (chart p)

/-- Bivariate zero-set budget on distinct sites. -/
def CurveBudget (Y : Finset (Fin 2 → ℝ)) (B : ℕ) : Prop :=
  ∀ f : MvPolynomial (Fin 2) ℝ, f ≠ 0 → (Y.filter fun y ↦ eval y f = 0).card ≤ B*f.totalDegree

/-- The finite pin data expected from the radial counting theorem on `Q`. -/
structure GoodPins (Q G : Finset Point) (B : ℕ) : Prop where
  subset : G ⊆ Q
  dense : Q.card ≤ 2*G.card
  pivot : ∀ p ∈ G, (excluded Q p).card*8 ≤ Q.card
  cap : ∀ p ∈ G, CurveBudget (patch Q p) B

/-- Consume the pin fields in the counting theorem's normalization: the missing chart
hyperplane uses at most one per cent of the cloud, tested before restriction to the good pins. -/
theorem GoodPins.of_counting {Q G : Finset Point} {B : ℕ} (hG : G ⊆ Q) (hd : Q.card ≤ 2*G.card)
    (hp : ∀ p ∈ Q, 100*(excluded Q p).card ≤ Q.card) (hc : ∀ p ∈ G, CurveBudget (patch Q p) B) :
    GoodPins Q G B := by
  refine ⟨hG,hd,fun p h ↦ ?_,hc⟩
  have := hp p (hG h)
  omega

/-- Independent selector input. It tests any finite physical displacement family whose
chart lies in a capped plane set. The `+1` is for lifting from ratios to both unit signs.
No pruning, density or rank conclusion is part of this predicate. -/
def PatchSelectors : Prop :=
  ∀ (Y : Finset (Fin 2 → ℝ)) (B : ℕ), CurveBudget Y B → ∀ (p : Point) (R : Finset Point),
    (∀ x ∈ R, (x-p) 0 ≠ 0) → (∀ x ∈ R, chart p x ∈ Y) →
      AngularFieldRank.Marginal (fun x : R ↦ (direction p x).ofLp) (16*(B+1)+1)

/-- The actual accepted edges: two distinct ends in `Q`, source good, line not rich,
endpoint in the open patch of its source. -/
def segments (Q G : Finset Point) : Finset (Point × Point) :=
  PhysicalRows.kept Q G (RichLinePrune.discarded Q cutoff) (excluded Q)

/-- All four statements concern one and the same segment set. -/
structure Rows (Q : Finset Point) (S : Finset (Point × Point)) (D : ℕ) : Prop where
  subset : S ⊆ Q.offDiag
  dense : Q.card^2 ≤ 4*S.card
  fibers : ∀ p u, PhysicalRows.fiber Q S p (direction p) u ≤ cutoff
  tests : ∀ p, AngularFieldRank.Marginal (fun x : PhysicalRows.row Q S p ↦ (direction p x).ofLp) D

private theorem mem_row {X : Type*} {Q : Finset X} {S : Finset (X × X)} {p x : X} :
    x ∈ PhysicalRows.row Q S p ↔ x ∈ Q ∧ (p,x) ∈ S := by simp [PhysicalRows.row]

/-- Realize the actual finite edge set from good-pin and selector inputs. -/
theorem rows_of_goodPins {Q G : Finset Point} {B D : ℕ} (h : GoodPins Q G B)
    (hn : 256*(distinctDistances Q+1) ≤ Q.card) (hD : 16*(B+1)+1 ≤ D)
    (hCI : PatchSelectors) : Rows Q (segments Q G) D := by
  refine ⟨PhysicalRows.kept_subset ..,
    PhysicalRows.affine_dense Q G (excluded Q) h.subset h.dense le_rfl hn h.pivot,
    PhysicalRows.affine_fibers Q G (excluded Q) cutoff, ?_⟩
  intro p
  let R := PhysicalRows.row Q (segments Q G) p
  have hm {x} (hx : x ∈ R) := PhysicalRows.mem_kept.mp (mem_row.mp hx).2
  have ho : ∀ x ∈ R, (x-p) 0 ≠ 0 := fun x hx he ↦
    (hm hx).2.2.2 (mem_filter.mpr ⟨(hm hx).1.2.1,he⟩)
  intro i
  -- A tag supplies the good pin. For an empty row no good-pin assumption is needed.
  have ht := hCI (patch Q p) B (h.cap p (hm i.2).2.1) p R ho (fun x hx ↦
    mem_image_of_mem _ (mem_filter.mpr ⟨(hm hx).1.2.1,ho x hx⟩))
  obtain ⟨f,hf,h1,h0⟩ := ht i
  exact ⟨f,hf.trans hD,h1,h0⟩

variable {Q : Finset Point} {S : Finset (Point × Point)} {D : ℕ}

/-- Every accepted displacement is genuinely unit; the convention at zero is never used. -/
theorem Rows.norm_direction (h : Rows Q S D) {p x : Point} (he : (p,x) ∈ S) : ‖direction p x‖ = 1 := by
  have hn := sub_ne_zero.mpr (mem_offDiag.mp (h.subset he)).2.2.symm
  simp [direction, PhysicalRows.unitVec, norm_smul, hn]

/-- Enlarge the selector degree (e.g. from the floor to the Householder ceiling) without
changing either the accepted edges or their unit directions. -/
theorem Rows.mono_degree (h : Rows Q S D) {D' : ℕ} (hh : D ≤ D') : Rows Q S D' := by
  refine ⟨h.subset,h.dense,h.fibers,fun p i ↦ ?_⟩
  obtain ⟨f,hf,h1,h0⟩ := h.tests p i
  exact ⟨f,hf.trans hh,h1,h0⟩

/-- The original-scale cost of this same graph after half-retention. -/
theorem Rows.original_mass (h : Rows Q S D) {n : ℕ} (hs : n ≤ 2*Q.card) : n^2 ≤ 16*S.card :=
  calc n^2 ≤ (2*Q.card)^2 := Nat.pow_le_pow_left hs _
       _ = 4*Q.card^2 := by ring
       _ ≤ 4*(4*S.card) := Nat.mul_le_mul_left _ h.dense
       _ = 16*S.card := by ring

/-- Impose any further constraints on the tag family (e.g. equality of lengths or being
unhit by an exceptional motion). Repeated sites and empty tag families need no special case. -/
theorem Rows.family {ι : Type*} (h : Rows Q S D) (p : Point) (x : ι → Point)
    (hx : ∀ i, (p,x i) ∈ S) : AngularFieldRank.Marginal (fun i ↦ (direction p (x i)).ofLp) D := by
  let j (i : ι) : PhysicalRows.row Q S p :=
    ⟨x i,mem_row.mpr ⟨(mem_offDiag.mp (h.subset (hx i))).2.1,hx i⟩⟩
  intro i
  obtain ⟨f,hf,h1,h0⟩ := h.tests p (j i)
  exact ⟨f,hf,h1,fun a ↦ h0 (j a)⟩

/-- Both endpoint marginals of a pair of accepted edges, without a projection-injectivity
assumption. `p` is a pair of pins; their physical neighbors use their respective pins. -/
theorem Rows.pair_marginals {ι : Type*} (h : Rows Q S D) (p : Point × Point)
    (z : ι → Point × Point) (hz : ∀ i, (p.1,(z i).1) ∈ S ∧ (p.2,(z i).2) ∈ S) :
    AngularFieldRank.Marginal (fun i ↦ (direction p.1 (z i).1).ofLp) D ∧
    AngularFieldRank.Marginal (fun i ↦ (direction p.2 (z i).2).ofLp) D :=
  ⟨h.family _ _ (fun i ↦ (hz i).1),h.family _ _ (fun i ↦ (hz i).2)⟩

/-- The source multiplicity used in the physical angular-rank input; the possible source
site set `U` need not be the entire row of `p`. -/
theorem Rows.fiber_on (h : Rows Q S D) (p : Point) (U : Finset Point)
    (hU : ∀ x ∈ U, (p,x) ∈ S) (u : Point) : (U.filter fun x ↦ direction p x = u).card ≤ cutoff := by
  refine (card_le_card ?_).trans (h.fibers p u)
  intro x hx
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  simp only [mem_filter, mem_row]
  exact ⟨⟨(mem_offDiag.mp (h.subset (hU x hx))).2.1,hU x hx⟩,he⟩

end Erdos1083.EuclideanThreeRows
