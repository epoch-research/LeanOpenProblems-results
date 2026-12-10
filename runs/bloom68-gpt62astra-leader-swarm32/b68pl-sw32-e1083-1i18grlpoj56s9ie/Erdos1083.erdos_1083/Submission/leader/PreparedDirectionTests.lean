import Submission.PreparedRows
import Submission.AngularRow
import Submission.PinScope
import Submission.PinFields

/-! # Complete direction tests on the rows of one dense physical edge set

The cloud `Q` may already have been pruned. Its size and distance count are tested against
an original scale `n`. The edge density is relative to `Q`, but the polynomial degree is at
most `floor(n^(2/d))`. No endpoint is removed from the edge set supplied by `PreparedRows`.
-/

namespace Erdos1083.PreparedDirectionTests
open Filter Finset Module PhysicalRows HyperplaneInterp
open scoped EuclideanGeometry RealInnerProductSpace

universe w
variable {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The *given* row `G` is regular. Every signed normalization (in fact, every nonzero
rescaling on `G`) can be queried in any complete orthonormal basis. Repeated directions
are counted once in the interpolation problem, not deleted from the physical row. -/
structure Tests [DecidableEq E] (G : Finset X) (v : X → E) (D : ℕ) : Prop where
  regular : ∀ x ∈ G, v x ≠ 0
  allValues : ∀ u : X → E, (∀ x ∈ G, ∃ t : ℝ, t ≠ 0 ∧ u x = t • v x) →
    ∀ {σ : Type w} [Fintype σ] (b : OrthonormalBasis σ ℝ E),
      AllValues (fun z => (b.repr z).ofLp) (G.image u) D

/-- The representative test is needed only at the *actual* palette of `Q`. In particular,
this does not demand more representatives from `R.large` than its shell provides. -/
theorem of_ready [de : DecidableEq E] [MetricSpace X] [FiniteDimensional ℝ E]
    {Q : Finset X} {S : Finset (X × X)} {p : X} {v : X → E} {B : ℝ} {D : ℕ}
    (R : PreparedRows.Ready Q S p v B)
    (hD : ⌊B⌋₊ + (finrank ℝ E + 1) * budget (2 * (distinctDistances Q + 1)) Q.card ≤ D) :
    Tests.{w} (row Q S p) v D := by
  have he : de = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim ..
  subst de
  classical
  refine ⟨R.regular, ?_⟩
  intro u hu σ _ b a
  obtain ⟨f, hf, hval⟩ := AngularRow.of_representatives R.shell (filter_subset ..)
    (s := distinctDistances Q) le_rfl R.small R.large u hu b a
  exact ⟨f, hf.trans hD, hval⟩

section Queries
variable [DecidableEq E] {G : Finset X} {v : X → E} {D : ℕ} {σ : Type w} [Fintype σ]

/-- The actual unit direction image, with no normalization premise. -/
theorem Tests.unit (h : Tests.{w} G v D) (b : OrthonormalBasis σ ℝ E) :
    AllValues (fun z => (b.repr z).ofLp) (G.image fun x => unitVec (v x)) D :=
  h.allValues _ (fun x hx => ⟨_, inv_ne_zero (norm_ne_zero_iff.mpr (h.regular x hx)), rfl⟩) b

/-- Both signs may be chosen independently at every endpoint, after the row is fixed. -/
theorem Tests.signed (h : Tests.{w} G v D) (negate : X → Bool) (b : OrthonormalBasis σ ℝ E) :
    AllValues (fun z => (b.repr z).ofLp)
      (G.image fun x => if negate x then -unitVec (v x) else unitVec (v x)) D := by
  apply h.allValues _ _ b
  intro x hx
  have ht := inv_ne_zero (norm_ne_zero_iff.mpr (h.regular x hx))
  by_cases hs : negate x = true
  · exact ⟨_, neg_ne_zero.mpr ht, by simp [hs, unitVec]⟩
  · exact ⟨_, ht, by simp [hs, unitVec]⟩

/-- Coefficient extension for any injectively indexed subfamily of the direction image.
No injectivity of the physical endpoint-to-direction map is required. -/
theorem Tests.deltas (h : Tests.{w} G v D) {K Ω J : Type*} [Field K] [Field Ω]
    [Algebra ℝ K] [Algebra ℝ Ω] [Algebra K Ω] [IsScalarTower ℝ K Ω]
    (u : X → E) (hu : ∀ x ∈ G, ∃ t : ℝ, t ≠ 0 ∧ u x = t • v x)
    (b : OrthonormalBasis σ ℝ E) (f : J → E) (hf : ∀ j, f j ∈ G.image u)
    (hi : Function.Injective f) : ∀ i, ∃ g : MvPolynomial σ K, g.totalDegree ≤ D ∧
      MvPolynomial.aeval (fun k => algebraMap ℝ Ω (b.repr (f i) k)) g = 1 ∧
      ∀ j, i ≠ j → MvPolynomial.aeval (fun k => algebraMap ℝ Ω (b.repr (f j) k)) g = 0 :=
  PinFields.deltas (h.allValues u hu b) f hf hi

end Queries

/-- At a unit spherical pin, the tangent-subtype direction used by `Tests.unit` is exactly
`PhysicalRows.tangentDir` in the ambient space used to count physical fibers. -/
theorem coe_unit_tangent {p : E} (hp : ‖p‖ = 1) (x : E) :
    (unitVec (PinDimension.tangentProjection p x) : E) = tangentDir p x := by
  change ‖((ℝ ∙ p)ᗮ.orthogonalProjectionOnto x : E)‖⁻¹ •
    ((ℝ ∙ p)ᗮ.orthogonalProjectionOnto x : E) = _
  rw [PinDimension.coe_tangent_projection hp]
  rfl

/-- Scale the shell gap by `A` to allow `n/A ≤ q`. The *entire* angular degree, not just
its low-rank term, is bounded using the degree clause of `PinScope.eventual_bounds`. -/
private theorem dense_bounds {d : ℕ} (hd : 4 ≤ d) {δ : ℝ} (hδ : 0 < δ) (A : ℝ) (hA : 1 ≤ A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ K B : ℝ, 1 ≤ K → 1 ≤ B → ∀ᶠ n : ℕ in atTop, ∀ q s : ℕ,
      q ≤ n → (n : ℝ) ≤ A*q → (s : ℝ) < (n : ℝ)^((2 : ℝ)/d-δ) →
      K*((s : ℝ)+1)^((d : ℝ)/2+ε) < q ∧
      ⌊B*((s : ℝ)+1)^(1+ε)⌋₊ + (d+1)*budget (2*(s+1)) q ≤ ⌊(n : ℝ)^((2 : ℝ)/d)⌋₊ := by
  obtain ⟨ε, hε, bounds⟩ := PinScope.eventual_bounds hd hδ
  refine ⟨ε, hε, ?_⟩
  intro K B hK hB
  filter_upwards [bounds (A*K) B (one_le_mul_of_one_le_of_one_le hA hK) hB] with n hn
  intro q s hq hden hs
  obtain ⟨hgap, _, hdeg⟩ := hn s hs
  refine ⟨(mul_lt_mul_iff_of_pos_left (show 0 < A by linarith)).mp ?_, ?_⟩
  · exact (mul_assoc ..).symm.trans_lt (hgap.trans_le hden)
  · exact (Nat.add_le_add (Nat.floor_le_ceil _) (Nat.mul_le_mul_left _ (budget_mono _ hq))).trans hdeg

/-- The Euclidean conclusion at the original scale. `S` precedes all pins and queries. -/
def EuclideanAt (d n : ℕ) (δ A : ℝ) : Prop :=
  ∀ Q : Finset (ℝ^d), Q.card ≤ n → (n : ℝ) ≤ A*Q.card →
    (distinctDistances Q : ℝ) < (n : ℝ)^((2 : ℝ)/d-δ) →
    ∃ S ⊆ Q.offDiag, Q.card^2 ≤ 4*S.card ∧
      (∀ p u, fiber Q S p (fun x => unitVec (x-p)) u ≤ 100000000) ∧
      ∀ p ∈ Q, Tests.{w} (row Q S p) (· - p) ⌊(n : ℝ)^((2 : ℝ)/d)⌋₊

/-- The spherical conclusion for an antipode-free unit cloud in `d+1` ambient dimensions. -/
def SphericalAt (d n : ℕ) (δ A : ℝ) : Prop :=
  ∀ Q : Finset (ℝ^(d+1)), (∀ x ∈ Q, ‖x‖ = 1) → (∀ x ∈ Q, -x ∉ Q) →
    Q.card ≤ n → (n : ℝ) ≤ A*Q.card → (distinctDistances Q : ℝ) < (n : ℝ)^((2 : ℝ)/d-δ) →
    ∃ S ⊆ Q.offDiag, Q.card^2 ≤ 4*S.card ∧
      (∀ p u, fiber Q S p (tangentDir p) u ≤ 100000000) ∧
      ∀ p ∈ Q, Tests.{w} (row Q S p) (PinDimension.tangentProjection p) ⌊(n : ℝ)^((2 : ℝ)/d)⌋₊

/-- Higher-dimensional Euclidean induction step for the dense row and its interpolants. -/
theorem euclidean {d : ℕ} (hd : 4 ≤ d)
    (ih : ∀ j, 2 ≤ j → j < d → DimensionCap.Euclidean j ∧ DimensionCap.Spherical j)
    {δ : ℝ} (hδ : 0 < δ) (A : ℝ) (hA : 1 ≤ A) : ∀ᶠ n in atTop, EuclideanAt.{w} d n δ A := by
  obtain ⟨ε, hε, bounds⟩ := dense_bounds hd hδ A hA
  obtain ⟨K, B, hK, hB, prepare⟩ := PreparedRows.euclidean hd ih hε
  filter_upwards [bounds K B hK hB] with n hn
  intro Q hq hden hs
  obtain ⟨hgap, hdeg⟩ := hn Q.card (distinctDistances Q) hq hden hs
  obtain ⟨S, hS, hm, hf, hr⟩ := prepare Q hgap
  refine ⟨S, hS, hm, hf, fun p hp => of_ready (hr p hp).some ?_⟩
  simpa only [finrank_euclideanSpace, Fintype.card_fin] using hdeg

/-- Higher-dimensional spherical step; only the spherical half of the lower-dimensional
induction is used. The basis is intrinsic to the tangent space at the current pin. -/
theorem spherical {d : ℕ} (hd : 4 ≤ d)
    (ih : ∀ j, 2 ≤ j → j < d → DimensionCap.Spherical j)
    {δ : ℝ} (hδ : 0 < δ) (A : ℝ) (hA : 1 ≤ A) : ∀ᶠ n in atTop, SphericalAt.{w} d n δ A := by
  obtain ⟨ε, hε, bounds⟩ := dense_bounds hd hδ A hA
  obtain ⟨K, B, hK, hB, prepare⟩ := PreparedRows.spherical hd ih hε
  filter_upwards [bounds K B hK hB] with n hn
  intro Q hu ha hq hden hs
  obtain ⟨hgap, hdeg⟩ := hn Q.card (distinctDistances Q) hq hden hs
  obtain ⟨S, hS, hm, hf, hr⟩ := prepare Q hu ha hgap
  refine ⟨S, hS, hm, hf, fun p hp => of_ready (hr p hp).some ?_⟩
  rwa [ChartFlats.tangent_finrank (d := d) (hu p hp) (by simp [finrank_euclideanSpace])]

/-- One eventual threshold works for both physical geometries, uniformly over dense clouds
and all choices of pin, signed rescaling, orthonormal coordinates, and interpolation data. -/
theorem both {d : ℕ} (hd : 4 ≤ d)
    (ih : ∀ j, 2 ≤ j → j < d → DimensionCap.Euclidean j ∧ DimensionCap.Spherical j)
    {δ : ℝ} (hδ : 0 < δ) (A : ℝ) (hA : 1 ≤ A) :
    ∀ᶠ n in atTop, EuclideanAt.{w} d n δ A ∧ SphericalAt.{w} d n δ A :=
  (euclidean hd ih hδ A hA).and (spherical hd (fun j hj hjd => (ih j hj hjd).2) hδ A hA)

end Erdos1083.PreparedDirectionTests
