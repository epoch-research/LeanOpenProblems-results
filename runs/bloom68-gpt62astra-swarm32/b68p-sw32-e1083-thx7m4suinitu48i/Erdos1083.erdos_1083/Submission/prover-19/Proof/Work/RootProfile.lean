import FormalConjecturesForMathlib.Geometry.Metric
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.PerpBisector
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Squared-distance profiles from a finite set of anchors

`exists_anchors` selects an affinely independent spanning family *from* a finset `P`.
Its squared-distance `profile` separates points of `P`, even when `P` lies in a proper
flat. Equidistance puts all anchors, hence their entire affine span, in a perpendicular
bisector. This is only used to separate points on that span, not to assert global
injectivity of the profile.

For ordered pairs, `exists_pairProfile P X hX` gives `⟨m, hm, F, Q, H⟩`. The witnesses
`Q i` are polynomials in `Fin (2*d)` variables; `H.eval_eq` identifies their evaluation
at `pairCoords z` with `F z i` for every ambient pair `z`. `H.embedding` is the embedding
of `X` into `Fin m → ↥(squaredPalette P)`. Both the input and the output use a left block
followed by a right block, with `blockEquiv` available to convert from sum indices.
-/

namespace RootProfile

noncomputable section

/-- Standard real Euclidean `d`-space. -/
abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)

section Palette

variable {E : Type*} [MetricSpace E]

/-- The off-diagonal distances, squared, together with `0` (even for empty `P`). -/
def squaredPalette (P : Finset E) : Finset ℝ :=
  insert 0 ((distanceSet P).image fun r => r ^ 2)

@[simp] theorem zero_mem_squaredPalette (P : Finset E) : 0 ∈ squaredPalette P :=
  Finset.mem_insert_self ..

@[simp] theorem squaredPalette_empty : squaredPalette (∅ : Finset E) = {0} := by
  simp [squaredPalette, distanceSet]

theorem dist_sq_mem_squaredPalette {P : Finset E} {x y : E} (hx : x ∈ P) (hy : y ∈ P) :
    dist x y ^ 2 ∈ squaredPalette P := by
  by_cases h : x = y
  · simp [h]
  · apply Finset.mem_insert_of_mem
    apply Finset.mem_image.mpr ⟨dist x y, ?_, rfl⟩
    exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, h⟩, rfl⟩

theorem card_squaredPalette_le (P : Finset E) :
    (squaredPalette P).card ≤ distinctDistances P + 1 :=
  (Finset.card_insert_le ..).trans (Nat.add_le_add_right Finset.card_image_le 1)

end Palette

variable {d k : ℕ}

/-- Squared distances from `x` to the specified anchors, in their given order. -/
def profile {ι : Type*} (a : ι → Point d) (x : Point d) (i : ι) : ℝ := dist x (a i) ^ 2

/-- A point in the affine span is determined by its profile, even against an arbitrary
ambient competitor. -/
theorem eq_of_profile_eq_of_mem_affineSpan {ι : Type*} {a : ι → Point d} {x y : Point d}
    (hx : x ∈ affineSpan ℝ (Set.range a)) (h : profile a x = profile a y) : x = y := by
  have hle : affineSpan ℝ (Set.range a) ≤ AffineSubspace.perpBisector x y := by
    apply affineSpan_le.mpr
    rintro _ ⟨i, rfl⟩
    exact AffineSubspace.mem_perpBisector_iff_dist_eq'.mpr
      ((sq_eq_sq₀ dist_nonneg dist_nonneg).mp (congrFun h i))
  exact AffineSubspace.left_mem_perpBisector.mp (hle hx)

/-- A family from `P` that is an affine basis of the affine span of `P`. -/
structure IsFrame (P : Finset (Point d)) (a : Fin k → Point d) : Prop where
  mem : ∀ i, a i ∈ P
  independent : AffineIndependent ℝ a
  span_eq : affineSpan ℝ (Set.range a) = affineSpan ℝ (P : Set (Point d))

variable {P : Finset (Point d)} {a : Fin k → Point d}

theorem IsFrame.size_le (h : IsFrame P a) : k ≤ d + 1 := by
  simpa [Point] using h.independent.card_le_finrank_succ.trans
    (Nat.add_le_add_right (vectorSpan ℝ (Set.range a)).finrank_le 1)

theorem IsFrame.mem_affineSpan (h : IsFrame P a) {x : Point d} (hx : x ∈ P) :
    x ∈ affineSpan ℝ (Set.range a) := h.span_eq.symm ▸ _root_.mem_affineSpan ℝ hx

theorem IsFrame.profile_injOn (h : IsFrame P a) : Set.InjOn (profile a) (P : Set (Point d)) :=
  fun _ hx _ _ hxy => eq_of_profile_eq_of_mem_affineSpan (h.mem_affineSpan hx) hxy

theorem IsFrame.profile_mem (h : IsFrame P a) {x : Point d} (hx : x ∈ P) (i : Fin k) :
    profile a x i ∈ squaredPalette P := dist_sq_mem_squaredPalette hx (h.mem i)

/-- No anchor is needed for an empty point set. -/
theorem isFrame_empty (d : ℕ) : IsFrame (∅ : Finset (Point d)) (Fin.elim0 : Fin 0 → Point d) :=
  ⟨fun i => i.elim0, affineIndependent_of_subsingleton ℝ _, by simp⟩

/-- A nonempty point set admits a nonempty list of at most `d+1` distinct spanning anchors. -/
theorem exists_anchors_nonempty (P : Finset (Point d)) (hP : P.Nonempty) :
    ∃ k, 0 < k ∧ k ≤ d + 1 ∧ ∃ a : Fin k → Point d, IsFrame P a := by
  classical
  obtain ⟨t, ht, hs, hi⟩ := exists_affineIndependent ℝ (Point d) (P : Set (Point d))
  let : Fintype t := (P.finite_toSet.subset ht).fintype
  let e := (Fintype.equivFin t).symm
  let a := ((↑) : t → Point d) ∘ e
  have hr : Set.range a = t := by simp [a]
  have h : IsFrame P a :=
    ⟨fun i => ht (e i).property, (affineIndependent_equiv e).2 hi, by rw [hr, hs]⟩
  have htne : t.Nonempty := (affineSpan_nonempty ℝ).mp (hs.symm ▸ hP.to_set.affineSpan ℝ)
  exact ⟨_, Fintype.card_pos_iff.mpr htne.to_subtype, h.size_le, a, h⟩

/-- Select anchors uniformly in `d` and `P`, with the zero-length frame in the empty case. -/
theorem exists_anchors (P : Finset (Point d)) :
    ∃ k ≤ d + 1, ∃ a : Fin k → Point d, IsFrame P a := by
  rcases P.eq_empty_or_nonempty with rfl | hp
  · exact ⟨0, Nat.zero_le _, _, isFrame_empty d⟩
  · obtain ⟨k, -, hk, a, ha⟩ := exists_anchors_nonempty P hp
    exact ⟨k, hk, a, ha⟩

/-! ## Polynomial realization in the standard coordinates -/

variable {σ : Type*}

/-- The squared-distance polynomial using variables `sel j` for the `d` coordinates.
For one endpoint use `id`; for pairs use one of the two block inclusions. -/
def sqDistPoly (sel : Fin d → σ) (p : Point d) : MvPolynomial σ ℝ :=
  ∑ j, (MvPolynomial.X (sel j) - MvPolynomial.C (p j)) ^ 2

theorem totalDegree_sqDistPoly_le (sel : Fin d → σ) (p : Point d) :
    (sqDistPoly sel p).totalDegree ≤ 2 := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i _
  refine (MvPolynomial.totalDegree_pow _ 2).trans ?_
  simpa using Nat.mul_le_mul_left 2 (MvPolynomial.totalDegree_sub_C_le
    (MvPolynomial.X (sel i)) (p i))

theorem eval_sqDistPoly (sel : Fin d → σ) (p : Point d) (v : σ → ℝ) :
    MvPolynomial.eval v (sqDistPoly sel p) = ∑ j, (v (sel j) - p j) ^ 2 := by
  simp [sqDistPoly]

theorem eval_sqDistPoly_eq_dist_sq (sel : Fin d → σ) (p : Point d) (v : σ → ℝ)
    (x : Point d) (hx : ∀ j, v (sel j) = x j) :
    MvPolynomial.eval v (sqDistPoly sel p) = dist x p ^ 2 := by
  simp [eval_sqDistPoly, hx, EuclideanSpace.dist_sq_eq, Real.dist_eq]

/-- The coordinate polynomials for a one-point profile. -/
def profilePoly {ι : Type*} (a : ι → Point d) (i : ι) : MvPolynomial (Fin d) ℝ :=
  sqDistPoly id (a i)

theorem totalDegree_profilePoly_le {ι : Type*} (a : ι → Point d) (i : ι) :
    (profilePoly a i).totalDegree ≤ 2 := totalDegree_sqDistPoly_le ..

@[simp] theorem eval_profilePoly {ι : Type*} (a : ι → Point d) (x : Point d) (i : ι) :
    MvPolynomial.eval (fun j => x j) (profilePoly a i) = profile a x i :=
  eval_sqDistPoly_eq_dist_sq id (a i) _ x fun _ => rfl

/-! ## Packing two blocks into `Fin (2*n)` -/

/-- First the `n` left entries, then the `n` right entries. -/
def blockEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
  finSumFinEquiv.trans (finCongr (two_mul n).symm)

/-- Coordinate `i` in the first block. -/
def leftIndex {n : ℕ} (i : Fin n) : Fin (2 * n) := blockEquiv n (.inl i)

/-- Coordinate `i` in the second block. -/
def rightIndex {n : ℕ} (i : Fin n) : Fin (2 * n) := blockEquiv n (.inr i)

@[simp] theorem leftIndex_val {n : ℕ} (i : Fin n) : (leftIndex i).val = i.val := rfl
@[simp] theorem rightIndex_val {n : ℕ} (i : Fin n) : (rightIndex i).val = n + i.val := rfl

theorem exists_block {n : ℕ} (j : Fin (2 * n)) :
    ∃ i : Fin n, j = leftIndex i ∨ j = rightIndex i := by
  obtain ⟨i, rfl⟩ := (blockEquiv n).surjective j
  cases i with
  | inl i => exact ⟨i, Or.inl rfl⟩
  | inr i => exact ⟨i, Or.inr rfl⟩

/-- Pack two equally sized tuples in the order specified by `blockEquiv`. -/
def pack {α : Type*} {n : ℕ} (f g : Fin n → α) (j : Fin (2 * n)) : α :=
  Sum.elim f g ((blockEquiv n).symm j)

@[simp] theorem pack_left {α : Type*} {n : ℕ} (f g : Fin n → α) (i : Fin n) :
    pack f g (leftIndex i) = f i := by simp [pack, leftIndex]

@[simp] theorem pack_right {α : Type*} {n : ℕ} (f g : Fin n → α) (i : Fin n) :
    pack f g (rightIndex i) = g i := by simp [pack, rightIndex]

/-- Packed **input**: standard coordinates of the two points of an ordered pair. -/
def pairCoords (z : Point d × Point d) : Fin (2 * d) → ℝ :=
  pack (fun j => z.1 j) (fun j => z.2 j)

@[simp] theorem pairCoords_left (z : Point d × Point d) (i : Fin d) :
    pairCoords z (leftIndex i) = z.1 i := pack_left ..

@[simp] theorem pairCoords_right (z : Point d × Point d) (i : Fin d) :
    pairCoords z (rightIndex i) = z.2 i := pack_right ..

/-- Packed **output**: squared-distance profiles of the two endpoints, with the same anchors. -/
def pairProfile (a : Fin k → Point d) (z : Point d × Point d) : Fin (2 * k) → ℝ :=
  pack (profile a z.1) (profile a z.2)

@[simp] theorem pairProfile_left (a : Fin k → Point d) (z : Point d × Point d) (i : Fin k) :
    pairProfile a z (leftIndex i) = profile a z.1 i := pack_left ..

@[simp] theorem pairProfile_right (a : Fin k → Point d) (z : Point d × Point d) (i : Fin k) :
    pairProfile a z (rightIndex i) = profile a z.2 i := pack_right ..

/-- Explicit polynomials in `2*d` variables for the `2*k` profile entries. -/
def pairPoly (a : Fin k → Point d) : Fin (2 * k) → MvPolynomial (Fin (2 * d)) ℝ :=
  pack (fun i => sqDistPoly leftIndex (a i)) (fun i => sqDistPoly rightIndex (a i))

theorem totalDegree_pairPoly_le (a : Fin k → Point d) (j : Fin (2 * k)) :
    (pairPoly a j).totalDegree ≤ 2 := by
  obtain ⟨i, rfl | rfl⟩ := exists_block j <;>
    simp only [pairPoly, pack_left, pack_right] <;> apply totalDegree_sqDistPoly_le

@[simp] theorem eval_pairPoly (a : Fin k → Point d) (z : Point d × Point d) (j : Fin (2 * k)) :
    MvPolynomial.eval (pairCoords z) (pairPoly a j) = pairProfile a z j := by
  obtain ⟨i, rfl | rfl⟩ := exists_block j
  · rw [pairPoly, pack_left, pairProfile_left]
    exact eval_sqDistPoly_eq_dist_sq _ _ _ z.1 (pairCoords_left z)
  · rw [pairPoly, pack_right, pairProfile_right]
    exact eval_sqDistPoly_eq_dist_sq _ _ _ z.2 (pairCoords_right z)

theorem IsFrame.pairProfile_injOn (h : IsFrame P a) :
    Set.InjOn (pairProfile a) ((P : Set (Point d)) ×ˢ (P : Set (Point d))) := by
  intro x hx y hy hxy
  apply Prod.ext
  · apply h.profile_injOn hx.1 hy.1
    exact funext fun i => by simpa only [pairProfile_left] using congrFun hxy (leftIndex i)
  · apply h.profile_injOn hx.2 hy.2
    exact funext fun i => by simpa only [pairProfile_right] using congrFun hxy (rightIndex i)

theorem IsFrame.pairProfile_mem (h : IsFrame P a) {z : Point d × Point d}
    (hz : z ∈ (P : Set (Point d)) ×ˢ (P : Set (Point d))) (j : Fin (2 * k)) :
    pairProfile a z j ∈ squaredPalette P := by
  obtain ⟨i, rfl | rfl⟩ := exists_block j
  · exact pairProfile_left a z i ▸ h.profile_mem hz.1 i
  · exact pairProfile_right a z i ▸ h.profile_mem hz.2 i

/-! ## Interface for an arbitrary sample of ordered pairs -/

/-- Specifications for a real-valued packed profile and its polynomial witnesses.
`eval_eq` and the agreements in `from_anchors` hold on *all* ambient pairs; only
`injOn` and palette membership are restricted to the sample `X`. -/
structure PairSpec (P : Finset (Point d)) (X : Set (Point d × Point d)) {m : ℕ}
    (F : Point d × Point d → Fin m → ℝ) (Q : Fin m → MvPolynomial (Fin (2 * d)) ℝ) : Prop where
  injOn : Set.InjOn F X
  mem : ∀ z ∈ X, ∀ i, F z i ∈ squaredPalette P
  degree_le : ∀ i, (Q i).totalDegree ≤ 2
  eval_eq : ∀ z i, MvPolynomial.eval (pairCoords z) (Q i) = F z i
  from_anchors : ∃ (k : ℕ) (a : Fin k → Point d) (hm : m = 2 * k), IsFrame P a ∧
    (∀ z i, F z i = pairProfile a z (Fin.cast hm i)) ∧ ∀ i, Q i = pairPoly a (Fin.cast hm i)

/-- Use a previously chosen frame, keeping the width definitionally `2*k`. -/
theorem IsFrame.pairSpec (h : IsFrame P a) {X : Set (Point d × Point d)}
    (hX : X ⊆ (P : Set (Point d)) ×ˢ (P : Set (Point d))) :
    PairSpec P X (pairProfile a) (pairPoly a) :=
  ⟨h.pairProfile_injOn.mono hX, fun _ hz => h.pairProfile_mem (hX hz),
    totalDegree_pairPoly_le a, eval_pairPoly a, k, a, rfl, h, fun _ _ => rfl, fun _ => rfl⟩

/-- Set version: any subset of the product works, with no finiteness instance for `X`. -/
theorem exists_pairProfile_set (P : Finset (Point d)) (X : Set (Point d × Point d))
    (hX : X ⊆ (P : Set (Point d)) ×ˢ (P : Set (Point d))) :
    ∃ m ≤ 2 * d + 2, ∃ (F : Point d × Point d → Fin m → ℝ)
      (Q : Fin m → MvPolynomial (Fin (2 * d)) ℝ), PairSpec P X F Q := by
  obtain ⟨k, hk, a, h⟩ := exists_anchors P
  exact ⟨2 * k, by omega, pairProfile a, pairPoly a, h.pairSpec hX⟩

/-- Finset version of `exists_pairProfile_set`, for a finite ordered-pair sample. -/
theorem exists_pairProfile (P : Finset (Point d)) (X : Finset (Point d × Point d))
    (hX : X ⊆ P ×ˢ P) :
    ∃ m ≤ 2 * d + 2, ∃ (F : Point d × Point d → Fin m → ℝ)
      (Q : Fin m → MvPolynomial (Fin (2 * d)) ℝ), PairSpec P (X : Set _) F Q :=
  exists_pairProfile_set P X fun _ hz => Finset.mem_product.mp (hX hz)

variable {m : ℕ} {X : Set (Point d × Point d)} {F : Point d × Point d → Fin m → ℝ}
  {Q : Fin m → MvPolynomial (Fin (2 * d)) ℝ}

/-- The literal embedding of the sample into the power of the finite palette. -/
def PairSpec.embedding (H : PairSpec P X F Q) : X ↪ (Fin m → ↥(squaredPalette P)) where
  toFun z i := ⟨F z.val i, H.mem _ z.property i⟩
  inj' x y h := Subtype.ext (H.injOn x.property y.property (funext fun i =>
    congrArg (fun v : Fin m → ↥(squaredPalette P) => (v i : ℝ)) h))

@[simp] theorem PairSpec.embedding_apply (H : PairSpec P X F Q) (z : X) (i : Fin m) :
    (H.embedding z i : ℝ) = F z.val i := rfl

/-- Every coordinate of every sampled profile belongs to the same palette. -/
theorem PairSpec.image_mem {Y : Finset (Point d × Point d)} (H : PairSpec P (Y : Set _) F Q)
    {y : Fin m → ℝ} (hy : y ∈ Y.image F) (i : Fin m) : y i ∈ squaredPalette P := by
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
  exact H.mem z hz i

/-- Passing to the finset of profiles preserves the sample cardinality. -/
theorem PairSpec.card_image {Y : Finset (Point d × Point d)} (H : PairSpec P (Y : Set _) F Q) :
    (Y.image F).card = Y.card := Finset.card_image_of_injOn H.injOn

end

end RootProfile
