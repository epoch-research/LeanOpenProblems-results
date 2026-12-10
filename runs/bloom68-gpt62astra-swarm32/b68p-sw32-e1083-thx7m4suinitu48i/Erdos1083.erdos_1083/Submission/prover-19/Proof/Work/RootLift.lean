import Submission.Proof.Work.RootProfile
import Submission.Proof.Work.RootEnergy
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# The physical root of the split-quadric incidence problem

An ordered pair `z = (x,y)` has a distinguished null representative `v z` of grade one.
The two ordinary coordinate blocks of this representative are *exactly* `RootProfile.pairCoords z`,
not merely some linear reparametrization. The ambient quadratic form is Mathlib's weighted sum
of squares, so its inertia is computed by counting its positive and negative weights.

`B_v_v` identifies the half-polar pairing with half the signed squared-distance difference.
`lineFlags_eq_image_zeroFlags` transports the full ordered incidence finset to physical lines;
`card_insideLines_le` bounds the trace in any totally null space by the number of source points.
No incidence estimate or polynomial cap is assumed here.
-/

namespace RootLift

open RootProfile (Point)
open QuadraticMap Submodule

noncomputable section

/-- Two blocks, each with one homogenizing coordinate (index zero). -/
abbrev Index (d : ℕ) : Type := Fin (d + 1) ⊕ Fin (d + 1)

/-- The ambient real vector space, in universe zero, also when `d = 0`. -/
abbrev V (d : ℕ) : Type := Index d → ℝ

/-- Diagonal weights: positive on the first block, negative on the second. -/
def weight (d : ℕ) : Index d → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)

/-- The actual split quadratic form, not a signature specification. -/
def Q (d : ℕ) : QuadraticForm ℝ (V d) := weightedSumSquares ℝ (weight d)

/-- Its associated symmetric bilinear form, with Mathlib's half-polar convention. -/
abbrev B (d : ℕ) : LinearMap.BilinForm ℝ (V d) := associated (Q d)

theorem finrank_V (d : ℕ) : Module.finrank ℝ (V d) = 2 * d + 2 := by
  simp only [V, Index, Module.finrank_pi, Fintype.card_sum, Fintype.card_fin]
  omega

theorem sigPos_Q (d : ℕ) : sigPos (Q d) = d + 1 := by
  have h : {i | 0 < weight d i} = Set.range (Sum.inl : Fin (d + 1) → Index d) := by
    ext (i | i) <;> simp [weight]
  rw [Q, QuadraticForm.sigPos_weightedSumSquares, h, Set.ncard_range_of_injective Sum.inl_injective,
    Nat.card_fin]

theorem sigNeg_Q (d : ℕ) : sigNeg (Q d) = d + 1 := by
  have h : {i | weight d i < 0} = Set.range (Sum.inr : Fin (d + 1) → Index d) := by
    ext (i | i) <;> simp [weight]
  rw [Q, QuadraticForm.sigNeg_weightedSumSquares, h, Set.ncard_range_of_injective Sum.inr_injective,
    Nat.card_fin]

/-- The difference of the two homogenizing coordinates. -/
def grade (d : ℕ) : V d →ₗ[ℝ] ℝ := LinearMap.proj (.inl 0) - LinearMap.proj (.inr 0)

theorem grade_apply {d : ℕ} (u : V d) : grade d u = u (.inl 0) - u (.inr 0) := rfl

/-- Linear readout: discard both homogenizing coordinates, then pack as in `RootProfile`. -/
def coords (d : ℕ) : V d →ₗ[ℝ] (Fin (2 * d) → ℝ) :=
  LinearMap.pi <| RootProfile.pack (fun i => LinearMap.proj (.inl i.succ))
    (fun i => LinearMap.proj (.inr i.succ))

variable {d : ℕ}

@[simp] theorem coords_left (u : V d) (i : Fin d) :
    coords d u (RootProfile.leftIndex i) = u (.inl i.succ) := by simp [coords]

@[simp] theorem coords_right (u : V d) (i : Fin d) :
    coords d u (RootProfile.rightIndex i) = u (.inr i.succ) := by simp [coords]

/-- Difference of squared norms, with the sign chosen to cancel the physical part of `Q`. -/
def offset (z : Point d × Point d) : ℝ := ‖z.2‖ ^ 2 - ‖z.1‖ ^ 2

/-- The normalized lift. The zeroth entries have difference `1` and sum `offset z`. -/
def v (z : Point d × Point d) : V d :=
  Sum.elim (Fin.cons ((offset z + 1) / 2) (fun i => z.1 i))
    (Fin.cons ((offset z - 1) / 2) (fun i => z.2 i))

@[simp] theorem grade_v (z : Point d × Point d) : grade d (v z) = 1 := by
  rw [grade_apply]
  simp only [v, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero]
  ring

@[simp] theorem coords_v (z : Point d × Point d) : coords d (v z) = RootProfile.pairCoords z := by
  funext j
  obtain ⟨i, rfl | rfl⟩ := RootProfile.exists_block j <;> simp [v]

/-- The packed input coordinates separate *all* ambient pairs, without a sampling hypothesis. -/
theorem pairCoords_injective : Function.Injective (RootProfile.pairCoords (d := d)) := by
  intro z w h
  apply Prod.ext <;> apply PiLp.ext <;> intro i
  · simpa only [RootProfile.pairCoords_left] using congrFun h (RootProfile.leftIndex i)
  · simpa only [RootProfile.pairCoords_right] using congrFun h (RootProfile.rightIndex i)

theorem v_injective : Function.Injective (v (d := d)) := by
  intro z w h
  exact pairCoords_injective (by simpa only [coords_v] using congrArg (coords d) h)

theorem v_ne_zero (z : Point d × Point d) : v z ≠ 0 := by
  intro h
  simpa [h] using grade_v z

/-! ## The metric identity on normalized lifts -/

/-- Diagonal evaluation, separating the two extra coordinates from the physical ones. -/
theorem Q_apply (u : V d) : Q d u =
    (u (.inl 0) ^ 2 + ∑ i : Fin d, u (.inl i.succ) ^ 2) -
    (u (.inr 0) ^ 2 + ∑ i : Fin d, u (.inr i.succ) ^ 2) := by
  simp only [Q, weightedSumSquares_apply, Fintype.sum_sum_type, weight, Sum.elim_inl, Sum.elim_inr,
    smul_eq_mul, one_mul, neg_one_mul, Finset.sum_neg_distrib, Fin.sum_univ_succ, _root_.sq,
    sub_eq_add_neg]

@[simp] theorem Q_v (z : Point d × Point d) : Q d (v z) = 0 := by
  rw [Q_apply]
  simp only [v, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_succ, offset,
    EuclideanSpace.real_norm_sq_eq]
  ring

/-- In the difference of two grade-one lifts the two extra coordinates agree.
Consequently their contributions to the quadratic form cancel. -/
theorem Q_v_sub_v (z w : Point d × Point d) :
    Q d (v z - v w) = dist z.1 w.1 ^ 2 - dist z.2 w.2 ^ 2 := by
  simp only [Q_apply, Pi.sub_apply, v, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_succ,
    EuclideanSpace.dist_sq_eq, Real.dist_eq, sq_abs]
  ring

@[simp] theorem B_v_self (z : Point d × Point d) : B d (v z) (v z) = 0 :=
  (associated_eq_self_apply ℝ (Q d) _).trans (Q_v z)

/-- The signed, quantitative version of the incidence test; in particular the factor is `1/2`. -/
theorem B_v_v (z w : Point d × Point d) :
    B d (v z) (v w) = (dist z.2 w.2 ^ 2 - dist z.1 w.1 ^ 2) / 2 := by
  have h := (associated_eq_self_apply ℝ (Q d) _).trans (Q_v_sub_v z w)
  change B d (v z - v w) (v z - v w) = _ at h
  have hs : B d (v w) (v z) = B d (v z) (v w) := associated_isSymm ℝ (Q d) _ _
  rw [LinearMap.map_sub₂] at h
  simp only [map_sub, B_v_self, hs] at h
  linarith only [h]

theorem B_v_eq_zero_iff (z w : Point d × Point d) :
    B d (v z) (v w) = 0 ↔ dist z.1 w.1 = dist z.2 w.2 := by
  rw [B_v_v, div_eq_zero_iff, or_iff_left (by norm_num), sub_eq_zero,
    sq_eq_sq₀ dist_nonneg dist_nonneg]
  exact eq_comm

/-! ## The entire affine chart -/

/-- Conversely, read the two physical points off an arbitrary vector. -/
def unpack (u : V d) : Point d × Point d :=
  (WithLp.toLp 2 (fun i : Fin d => u (.inl i.succ)),
    WithLp.toLp 2 (fun i : Fin d => u (.inr i.succ)))

/-- Every grade-one null vector is the distinguished representative of its physical coordinates.
On this slice the sum of the two extra coordinates is determined by the quadratic equation. -/
theorem v_unpack_of_grade_one_of_Q_eq_zero (u : V d) (hg : grade d u = 1) (hq : Q d u = 0) :
    v (unpack u) = u := by
  have h : Q d u = (u (.inl 0) + u (.inr 0)) * grade d u - offset (unpack u) := by
    simp only [Q_apply, grade_apply, offset, unpack, EuclideanSpace.real_norm_sq_eq]
    ring
  rw [hg, mul_one, hq] at h
  rw [grade_apply] at hg
  funext j
  rcases j with i | i
  · refine Fin.cases ?_ (fun i => ?_) i
    · simp only [v, Sum.elim_inl, Fin.cons_zero]
      linarith only [h, hg]
    · simp [v, unpack]
  · refine Fin.cases ?_ (fun i => ?_) i
    · simp only [v, Sum.elim_inr, Fin.cons_zero]
      linarith only [h, hg]
    · simp [v, unpack]

/-- The image is the entire grade-one slice of the null cone, not just a subset. -/
theorem range_v : Set.range (v (d := d)) = {u | grade d u = 1 ∧ Q d u = 0} := by
  ext u
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨grade_v z, Q_v z⟩
  · intro hu
    exact ⟨unpack u, v_unpack_of_grade_one_of_Q_eq_zero u hu.1 hu.2⟩

/-- On the grade-one null slice the linear physical coordinate map is injective. -/
theorem coords_injOn_chart : Set.InjOn (coords d) {u | grade d u = 1 ∧ Q d u = 0} := by
  rw [← range_v]
  rintro _ ⟨z, rfl⟩ _ ⟨w, rfl⟩ h
  exact congrArg v (pairCoords_injective (by simpa only [coords_v] using h))

/-! ## Rank-one subspaces and projective incidence -/

/-- Projectivization as an actual vector subspace, not a quotient of labels. -/
def line (z : Point d × Point d) : Submodule ℝ (V d) := ℝ ∙ v z

theorem v_mem_line (z : Point d × Point d) : v z ∈ line z := mem_span_singleton_self _

/-- Grade one fixes the scalar on each physical line. -/
theorem eq_v_of_mem_line_of_grade_one {z : Point d × Point d} {u : V d}
    (hu : u ∈ line z) (hg : grade d u = 1) : u = v z := by
  obtain ⟨c, rfl⟩ := mem_span_singleton.mp hu
  have hc : c = 1 := by simpa using hg
  simp [hc]

theorem line_injective : Function.Injective (line (d := d)) := by
  intro z w h
  exact v_injective <| eq_v_of_mem_line_of_grade_one (h ▸ v_mem_line z) (grade_v z)

@[simp] theorem finrank_line (z : Point d × Point d) : Module.finrank ℝ (line z) = 1 :=
  finrank_span_singleton (v_ne_zero z)

/-- f311's `Perp` with the red argument on the left of `B`: it suffices to test the generators. -/
theorem line_le_orthogonal_iff (z w : Point d × Point d) :
    line w ≤ (B d).orthogonal (line z) ↔ dist z.1 w.1 = dist z.2 w.2 := by
  rw [line, line, span_singleton_le_iff_mem,
    LinearMap.BilinForm.orthogonal_span_singleton_eq_toLin_ker]
  exact B_v_eq_zero_iff z w

theorem line_totallyNull (z : Point d × Point d) : line z ≤ (B d).orthogonal (line z) :=
  (line_le_orthogonal_iff z z).mpr (by simp)

theorem line_le_iff {z : Point d × Point d} {M : Submodule ℝ (V d)} :
    line z ≤ M ↔ v z ∈ M := span_singleton_le_iff_mem ..

/-! ## Finite root instance: size, all ordered flags, and traces in null subspaces -/

open Finset Erdos1083

open scoped Classical in
/-- The same full square of physical lines is used in both colors. -/
def X (P : Finset (Point d)) : Finset (Submodule ℝ (V d)) := (P ×ˢ P).image line

@[simp] theorem mem_X {P : Finset (Point d)} {U : Submodule ℝ (V d)} :
    U ∈ X P ↔ ∃ z ∈ P ×ˢ P, line z = U := by classical exact mem_image

/-- Exactly the null-flat branch of an order-zero canonical carrier (`QuadricCore.Carrier`). -/
theorem null_rank_of_mem_X {P : Finset (Point d)} {U : Submodule ℝ (V d)} (hU : U ∈ X P) :
    (∀ x ∈ U, ∀ y ∈ U, B d x y = 0) ∧ Module.finrank ℝ U = 1 := by
  obtain ⟨z, _, rfl⟩ := mem_X.mp hU
  exact ⟨fun x hx _ hy => line_totallyNull z hy x hx, finrank_line z⟩

@[simp] theorem card_X (P : Finset (Point d)) : (X P).card = P.card ^ 2 := by
  classical
  rw [X, card_image_of_injective _ line_injective, card_product, _root_.sq]

open scoped Classical in
/-- Definitionally f311's `flags (Perp (B d)) (X P) (X P)`, including coincident lines. -/
def lineFlags (P : Finset (Point d)) : Finset (Submodule ℝ (V d) × Submodule ℝ (V d)) :=
  (X P ×ˢ X P).filter fun e => e.2 ≤ (B d).orthogonal e.1

open scoped Classical in
/-- Exact transport as a finset, not just an upper bound or an off-diagonal comparison. -/
theorem lineFlags_eq_image_zeroFlags (P : Finset (Point d)) :
    lineFlags P = (RootEnergy.zeroFlags P).image (Prod.map line line) := by
  classical
  rw [lineFlags, X, ← prodMap_image_product, filter_image]
  congr 1
  ext e
  simp only [mem_filter, mem_product, Prod.map_fst, Prod.map_snd, line_le_orthogonal_iff,
    RootEnergy.mem_zeroFlags, RootEnergy.Compatible, and_assoc]

theorem card_lineFlags (P : Finset (Point d)) :
    (lineFlags P).card = (RootEnergy.zeroFlags P).card := by
  classical
  rw [lineFlags_eq_image_zeroFlags,
    card_image_of_injective _ (line_injective.prodMap line_injective)]

open scoped Classical in
/-- Whole physical lines contained in a vector subspace: f311's `inside (X P) M`. -/
def insideLines (P : Finset (Point d)) (M : Submodule ℝ (V d)) : Finset (Submodule ℝ (V d)) :=
  (X P).filter (· ≤ M)

open scoped Classical in
/-- Pull the container back to its ordered pairs in the physical square. -/
def trace (P : Finset (Point d)) (M : Submodule ℝ (V d)) : Finset (Point d × Point d) :=
  (P ×ˢ P).filter fun z => line z ≤ M

@[simp] theorem mem_trace {P : Finset (Point d)} {M : Submodule ℝ (V d)} {z : Point d × Point d} :
    z ∈ trace P M ↔ z ∈ P ×ˢ P ∧ v z ∈ M := by classical simp [trace, line_le_iff]

open scoped Classical in
theorem insideLines_eq_image_trace (P : Finset (Point d)) (M : Submodule ℝ (V d)) :
    insideLines P M = (trace P M).image line := by classical exact filter_image

theorem card_insideLines (P : Finset (Point d)) (M : Submodule ℝ (V d)) :
    (insideLines P M).card = (trace P M).card := by
  classical
  rw [insideLines_eq_image_trace, card_image_of_injective _ line_injective]

/-- A totally null subspace (not necessarily maximal) has at most one target per source.
This is an exact natural bound, with no nonemptiness or dimension hypothesis. -/
theorem card_insideLines_le (P : Finset (Point d)) {M : Submodule ℝ (V d)}
    (hM : M ≤ (B d).orthogonal M) : (insideLines P M).card ≤ P.card := by
  rw [card_insideLines]
  apply RootEnergy.card_clique_le (fun z hz => (mem_trace.mp hz).1)
  intro z hz w hw
  exact (B_v_eq_zero_iff z w).mp (hM (mem_trace.mp hw).2 _ (mem_trace.mp hz).2)

/-- No rich-maximal-null exception at the integer root radius. For `d ≥ 2`, the size bound
`#P² ≤ R^d` already implies `#P ≤ R^(d-1)`, so even `L = 1` suffices for the *strict* threshold. -/
theorem not_rich_of_size (P : Finset (Point d)) {R L : ℕ} (hd : 2 ≤ d) (hR : 1 ≤ R)
    (hL : 1 ≤ L) (hsize : P.card ^ 2 ≤ R ^ d) {M : Submodule ℝ (V d)}
    (hM : M ≤ (B d).orthogonal M) : ¬ L * R ^ (d - 1) < (insideLines P M).card := by
  have hp : P.card ≤ R ^ (d - 1) := (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp <| calc
    P.card ^ 2 ≤ R ^ d := hsize
    _ ≤ R ^ ((d - 1) * 2) := Nat.pow_le_pow_right hR (by omega)
    _ = (R ^ (d - 1)) ^ 2 := pow_mul ..
  exact not_lt_of_ge <| (card_insideLines_le P hM).trans (hp.trans (Nat.le_mul_of_pos_left _ hL))

end

end RootLift
