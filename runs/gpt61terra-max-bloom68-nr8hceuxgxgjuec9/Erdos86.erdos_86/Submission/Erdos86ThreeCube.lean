import Submission.Erdos86TwoThirds

/-!
# Three-dimensional face bound for square-free cube graphs

This file is independent of the conjecture and its specification.  Its finite
input is the elementary three-face inequality `4 S₂ + 3 S₃ ≤ 3 S₁`.  It is
checked in the kernel for all twelve Boolean edges of a 3-cube; the six
hypotheses exclude its full square faces.  Averaging over distinct ordered
coordinate triples, with exact inclusion-exclusion for the diagonals, gives
the cubic moment bound

    Σ d³ + (4n − 11) Σ d² ≤ (3n² − 5n − 4) Σ d.

Size-biased Jensen yields the exact finite three-face bound and, for all
positive dimensions, the simpler density estimate `√7 − 2 + 1/(2n)`.
-/

open SimpleGraph Finset Erdos86Partial Erdos86TwoThirds

namespace Erdos86ThreeCube

/-- Boolean occupation number, expressed as a natural number. -/
def boolNum (a : Bool) : ℕ := if a then 1 else 0

/-- Contribution of a degree-three star to `4 S₂ + 3 S₃`. -/
def localLeft (x y z : ℕ) : ℕ := 4 * (x*y+x*z+y*z)+3*x*y*z

/-- Contribution of a degree-three star to `3 S₁`. -/
def localRight (x y z : ℕ) : ℕ := 3*(x+y+z)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Exact three-cube inequality.  The arguments are the 12 edges, and each
of the six assumptions says that the four edges of one square are not all
selected.  The eight summands are indexed by the vertices of the cube.
The Boolean enumeration uses Lean's kernel reduction, not native evaluation. -/
theorem three_cube_finite : ∀ (a b c d e f g h x y z w : Bool),
    (a && b && e && f) = false → (c && d && g && h) = false →
    (a && c && x && y) = false → (b && d && z && w) = false →
    (e && g && x && z) = false → (f && h && y && w) = false →
    localLeft (boolNum a) (boolNum e) (boolNum x) +
      localLeft (boolNum a) (boolNum f) (boolNum y) +
      localLeft (boolNum b) (boolNum e) (boolNum z) +
      localLeft (boolNum c) (boolNum g) (boolNum x) +
      localLeft (boolNum b) (boolNum f) (boolNum w) +
      localLeft (boolNum c) (boolNum h) (boolNum y) +
      localLeft (boolNum d) (boolNum g) (boolNum z) +
      localLeft (boolNum d) (boolNum h) (boolNum w) ≤
    localRight (boolNum a) (boolNum e) (boolNum x) +
      localRight (boolNum a) (boolNum f) (boolNum y) +
      localRight (boolNum b) (boolNum e) (boolNum z) +
      localRight (boolNum c) (boolNum g) (boolNum x) +
      localRight (boolNum b) (boolNum f) (boolNum w) +
      localRight (boolNum c) (boolNum h) (boolNum y) +
      localRight (boolNum d) (boolNum g) (boolNum z) +
      localRight (boolNum d) (boolNum h) (boolNum w) := by
  decide

/-- An edge indicator, in Boolean form. -/
noncomputable def edgeBool {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (u : Fin n → Bool) (i : Fin n) : Bool := by
  classical
  exact decide (H.Adj u (flip u i))

lemma boolNum_edgeBool {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (u : Fin n → Bool) (i : Fin n) :
    boolNum (edgeBool H u i) = edgeIndicator H u i := by
  classical
  simp [boolNum, edgeBool, edgeIndicator]

/-- The left side of the three-face inequality at a single vertex. -/
noncomputable def face3Left {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (u : Fin n → Bool) (i j k : Fin n) : ℕ :=
  localLeft (edgeIndicator H u i) (edgeIndicator H u j) (edgeIndicator H u k)

/-- The right side of the three-face inequality at a single vertex. -/
noncomputable def face3Right {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (u : Fin n → Bool) (i j k : Fin n) : ℕ :=
  localRight (edgeIndicator H u i) (edgeIndicator H u j) (edgeIndicator H u k)

/-- The exact finite inequality on the 3-face through `u` with the specified
three distinct coordinate directions. -/
theorem three_face_bound {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hfree : ¬ cycleGraph 4 ⊑ H) (u : Fin n → Bool) (i j k : Fin n)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    face3Left H u i j k + face3Left H (flip u i) i j k +
      face3Left H (flip u j) i j k + face3Left H (flip u k) i j k +
      face3Left H (flip (flip u i) j) i j k +
      face3Left H (flip (flip u i) k) i j k +
      face3Left H (flip (flip u j) k) i j k +
      face3Left H (flip (flip (flip u i) j) k) i j k ≤
    face3Right H u i j k + face3Right H (flip u i) i j k +
      face3Right H (flip u j) i j k + face3Right H (flip u k) i j k +
      face3Right H (flip (flip u i) j) i j k +
      face3Right H (flip (flip u i) k) i j k +
      face3Right H (flip (flip u j) k) i j k +
      face3Right H (flip (flip (flip u i) j) k) i j k := by
  classical
  -- Name the twelve edges at the endpoint with zero in their own direction.
  let a := edgeBool H u i
  let b := edgeBool H (flip u j) i
  let c := edgeBool H (flip u k) i
  let d := edgeBool H (flip (flip u j) k) i
  let e := edgeBool H u j
  let f := edgeBool H (flip u i) j
  let g := edgeBool H (flip u k) j
  let h := edgeBool H (flip (flip u i) k) j
  let x := edgeBool H u k
  let y := edgeBool H (flip u i) k
  let z := edgeBool H (flip u j) k
  let w := edgeBool H (flip (flip u i) j) k
  have hs1 : (a && b && e && f) = false := by
    have hs := square_not_full H hfree u i j hij
    simp only [a, b, e, f, edgeBool, Bool.and_eq_false_iff,
      decide_eq_false_iff_not]
    tauto
  have hs2 : (c && d && g && h) = false := by
    have hs := square_not_full H hfree (flip u k) i j hij
    simp only [c, d, g, h, edgeBool, Bool.and_eq_false_iff,
      decide_eq_false_iff_not]
    rw [flip_commute u j k, flip_commute u i k]
    tauto
  have hs3 : (a && c && x && y) = false := by
    have hs := square_not_full H hfree u i k hik
    simp only [a, c, x, y, edgeBool, Bool.and_eq_false_iff,
      decide_eq_false_iff_not]
    tauto
  have hs4 : (b && d && z && w) = false := by
    have hs := square_not_full H hfree (flip u j) i k hik
    simp only [b, d, z, w, edgeBool, Bool.and_eq_false_iff,
      decide_eq_false_iff_not]
    rw [flip_commute u i j]
    tauto
  have hs5 : (e && g && x && z) = false := by
    have hs := square_not_full H hfree u j k hjk
    simp only [e, g, x, z, edgeBool, Bool.and_eq_false_iff,
      decide_eq_false_iff_not]
    tauto
  have hs6 : (f && h && y && w) = false := by
    have hs := square_not_full H hfree (flip u i) j k hjk
    simp only [f, h, y, w, edgeBool, Bool.and_eq_false_iff,
      decide_eq_false_iff_not]
    tauto
  have hs := three_cube_finite a b c d e f g h x y z w hs1 hs2 hs3 hs4 hs5 hs6
  simp only [a, b, c, d, e, f, g, h, x, y, z, w, boolNum_edgeBool] at hs
  have hiij : edgeIndicator H (flip (flip u i) j) i = edgeIndicator H (flip u j) i := by
    rw [flip_commute u i j, edgeIndicator_flip_self]
  have hiik : edgeIndicator H (flip (flip u i) k) i = edgeIndicator H (flip u k) i := by
    rw [flip_commute u i k, edgeIndicator_flip_self]
  have hjjk : edgeIndicator H (flip (flip u j) k) j = edgeIndicator H (flip u k) j := by
    rw [flip_commute u j k, edgeIndicator_flip_self]
  have hijk_i : edgeIndicator H (flip (flip (flip u i) j) k) i =
      edgeIndicator H (flip (flip u j) k) i := by
    rw [flip_commute u i j, flip_commute (flip u j) i k, edgeIndicator_flip_self]
  have hijk_j : edgeIndicator H (flip (flip (flip u i) j) k) j =
      edgeIndicator H (flip (flip u i) k) j := by
    rw [flip_commute (flip u i) j k, edgeIndicator_flip_self]
  simpa only [face3Left, face3Right, edgeIndicator_flip_self, hiij, hiik, hjjk,
    hijk_i, hijk_j] using hs

/-- Sums over vertices are invariant under three coordinate flips. -/
lemma sum_flip_three {n : ℕ} (i j k : Fin n) (f : (Fin n → Bool) → ℕ) :
    (∑ u, f (Erdos86Partial.flip (Erdos86Partial.flip (Erdos86Partial.flip u i) j) k)) = ∑ u, f u := by
  rw [sum_flip i (fun u => f (Erdos86Partial.flip (Erdos86Partial.flip u j) k)),
    sum_flip j (fun u => f (Erdos86Partial.flip u k)), sum_flip k f]

/-- Averaging the exact local inequality over the eight possible base vertices. -/
theorem three_directions_bound_distinct {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hfree : ¬ cycleGraph 4 ⊑ H) (i j k : Fin n)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (∑ u, face3Left H u i j k) ≤ ∑ u, face3Right H u i j k := by
  classical
  have hsum := Finset.sum_le_sum (s := univ) (fun u _ =>
    three_face_bound H hfree u i j k hij hik hjk)
  simp only [Finset.sum_add_distrib,
    sum_flip i (fun u => face3Left H u i j k),
    sum_flip j (fun u => face3Left H u i j k),
    sum_flip k (fun u => face3Left H u i j k),
    sum_flip_two i j (fun u => face3Left H u i j k),
    sum_flip_two i k (fun u => face3Left H u i j k),
    sum_flip_two j k (fun u => face3Left H u i j k),
    sum_flip_three i j k (fun u => face3Left H u i j k),
    sum_flip i (fun u => face3Right H u i j k),
    sum_flip j (fun u => face3Right H u i j k),
    sum_flip k (fun u => face3Right H u i j k),
    sum_flip_two i j (fun u => face3Right H u i j k),
    sum_flip_two i k (fun u => face3Right H u i j k),
    sum_flip_two j k (fun u => face3Right H u i j k),
    sum_flip_three i j k (fun u => face3Right H u i j k)] at hsum
  omega

lemma cube3_degree_eq_sum {H : SimpleGraph (Fin 3 → Bool)} (u : Fin 3 → Bool) :
    (directions H u).card =
      edgeIndicator H u 0 + edgeIndicator H u 1 + edgeIndicator H u 2 := by
  rw [← sum_edgeIndicator]
  exact Fin.sum_univ_three _

lemma cube3_left_eq_choose {H : SimpleGraph (Fin 3 → Bool)} (u : Fin 3 → Bool) :
    face3Left H u 0 1 2 =
      4 * ((directions H u).card.choose 2) + 3 * ((directions H u).card.choose 3) := by
  classical
  rw [cube3_degree_eq_sum u]
  by_cases h0 : H.Adj u (flip u 0) <;>
  by_cases h1 : H.Adj u (flip u 1) <;>
  by_cases h2 : H.Adj u (flip u 2) <;>
    simp [face3Left, localLeft, edgeIndicator, h0, h1, h2, Nat.choose]

lemma cube3_right_eq_degree {H : SimpleGraph (Fin 3 → Bool)} (u : Fin 3 → Bool) :
    face3Right H u 0 1 2 = 3 * (directions H u).card := by
  rw [cube3_degree_eq_sum u]
  rfl

/-- The Q3 inequality as `4 S₂ + 3 S₃ ≤ 3 S₁`, for the selected-coordinate
  degrees. -/
theorem cube3_choose_bound (H : SimpleGraph (Fin 3 → Bool))
    (hfree : ¬ cycleGraph 4 ⊑ H) :
    4 * (∑ u : Fin 3 → Bool, (directions H u).card.choose 2) +
      3 * (∑ u : Fin 3 → Bool, (directions H u).card.choose 3) ≤
      3 * (∑ u : Fin 3 → Bool, (directions H u).card) := by
  classical
  have h := three_directions_bound_distinct H hfree 0 1 2 (by decide) (by decide) (by decide)
  simp only [cube3_left_eq_choose, cube3_right_eq_degree, Finset.sum_add_distrib,
    ← Finset.mul_sum] at h
  exact h

/-- The Q3 inequality in terms of the actual graph degrees of a cube subgraph. -/
theorem cube3_graph_choose_bound (H : SimpleGraph (Fin 3 → Bool)) [DecidableRel H.Adj]
    (hle : H ≤ hypercube 3) (hfree : ¬ cycleGraph 4 ⊑ H) :
    4 * (∑ u : Fin 3 → Bool, (H.degree u).choose 2) +
      3 * (∑ u : Fin 3 → Bool, (H.degree u).choose 3) ≤
      3 * (∑ u : Fin 3 → Bool, H.degree u) := by
  have h := cube3_choose_bound H hfree
  simp_rw [card_directions_eq_degree H hle] at h
  exact h

/-- Counting the cubic and pair terms over all ordered triples. -/
lemma sum_face3Left {n : ℕ} (H : SimpleGraph (Fin n → Bool)) (u : Fin n → Bool) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, face3Left H u i j k) =
      12 * n * (directions H u).card ^ 2 + 3 * (directions H u).card ^ 3 := by
  classical
  simp only [face3Left, localLeft, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_id, sum_edgeIndicator]
  ring

/-- Counting the first-moment terms over all ordered triples. -/
lemma sum_face3Right {n : ℕ} (H : SimpleGraph (Fin n → Bool)) (u : Fin n → Bool) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, face3Right H u i j k) =
      9 * n ^ 2 * (directions H u).card := by
  classical
  simp only [face3Right, localRight, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id,
    sum_edgeIndicator]
  ring

/-- Sum of the selected-coordinate degrees, regarded as a real number. -/
noncomputable def degreeSum {n : ℕ} (H : SimpleGraph (Fin n → Bool)) : ℝ :=
  ∑ u : Fin n → Bool, ((directions H u).card : ℝ)

/-- Sum of squared selected-coordinate degrees. -/
noncomputable def degreeSquareSum {n : ℕ} (H : SimpleGraph (Fin n → Bool)) : ℝ :=
  ∑ u : Fin n → Bool, ((directions H u).card : ℝ) ^ 2

/-- Sum of cubed selected-coordinate degrees. -/
noncomputable def degreeCubeSum {n : ℕ} (H : SimpleGraph (Fin n → Bool)) : ℝ :=
  ∑ u : Fin n → Bool, ((directions H u).card : ℝ) ^ 3

lemma degreeSum_nonneg {n : ℕ} (H : SimpleGraph (Fin n → Bool)) :
    0 ≤ degreeSum H := by
  unfold degreeSum
  exact Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)

/-- Size-biased Jensen in a division-free form, valid even for an empty graph:
`2t ∑ d² ≤ ∑ d³ + t² ∑ d`. -/
lemma weighted_degree_square {n : ℕ} (H : SimpleGraph (Fin n → Bool)) (t : ℝ) :
    2 * t * degreeSquareSum H ≤ degreeCubeSum H + t ^ 2 * degreeSum H := by
  classical
  have hp (u : Fin n → Bool) :
      2 * t * ((directions H u).card : ℝ) ^ 2 ≤
        ((directions H u).card : ℝ) ^ 3 + t ^ 2 * ((directions H u).card : ℝ) := by
    have hs : 0 ≤ ((directions H u).card : ℝ) *
        (((directions H u).card : ℝ) - t) ^ 2 :=
      mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    nlinarith
  unfold degreeSquareSum degreeCubeSum degreeSum
  calc
    2 * t * (∑ u : Fin n → Bool, ((directions H u).card : ℝ) ^ 2) =
        ∑ u : Fin n → Bool, 2 * t * ((directions H u).card : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
    _ ≤ ∑ u : Fin n → Bool,
          (((directions H u).card : ℝ) ^ 3 + t ^ 2 * ((directions H u).card : ℝ)) :=
      Finset.sum_le_sum (fun u _ => hp u)
    _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]

/-- The earlier square-face moment bound, in the same notation. -/
lemma two_face_moment_bound_real {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hfree : ¬ cycleGraph 4 ⊑ H) :
    3 * degreeSquareSum H ≤ (2 * (n : ℝ) + 1) * degreeSum H := by
  unfold degreeSquareSum degreeSum
  exact_mod_cast Erdos86TwoThirds.degree_moment_bound H hfree

/-- The positive root of `c² + 4c = 3` is above one-half. -/
lemma root_seven_minus_two_ge_half : (1 / 2 : ℝ) ≤ Real.sqrt 7 - 2 := by
  have hs : (5 / 2 : ℝ) ≤ Real.sqrt 7 := by
    apply (Real.le_sqrt (by norm_num) (by norm_num)).2
    norm_num
  linarith

/-- A convenient rational upper bound, strict by one unit after squaring. -/
lemma root_seven_minus_two_lt_31_48 : Real.sqrt 7 - 2 < (31 / 48 : ℝ) := by
  have hs : Real.sqrt 7 < (127 / 48 : ℝ) := by
    apply (Real.sqrt_lt (by norm_num) (by norm_num)).2
    norm_num
  linarith

/-- Inclusion-exclusion for the three diagonals. -/
lemma sum_three_distinct {α : Type*} [Fintype α] [DecidableEq α] (F : α → α → α → ℝ) :
    (∑ i, ∑ j, ∑ k, if i ≠ j ∧ i ≠ k ∧ j ≠ k then F i j k else 0) =
      (∑ i, ∑ j, ∑ k, F i j k) - (∑ i, ∑ k, F i i k) -
        (∑ i, ∑ j, F i j i) - (∑ i, ∑ j, F i j j) + 2 * (∑ i, F i i i) := by
  classical
  have hpoint (i j k : α) :
      (if i ≠ j ∧ i ≠ k ∧ j ≠ k then F i j k else 0) =
        F i j k - (if i = j then F i j k else 0) -
          (if i = k then F i j k else 0) - (if j = k then F i j k else 0) +
          (if i = j then if i = k then 2 * F i j k else 0 else 0) := by
    by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hjk : j = k <;>
      simp_all
    all_goals ring
  simp_rw [hpoint]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.mul_sum]

lemma localLeft_aab (a b : ℕ) (ha : a * a = a) :
    localLeft a a b = 4 * a + 11 * a * b := by
  unfold localLeft
  calc
    _ = 4 * (a * a + a * b + a * b) + 3 * (a * a) * b := by ring
    _ = _ := by rw [ha]; ring

lemma localLeft_aba (a b : ℕ) (ha : a * a = a) :
    localLeft a b a = 4 * a + 11 * a * b := by
  have h : localLeft a b a = localLeft a a b := by unfold localLeft; ring
  rw [h, localLeft_aab a b ha]

lemma localLeft_abb (a b : ℕ) (hb : b * b = b) :
    localLeft a b b = 4 * b + 11 * a * b := by
  have h : localLeft a b b = localLeft b b a := by unfold localLeft; ring
  rw [h, localLeft_aab b a hb]
  ring

lemma localLeft_aaa (a : ℕ) (ha : a * a = a) : localLeft a a a = 15 * a := by
  rw [localLeft_aab a a ha, mul_assoc, ha]
  ring

lemma sum_face3Left_diag1 {n : ℕ} (H : SimpleGraph (Fin n → Bool)) (u : Fin n → Bool) :
    (∑ i : Fin n, ∑ k : Fin n, face3Left H u i i k) =
      4 * n * (directions H u).card + 11 * (directions H u).card ^ 2 := by
  classical
  have h (i k : Fin n) : face3Left H u i i k =
      4 * edgeIndicator H u i + 11 * edgeIndicator H u i * edgeIndicator H u k := by
    exact localLeft_aab _ _ (edgeIndicator_mul_self H u i)
  simp_rw [h]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_id, sum_edgeIndicator]
  ring

lemma sum_face3Left_diag2 {n : ℕ} (H : SimpleGraph (Fin n → Bool)) (u : Fin n → Bool) :
    (∑ i : Fin n, ∑ j : Fin n, face3Left H u i j i) =
      4 * n * (directions H u).card + 11 * (directions H u).card ^ 2 := by
  classical
  have h (i j : Fin n) : face3Left H u i j i =
      4 * edgeIndicator H u i + 11 * edgeIndicator H u i * edgeIndicator H u j := by
    exact localLeft_aba _ _ (edgeIndicator_mul_self H u i)
  simp_rw [h]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_id, sum_edgeIndicator]
  ring

lemma sum_face3Left_diag3 {n : ℕ} (H : SimpleGraph (Fin n → Bool)) (u : Fin n → Bool) :
    (∑ i : Fin n, ∑ j : Fin n, face3Left H u i j j) =
      4 * n * (directions H u).card + 11 * (directions H u).card ^ 2 := by
  classical
  have h (i j : Fin n) : face3Left H u i j j =
      4 * edgeIndicator H u j + 11 * edgeIndicator H u i * edgeIndicator H u j := by
    exact localLeft_abb _ _ (edgeIndicator_mul_self H u j)
  simp_rw [h]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_id, sum_edgeIndicator]
  ring

lemma sum_face3Left_all_diag {n : ℕ} (H : SimpleGraph (Fin n → Bool)) (u : Fin n → Bool) :
    (∑ i : Fin n, face3Left H u i i i) = 15 * (directions H u).card := by
  classical
  have h (i : Fin n) : face3Left H u i i i = 15 * edgeIndicator H u i := by
    exact localLeft_aaa _ (edgeIndicator_mul_self H u i)
  simp_rw [h]
  rw [← Finset.mul_sum, sum_edgeIndicator]

lemma sum_face3Right_diag1 {n : ℕ} (H : SimpleGraph (Fin n → Bool)) (u : Fin n → Bool) :
    (∑ i : Fin n, ∑ k : Fin n, face3Right H u i i k) =
      9 * n * (directions H u).card := by
  classical
  simp only [face3Right, localRight, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id,
    sum_edgeIndicator]
  ring

lemma sum_face3Right_diag2 {n : ℕ} (H : SimpleGraph (Fin n → Bool)) (u : Fin n → Bool) :
    (∑ i : Fin n, ∑ j : Fin n, face3Right H u i j i) =
      9 * n * (directions H u).card := by
  classical
  simp only [face3Right, localRight, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id,
    sum_edgeIndicator]
  ring

lemma sum_face3Right_diag3 {n : ℕ} (H : SimpleGraph (Fin n → Bool)) (u : Fin n → Bool) :
    (∑ i : Fin n, ∑ j : Fin n, face3Right H u i j j) =
      9 * n * (directions H u).card := by
  classical
  simp only [face3Right, localRight, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id,
    sum_edgeIndicator]
  ring

lemma sum_face3Right_all_diag {n : ℕ} (H : SimpleGraph (Fin n → Bool)) (u : Fin n → Bool) :
    (∑ i : Fin n, face3Right H u i i i) = 9 * (directions H u).card := by
  classical
  simp only [face3Right, localRight, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_edgeIndicator]
  ring

lemma sum_distinct_face3Left {n : ℕ} (H : SimpleGraph (Fin n → Bool)) (u : Fin n → Bool) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      if i ≠ j ∧ i ≠ k ∧ j ≠ k then (face3Left H u i j k : ℝ) else 0) =
      3 * ((directions H u).card : ℝ) ^ 3 +
      (12 * (n : ℝ) - 33) * ((directions H u).card : ℝ) ^ 2 +
      (30 - 12 * (n : ℝ)) * ((directions H u).card : ℝ) := by
  classical
  rw [sum_three_distinct]
  simp only [← Nat.cast_sum, sum_face3Left, sum_face3Left_diag1, sum_face3Left_diag2,
    sum_face3Left_diag3, sum_face3Left_all_diag, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  ring

lemma sum_distinct_face3Right {n : ℕ} (H : SimpleGraph (Fin n → Bool)) (u : Fin n → Bool) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      if i ≠ j ∧ i ≠ k ∧ j ≠ k then (face3Right H u i j k : ℝ) else 0) =
      9 * ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 2) * ((directions H u).card : ℝ) := by
  classical
  rw [sum_three_distinct]
  simp only [← Nat.cast_sum, sum_face3Right, sum_face3Right_diag1, sum_face3Right_diag2,
    sum_face3Right_diag3, sum_face3Right_all_diag, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  ring

lemma sum_three_directions_vertices_comm_real {n : ℕ}
    (F : Fin n → Fin n → Fin n → (Fin n → Bool) → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ u : Fin n → Bool, F i j k u) =
      ∑ u : Fin n → Bool, ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, F i j k u := by
  classical
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n, ∑ u : Fin n → Bool, ∑ k : Fin n, F i j k u := by
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      exact Finset.sum_comm
    _ = ∑ i : Fin n, ∑ u : Fin n → Bool, ∑ j : Fin n, ∑ k : Fin n, F i j k u := by
      apply Finset.sum_congr rfl; intro i _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- Exact global cubic moment inequality obtained by averaging the Q3
inequality over all distinct ordered triples of directions. -/
theorem exact_cubic_moment_bound {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hfree : ¬ cycleGraph 4 ⊑ H) :
    degreeCubeSum H + (4 * (n : ℝ) - 11) * degreeSquareSum H ≤
      (3 * (n : ℝ) ^ 2 - 5 * (n : ℝ) - 4) * degreeSum H := by
  classical
  have h3 (i j k : Fin n) :
      (∑ u : Fin n → Bool,
        if i ≠ j ∧ i ≠ k ∧ j ≠ k then (face3Left H u i j k : ℝ) else 0) ≤
      ∑ u : Fin n → Bool,
        if i ≠ j ∧ i ≠ k ∧ j ≠ k then (face3Right H u i j k : ℝ) else 0 := by
    by_cases hd : i ≠ j ∧ i ≠ k ∧ j ≠ k
    · simp only [if_pos hd]
      exact_mod_cast three_directions_bound_distinct H hfree i j k hd.1 hd.2.1 hd.2.2
    · simp [hd]
  have hsum :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ u : Fin n → Bool,
        if i ≠ j ∧ i ≠ k ∧ j ≠ k then (face3Left H u i j k : ℝ) else 0) ≤
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ u : Fin n → Bool,
        if i ≠ j ∧ i ≠ k ∧ j ≠ k then (face3Right H u i j k : ℝ) else 0 := by
    apply Finset.sum_le_sum; intro i _
    apply Finset.sum_le_sum; intro j _
    apply Finset.sum_le_sum; intro k _
    exact h3 i j k
  rw [sum_three_directions_vertices_comm_real (fun i j k u =>
        if i ≠ j ∧ i ≠ k ∧ j ≠ k then (face3Left H u i j k : ℝ) else 0),
      sum_three_directions_vertices_comm_real (fun i j k u =>
        if i ≠ j ∧ i ≠ k ∧ j ≠ k then (face3Right H u i j k : ℝ) else 0)] at hsum
  simp only [sum_distinct_face3Left, sum_distinct_face3Right, Finset.sum_add_distrib,
    ← Finset.mul_sum] at hsum
  change 3 * degreeCubeSum H + (12 * (n : ℝ) - 33) * degreeSquareSum H +
      (30 - 12 * (n : ℝ)) * degreeSum H ≤
    9 * ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 2) * degreeSum H at hsum
  nlinarith [hsum]

/-- Exact averaged three-face inequality in falling-factorial form.  With
`T₂ = ∑ d(d-1)` and `T₃ = ∑ d(d-1)(d-2)`, this is
`4(n-2)T₂ + T₃ ≤ 3(n-1)(n-2) ∑ d`. -/
theorem factorial_degree_moment_bound {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hfree : ¬ cycleGraph 4 ⊑ H) :
    4 * ((n : ℝ) - 2) *
        (∑ u : Fin n → Bool, ((directions H u).card : ℝ) *
          (((directions H u).card : ℝ) - 1)) +
      (∑ u : Fin n → Bool, ((directions H u).card : ℝ) *
          (((directions H u).card : ℝ) - 1) * (((directions H u).card : ℝ) - 2)) ≤
      3 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * degreeSum H := by
  classical
  have h2 : (∑ u : Fin n → Bool, ((directions H u).card : ℝ) *
          (((directions H u).card : ℝ) - 1)) = degreeSquareSum H - degreeSum H := by
    unfold degreeSquareSum degreeSum
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro u _
    ring
  have h3 : (∑ u : Fin n → Bool, ((directions H u).card : ℝ) *
          (((directions H u).card : ℝ) - 1) * (((directions H u).card : ℝ) - 2)) =
      degreeCubeSum H - 3 * degreeSquareSum H + 2 * degreeSum H := by
    unfold degreeCubeSum degreeSquareSum degreeSum
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    ring
  rw [h2, h3]
  have h := exact_cubic_moment_bound H hfree
  nlinarith

/-- The exact averaged Q3 inequality and weighted Jensen yield the sharp
quadratic root coming from three-face counting. -/
theorem exact_degree_moment_bound {n : ℕ} (hn : 3 ≤ n)
    (H : SimpleGraph (Fin n → Bool)) (hfree : ¬ cycleGraph 4 ⊑ H) :
    degreeSquareSum H ≤
      ((Real.sqrt (28 * (n : ℝ) ^ 2 - 108 * (n : ℝ) + 105) -
        4 * (n : ℝ) + 11) / 2) * degreeSum H := by
  classical
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hSnonneg := degreeSum_nonneg H
  by_cases hzero : degreeSum H = 0
  · have htwo := two_face_moment_bound_real H hfree
    rw [hzero] at htwo ⊢
    nlinarith
  · have hSpos : 0 < degreeSum H := lt_of_le_of_ne hSnonneg (Ne.symm hzero)
    let x : ℝ := degreeSquareSum H / degreeSum H
    have hQ : degreeSquareSum H = x * degreeSum H := by
      dsimp [x]
      field_simp [ne_of_gt hSpos]
    have hQnonneg : 0 ≤ degreeSquareSum H := by
      unfold degreeSquareSum
      exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hxnonneg : 0 ≤ x := div_nonneg hQnonneg hSpos.le
    have hjens := weighted_degree_square H x
    have hcub := exact_cubic_moment_bound H hfree
    rw [hQ] at hjens hcub
    have hxscaled : degreeSum H *
        (x ^ 2 + (4 * (n : ℝ) - 11) * x) ≤
        degreeSum H * (3 * (n : ℝ) ^ 2 - 5 * (n : ℝ) - 4) := by
      nlinarith [hjens, hcub]
    have hxquad := le_of_mul_le_mul_left hxscaled hSpos
    have hsq : (2 * x + 4 * (n : ℝ) - 11) ^ 2 ≤
        28 * (n : ℝ) ^ 2 - 108 * (n : ℝ) + 105 := by
      nlinarith [hxquad]
    have hlin : 0 ≤ 2 * x + 4 * (n : ℝ) - 11 := by linarith
    have hrad : 0 ≤ 28 * (n : ℝ) ^ 2 - 108 * (n : ℝ) + 105 := by
      nlinarith [sq_nonneg (2 * x + 4 * (n : ℝ) - 11)]
    have hroot := (Real.le_sqrt hlin hrad).2 hsq
    have hxroot : x ≤ (Real.sqrt (28 * (n : ℝ) ^ 2 - 108 * (n : ℝ) + 105) -
        4 * (n : ℝ) + 11) / 2 := by linarith
    rw [hQ]
    exact mul_le_mul_of_nonneg_right hxroot hSnonneg

lemma exact_bound_coefficient_nonneg {n : ℕ} (hn : 3 ≤ n) :
    0 ≤ (Real.sqrt (28 * (n : ℝ) ^ 2 - 108 * (n : ℝ) + 105) -
        4 * (n : ℝ) + 11) / 2 := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hlin : 0 ≤ 4 * (n : ℝ) - 11 := by linarith
  have hsq : (4 * (n : ℝ) - 11) ^ 2 ≤ 28 * (n : ℝ) ^ 2 - 108 * (n : ℝ) + 105 := by
    nlinarith [sq_nonneg ((n : ℝ) - 3)]
  have hrad : 0 ≤ 28 * (n : ℝ) ^ 2 - 108 * (n : ℝ) + 105 := by
    nlinarith [sq_nonneg (4 * (n : ℝ) - 11)]
  have hroot := (Real.le_sqrt hlin hrad).2 hsq
  linarith

/-- A simple uniform majorant for the exact finite root. -/
lemma exact_coefficient_le_root {n : ℕ} (hn : 3 ≤ n) :
    (Real.sqrt (28 * (n : ℝ) ^ 2 - 108 * (n : ℝ) + 105) -
      4 * (n : ℝ) + 11) / 2 ≤
      (Real.sqrt 7 - 2) * (n : ℝ) + 1 / 2 := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hnnonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hLo : (5 / 2 : ℝ) ≤ Real.sqrt 7 := by linarith [root_seven_minus_two_ge_half]
  have hHi : Real.sqrt 7 ≤ (53 / 20 : ℝ) := by linarith [root_seven_minus_two_lt_31_48]
  have hprodLo := mul_nonneg (sub_nonneg.mpr hLo) hnnonneg
  have hprodHi := mul_nonneg (sub_nonneg.mpr hHi) hnnonneg
  have hlin : 0 ≤ 2 * Real.sqrt 7 * (n : ℝ) - 10 := by nlinarith [hprodLo]
  have hident : (2 * Real.sqrt 7 * (n : ℝ) - 10) ^ 2 =
      28 * (n : ℝ) ^ 2 - 40 * Real.sqrt 7 * (n : ℝ) + 100 := by
    calc
      _ = 4 * (Real.sqrt 7) ^ 2 * (n : ℝ) ^ 2 -
          40 * Real.sqrt 7 * (n : ℝ) + 100 := by ring
      _ = _ := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]; ring
  have hsq : 28 * (n : ℝ) ^ 2 - 108 * (n : ℝ) + 105 ≤
      (2 * Real.sqrt 7 * (n : ℝ) - 10) ^ 2 := by
    rw [hident]
    nlinarith [hprodHi]
  have hroot : Real.sqrt (28 * (n : ℝ) ^ 2 - 108 * (n : ℝ) + 105) ≤
      2 * Real.sqrt 7 * (n : ℝ) - 10 := (Real.sqrt_le_iff).2 ⟨hlin, hsq⟩
  linarith

/-- The relative second moment with asymptotically optimal three-face
coefficient and an explicit `1/(2n)` correction. -/
theorem degree_moment_bound {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hfree : ¬ cycleGraph 4 ⊑ H) :
    degreeSquareSum H ≤ ((Real.sqrt 7 - 2) * (n : ℝ) + 1 / 2) * degreeSum H := by
  have hS := degreeSum_nonneg H
  by_cases hn3 : 3 ≤ n
  · exact (exact_degree_moment_bound hn3 H hfree).trans
      (mul_le_mul_of_nonneg_right (exact_coefficient_le_root hn3) hS)
  · have hn2 : n ≤ 2 := by omega
    have hn2R : (n : ℝ) ≤ 2 := by exact_mod_cast hn2
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hc : (3 / 5 : ℝ) ≤ Real.sqrt 7 - 2 := by
      have hs : (13 / 5 : ℝ) ≤ Real.sqrt 7 := by
        apply (Real.le_sqrt (by norm_num) (by norm_num)).2
        norm_num
      linarith
    have hprod := mul_nonneg (sub_nonneg.mpr hc) hn0
    have hcoeff : 2 * (n : ℝ) + 1 ≤ 3 * ((Real.sqrt 7 - 2) * (n : ℝ) + 1 / 2) := by
      nlinarith [hprod]
    have hscaled := mul_le_mul_of_nonneg_right hcoeff hS
    have htwo := two_face_moment_bound_real H hfree
    nlinarith [hscaled, htwo]

/-- Convert any relative square-moment bound into a first-moment bound. -/
lemma sum_degree_le_of_moment {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (b : ℝ) (hb : 0 ≤ b) (hm : degreeSquareSum H ≤ b * degreeSum H) :
    degreeSum H ≤ b * (2 : ℝ) ^ n := by
  classical
  have hS := degreeSum_nonneg H
  have hNpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hcs : degreeSum H ^ 2 ≤ (2 : ℝ) ^ n * degreeSquareSum H := by
    unfold degreeSum degreeSquareSum
    simpa using (sq_sum_le_card_mul_sum_sq (s := univ)
      (f := fun u : Fin n → Bool => ((directions H u).card : ℝ)))
  by_cases hzero : degreeSum H = 0
  · rw [hzero]; positivity
  · have hSpos : 0 < degreeSum H := lt_of_le_of_ne hS (Ne.symm hzero)
    have hquad : degreeSum H ^ 2 ≤ (2 : ℝ) ^ n * (b * degreeSum H) :=
      hcs.trans (mul_le_mul_of_nonneg_left hm hNpos.le)
    apply le_of_mul_le_mul_left (a0 := hSpos)
    nlinarith [hquad]

/-- For subgraphs of the cube, the first moment is twice the number of edges. -/
lemma degreeSum_eq_twice_edges {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hle : H ≤ hypercube n) : degreeSum H = 2 * (H.edgeSet.ncard : ℝ) := by
  unfold degreeSum
  exact_mod_cast sum_card_directions H hle

/-- Exact cubic inequality in terms of the ordinary graph degrees. -/
theorem exact_graph_cubic_moment_bound {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    [DecidableRel H.Adj] (hle : H ≤ hypercube n) (hfree : ¬ cycleGraph 4 ⊑ H) :
    (∑ u : Fin n → Bool, (H.degree u : ℝ) ^ 3) +
        (4 * (n : ℝ) - 11) * (∑ u : Fin n → Bool, (H.degree u : ℝ) ^ 2) ≤
      (3 * (n : ℝ) ^ 2 - 5 * (n : ℝ) - 4) *
        (∑ u : Fin n → Bool, (H.degree u : ℝ)) := by
  have h := exact_cubic_moment_bound H hfree
  unfold degreeSum degreeSquareSum degreeCubeSum at h
  simp_rw [card_directions_eq_degree H hle] at h
  exact h

/-- Relative degree-moment estimate in terms of the ordinary graph degrees. -/
theorem graph_degree_moment_bound {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    [DecidableRel H.Adj] (hle : H ≤ hypercube n) (hfree : ¬ cycleGraph 4 ⊑ H) :
    (∑ u : Fin n → Bool, (H.degree u : ℝ) ^ 2) ≤
      ((Real.sqrt 7 - 2) * (n : ℝ) + 1 / 2) *
        (∑ u : Fin n → Bool, (H.degree u : ℝ)) := by
  have h := degree_moment_bound H hfree
  unfold degreeSum degreeSquareSum at h
  simp_rw [card_directions_eq_degree H hle] at h
  exact h

/-- Exact finite three-face bound for the ordinary graph degree moments. -/
theorem exact_graph_degree_moment_bound {n : ℕ} (hn : 3 ≤ n)
    (H : SimpleGraph (Fin n → Bool)) [DecidableRel H.Adj]
    (hle : H ≤ hypercube n) (hfree : ¬ cycleGraph 4 ⊑ H) :
    (∑ u : Fin n → Bool, (H.degree u : ℝ) ^ 2) ≤
      ((Real.sqrt (28 * (n : ℝ) ^ 2 - 108 * (n : ℝ) + 105) -
        4 * (n : ℝ) + 11) / 2) * (∑ u : Fin n → Bool, (H.degree u : ℝ)) := by
  have h := exact_degree_moment_bound hn H hfree
  unfold degreeSum degreeSquareSum at h
  simp_rw [card_directions_eq_degree H hle] at h
  exact h

/-- The corresponding exact finite-density bound from three-faces. -/
theorem exact_square_free_density_bound {n : ℕ} (hn : 3 ≤ n)
    (H : SimpleGraph (Fin n → Bool)) (hle : H ≤ hypercube n)
    (hfree : ¬ cycleGraph 4 ⊑ H) :
    (H.edgeSet.ncard : ℝ) / ((n : ℝ) * 2 ^ (n - 1)) ≤
      (Real.sqrt (28 * (n : ℝ) ^ 2 - 108 * (n : ℝ) + 105) -
        4 * (n : ℝ) + 11) / (2 * (n : ℝ)) := by
  classical
  let b : ℝ := (Real.sqrt (28 * (n : ℝ) ^ 2 - 108 * (n : ℝ) + 105) -
        4 * (n : ℝ) + 11) / 2
  have hb : 0 ≤ b := exact_bound_coefficient_nonneg hn
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hNpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hm : degreeSquareSum H ≤ b * degreeSum H := exact_degree_moment_bound hn H hfree
  have hsum := sum_degree_le_of_moment H b hb hm
  rw [degreeSum_eq_twice_edges H hle] at hsum
  rw [← edgeDensity_eq_normalized hnpos H]
  change (2 * (H.edgeSet.ncard : ℝ)) / ((n : ℝ) * (2 : ℝ) ^ n) ≤ _
  apply (div_le_iff₀ (mul_pos hnR hNpos)).2
  have hid : ((Real.sqrt (28 * (n : ℝ) ^ 2 - 108 * (n : ℝ) + 105) -
      4 * (n : ℝ) + 11) / (2 * (n : ℝ))) * ((n : ℝ) * (2 : ℝ) ^ n) =
      b * (2 : ℝ) ^ n := by
    dsimp [b]
    field_simp [ne_of_gt hnR]
  rw [hid]
  exact hsum

/-- Explicit density estimate with the full `√7 - 2` coefficient. -/
theorem square_free_density_bound {n : ℕ} (hn : 0 < n)
    (H : SimpleGraph (Fin n → Bool)) (hle : H ≤ hypercube n)
    (hfree : ¬ cycleGraph 4 ⊑ H) :
    (H.edgeSet.ncard : ℝ) / ((n : ℝ) * 2 ^ (n - 1)) ≤
      Real.sqrt 7 - 2 + 1 / (2 * (n : ℝ)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hN : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hcpos : 0 < Real.sqrt 7 - 2 := by linarith [root_seven_minus_two_ge_half]
  have hb : 0 ≤ (Real.sqrt 7 - 2) * (n : ℝ) + 1 / 2 := by positivity
  have hs := sum_degree_le_of_moment H _ hb (degree_moment_bound H hfree)
  rw [degreeSum_eq_twice_edges H hle] at hs
  rw [← edgeDensity_eq_normalized hn H]
  change (2 * (H.edgeSet.ncard : ℝ)) / ((n : ℝ) * (2 : ℝ) ^ n) ≤ _
  apply (div_le_iff₀ (mul_pos hnR hN)).2
  have hid : (Real.sqrt 7 - 2 + 1 / (2 * (n : ℝ))) * ((n : ℝ) * (2 : ℝ) ^ n) =
      ((Real.sqrt 7 - 2) * (n : ℝ) + 1 / 2) * (2 : ℝ) ^ n := by
    field_simp [ne_of_gt hnR]
  rw [hid]
  exact hs

/-- The exact three-face estimate is strictly stronger than the earlier bound
in every dimension at least five. -/
theorem exact_three_face_bound_lt_two_thirds {n : ℕ} (hn : 5 ≤ n) :
    (Real.sqrt (28 * (n : ℝ) ^ 2 - 108 * (n : ℝ) + 105) -
      4 * (n : ℝ) + 11) / (2 * (n : ℝ)) < 2 / 3 + 1 / (3 * (n : ℝ)) := by
  have hnR : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hp1 : 0 < (n : ℝ) - 1 := by linarith
  have hp4 : 0 < (n : ℝ) - 4 := by linarith
  have hlin : 0 < (16 * (n : ℝ) - 31) / 3 := by linarith
  have hsq : 28 * (n : ℝ) ^ 2 - 108 * (n : ℝ) + 105 <
      ((16 * (n : ℝ) - 31) / 3) ^ 2 := by
    nlinarith [mul_pos hp1 hp4]
  have hroot := (Real.sqrt_lt' hlin).2 hsq
  apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))).2
  have hid : (2 / 3 + 1 / (3 * (n : ℝ))) * (2 * (n : ℝ)) =
      (4 * (n : ℝ) + 2) / 3 := by
    field_simp [ne_of_gt hnpos]
    ring
  rw [hid]
  linarith

/-- Exact relative degree-moment bound, normalized by `n * ∑ d`, in the
nonempty case. -/
theorem exact_relative_degree_moment_bound {n : ℕ} (hn : 3 ≤ n)
    (H : SimpleGraph (Fin n → Bool)) (hfree : ¬ cycleGraph 4 ⊑ H)
    (hS : 0 < degreeSum H) :
    degreeSquareSum H / ((n : ℝ) * degreeSum H) ≤
      (Real.sqrt (28 * (n : ℝ) ^ 2 - 108 * (n : ℝ) + 105) -
        4 * (n : ℝ) + 11) / (2 * (n : ℝ)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply (div_le_iff₀ (mul_pos hnR hS)).2
  have hid : ((Real.sqrt (28 * (n : ℝ) ^ 2 - 108 * (n : ℝ) + 105) -
      4 * (n : ℝ) + 11) / (2 * (n : ℝ))) * ((n : ℝ) * degreeSum H) =
      ((Real.sqrt (28 * (n : ℝ) ^ 2 - 108 * (n : ℝ) + 105) -
        4 * (n : ℝ) + 11) / 2) * degreeSum H := by
    field_simp [ne_of_gt hnR]
  rw [hid]
  exact exact_degree_moment_bound hn H hfree

/-- The simple asymptotic relative-moment bound, normalized by `n * ∑ d`. -/
theorem relative_degree_moment_bound {n : ℕ} (hn : 0 < n)
    (H : SimpleGraph (Fin n → Bool)) (hfree : ¬ cycleGraph 4 ⊑ H)
    (hS : 0 < degreeSum H) :
    degreeSquareSum H / ((n : ℝ) * degreeSum H) ≤
      Real.sqrt 7 - 2 + 1 / (2 * (n : ℝ)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  apply (div_le_iff₀ (mul_pos hnR hS)).2
  have hid : (Real.sqrt 7 - 2 + 1 / (2 * (n : ℝ))) * ((n : ℝ) * degreeSum H) =
      ((Real.sqrt 7 - 2) * (n : ℝ) + 1 / 2) * degreeSum H := by
    field_simp [ne_of_gt hnR]
  rw [hid]
  exact degree_moment_bound H hfree

/-- A purely rational relative-moment estimate with `31/48 < 2/3`. -/
theorem degree_moment_bound_rational {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hfree : ¬ cycleGraph 4 ⊑ H) :
    degreeSquareSum H ≤ ((31 / 48 : ℝ) * (n : ℝ) + 1 / 2) * degreeSum H := by
  have hc := root_seven_minus_two_lt_31_48.le
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hcoef := mul_le_mul_of_nonneg_right hc hn
  have hscaled := mul_le_mul_of_nonneg_right (add_le_add_right hcoef (1 / 2)) (degreeSum_nonneg H)
  exact (degree_moment_bound H hfree).trans (by simpa only [add_comm] using hscaled)

/-- The simple density estimate in doubled-edge normalization. -/
theorem square_free_doubled_density_bound {n : ℕ} (hn : 0 < n)
    (H : SimpleGraph (Fin n → Bool)) (hle : H ≤ hypercube n)
    (hfree : ¬ cycleGraph 4 ⊑ H) :
    (2 * (H.edgeSet.ncard : ℝ)) / ((n : ℝ) * 2 ^ n) ≤
      Real.sqrt 7 - 2 + 1 / (2 * (n : ℝ)) := by
  change edgeDensity H ≤ _
  rw [edgeDensity_eq_normalized hn H]
  exact square_free_density_bound hn H hle hfree

/-- The simple bound with the actual edge count of the full cube. -/
theorem square_free_density_ratio_bound {n : ℕ} (hn : 0 < n)
    (H : SimpleGraph (Fin n → Bool)) (hle : H ≤ hypercube n)
    (hfree : ¬ cycleGraph 4 ⊑ H) :
    (H.edgeSet.ncard : ℝ) / ((hypercube n).edgeSet.ncard : ℝ) ≤
      Real.sqrt 7 - 2 + 1 / (2 * (n : ℝ)) := by
  simpa only [cube_edges, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
    square_free_density_bound hn H hle hfree

/-- The exact finite bound with the actual edge count of the full cube. -/
theorem exact_square_free_density_ratio_bound {n : ℕ} (hn : 3 ≤ n)
    (H : SimpleGraph (Fin n → Bool)) (hle : H ≤ hypercube n)
    (hfree : ¬ cycleGraph 4 ⊑ H) :
    (H.edgeSet.ncard : ℝ) / ((hypercube n).edgeSet.ncard : ℝ) ≤
      (Real.sqrt (28 * (n : ℝ) ^ 2 - 108 * (n : ℝ) + 105) -
        4 * (n : ℝ) + 11) / (2 * (n : ℝ)) := by
  simpa only [cube_edges, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
    exact_square_free_density_bound hn H hle hfree

/-- A transparent rational version of the simple density estimate. -/
theorem square_free_density_bound_rational {n : ℕ} (hn : 0 < n)
    (H : SimpleGraph (Fin n → Bool)) (hle : H ≤ hypercube n)
    (hfree : ¬ cycleGraph 4 ⊑ H) :
    (H.edgeSet.ncard : ℝ) / ((n : ℝ) * 2 ^ (n - 1)) ≤
      31 / 48 + 1 / (2 * (n : ℝ)) := by
  have hs := square_free_density_bound hn H hle hfree
  linarith [root_seven_minus_two_lt_31_48]

/-- Taking the minimum never weakens the earlier two-thirds estimate. -/
theorem square_free_density_min_bound {n : ℕ} (hn : 0 < n)
    (H : SimpleGraph (Fin n → Bool)) (hle : H ≤ hypercube n)
    (hfree : ¬ cycleGraph 4 ⊑ H) :
    edgeDensity H ≤ min (2 / 3 + 1 / (3 * (n : ℝ)))
      (Real.sqrt 7 - 2 + 1 / (2 * (n : ℝ))) := by
  apply le_min
  · exact Erdos86TwoThirds.square_free_doubled_density_bound hn H hle hfree
  · exact square_free_doubled_density_bound hn H hle hfree

/-- For `n ≥ 3` one can instead take the minimum with the exact three-face
root.  The second term is strictly smaller for every `n ≥ 5`. -/
theorem square_free_density_exact_min_bound {n : ℕ} (hn : 3 ≤ n)
    (H : SimpleGraph (Fin n → Bool)) (hle : H ≤ hypercube n)
    (hfree : ¬ cycleGraph 4 ⊑ H) :
    edgeDensity H ≤ min (2 / 3 + 1 / (3 * (n : ℝ)))
      ((Real.sqrt (28 * (n : ℝ) ^ 2 - 108 * (n : ℝ) + 105) -
        4 * (n : ℝ) + 11) / (2 * (n : ℝ))) := by
  have hnpos : 0 < n := by omega
  apply le_min
  · exact Erdos86TwoThirds.square_free_doubled_density_bound hnpos H hle hfree
  · rw [edgeDensity_eq_normalized hnpos H]
    exact exact_square_free_density_bound hn H hle hfree

/-- Even the simple `√7 - 2 + 1/(2n)` bound is strictly better than the
previous two-face bound from dimension eight onward. -/
theorem three_face_bound_lt_two_thirds {n : ℕ} (hn : 8 ≤ n) :
    Real.sqrt 7 - 2 + 1 / (2 * (n : ℝ)) < 2 / 3 + 1 / (3 * (n : ℝ)) := by
  have hnR : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hfrac : (1 : ℝ) / (6 * (n : ℝ)) ≤ 1 / 48 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 6 * (n : ℝ))).2
    linarith
  have hid : (1 : ℝ) / (2 * (n : ℝ)) =
      1 / (3 * (n : ℝ)) + 1 / (6 * (n : ℝ)) := by
    field_simp [ne_of_gt hnpos]
    ring
  linarith [root_seven_minus_two_lt_31_48]

/-- Consequently, every square-free subgraph lies strictly below the old
finite two-thirds upper bound as soon as `n ≥ 5`. -/
theorem square_free_density_lt_two_thirds {n : ℕ} (hn : 5 ≤ n)
    (H : SimpleGraph (Fin n → Bool)) (hle : H ≤ hypercube n)
    (hfree : ¬ cycleGraph 4 ⊑ H) :
    (H.edgeSet.ncard : ℝ) / ((n : ℝ) * 2 ^ (n - 1)) <
      2 / 3 + 1 / (3 * (n : ℝ)) := by
  have hn3 : 3 ≤ n := by omega
  exact lt_of_le_of_lt (exact_square_free_density_bound hn3 H hle hfree)
    (exact_three_face_bound_lt_two_thirds hn)

/-- Any density strictly above `√7 - 2` forces a square in every sufficiently
large dimension. -/
theorem square_in_dense_subgraph_eventually (δ : ℝ) (hδ : Real.sqrt 7 - 2 < δ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ H : SimpleGraph (Fin n → Bool),
      H ≤ hypercube n →
      δ * n * 2 ^ (n - 1 : ℕ) ≤ (H.edgeSet.ncard : ℝ) →
      cycleGraph 4 ⊑ H := by
  have hgap : 0 < δ - (Real.sqrt 7 - 2) := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt ((1 : ℝ) / (2 * (δ - (Real.sqrt 7 - 2))))
  filter_upwards [Filter.eventually_ge_atTop (max m 1)] with n hn H hle hsize
  by_contra hfree
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hnm : m ≤ n := le_trans (le_max_left m 1) hn
  have hnmR : (m : ℝ) ≤ n := by exact_mod_cast hnm
  have hnlarge : (1 : ℝ) / (2 * (δ - (Real.sqrt 7 - 2))) < n := lt_of_lt_of_le hm hnmR
  have hsmall : (1 : ℝ) / (2 * (n : ℝ)) < δ - (Real.sqrt 7 - 2) := by
    apply (div_lt_iff₀ (by positivity)).2
    have ht := (div_lt_iff₀ (show (0 : ℝ) < 2 * (δ - (Real.sqrt 7 - 2)) by positivity)).1 hnlarge
    nlinarith [ht]
  have hp : (0 : ℝ) < (2 : ℝ) ^ (n - 1 : ℕ) := by positivity
  have hdensity : δ ≤ (H.edgeSet.ncard : ℝ) / ((n : ℝ) * 2 ^ (n - 1 : ℕ)) := by
    apply (le_div_iff₀ (mul_pos hnR hp)).2
    simpa only [mul_assoc] using hsize
  have hupper := square_free_density_bound hnpos H hle hfree
  linarith

/-- Uniformly over square-free cube subgraphs, the density is at most
`√7 - 2 + o(1)`. -/
theorem density_eventually_lt_three_cube_add (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ H : SimpleGraph (Fin n → Bool),
      H ≤ hypercube n → ¬ cycleGraph 4 ⊑ H → edgeDensity H < Real.sqrt 7 - 2 + ε := by
  have hδ : Real.sqrt 7 - 2 < Real.sqrt 7 - 2 + ε := by linarith
  filter_upwards [square_in_dense_subgraph_eventually (Real.sqrt 7 - 2 + ε) hδ,
    Filter.eventually_ge_atTop 1] with n hforce hn H hle hfree
  by_contra hnot
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hp : (0 : ℝ) < (2 : ℝ) ^ (n - 1 : ℕ) := by positivity
  have hdens : Real.sqrt 7 - 2 + ε ≤
      (H.edgeSet.ncard : ℝ) / ((n : ℝ) * 2 ^ (n - 1)) := by
    rw [← edgeDensity_eq_normalized hnpos H]
    exact le_of_not_gt hnot
  have hsize : (Real.sqrt 7 - 2 + ε) * n * 2 ^ (n - 1 : ℕ) ≤
      (H.edgeSet.ncard : ℝ) := by
    simpa only [mul_assoc] using (le_div_iff₀ (mul_pos hnR hp)).1 hdens
  exact hfree (hforce H hle hsize)

/-- In the epsilon notation of the original cube question, this holds for
all `ε > √7 - 5/2`. -/
theorem erdos86_above_three_cube_threshold (ε : ℝ) (hε : Real.sqrt 7 - 5 / 2 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ H : SimpleGraph (Fin n → Bool),
      H ≤ hypercube n →
      (1 / 2 + ε) * n * 2 ^ (n - 1 : ℕ) ≤ (H.edgeSet.ncard : ℝ) →
      cycleGraph 4 ⊑ H := by
  apply square_in_dense_subgraph_eventually (1 / 2 + ε)
  linarith

#print axioms three_cube_finite
#print axioms three_face_bound
#print axioms cube3_choose_bound
#print axioms cube3_graph_choose_bound
#print axioms three_directions_bound_distinct
#print axioms exact_cubic_moment_bound
#print axioms factorial_degree_moment_bound
#print axioms exact_graph_cubic_moment_bound
#print axioms weighted_degree_square
#print axioms exact_degree_moment_bound
#print axioms degree_moment_bound
#print axioms graph_degree_moment_bound
#print axioms exact_graph_degree_moment_bound
#print axioms degree_moment_bound_rational
#print axioms exact_relative_degree_moment_bound
#print axioms relative_degree_moment_bound
#print axioms exact_square_free_density_bound
#print axioms exact_square_free_density_ratio_bound
#print axioms square_free_density_bound
#print axioms square_free_doubled_density_bound
#print axioms square_free_density_ratio_bound
#print axioms square_free_density_bound_rational
#print axioms square_free_density_min_bound
#print axioms square_free_density_exact_min_bound
#print axioms exact_three_face_bound_lt_two_thirds
#print axioms three_face_bound_lt_two_thirds
#print axioms square_free_density_lt_two_thirds
#print axioms square_in_dense_subgraph_eventually
#print axioms density_eventually_lt_three_cube_add
#print axioms erdos86_above_three_cube_threshold

end Erdos86ThreeCube
