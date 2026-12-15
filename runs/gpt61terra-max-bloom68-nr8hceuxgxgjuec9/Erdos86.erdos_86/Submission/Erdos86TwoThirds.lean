import Submission.Erdos86Partial

/-!
# A two-thirds bound for square-free cube subgraphs

Write `d(v)` for the number of selected coordinate directions at a vertex and
`N = 2^n`.  On each square with at most three selected edges, three times the
number of vertices incident with two selected square edges is at most twice
the number of selected square edges.  Summing this elementary four-edge
inequality over all squares gives the degree-moment bound

    3 * ∑ v, d(v)^2 ≤ (2*n + 1) * ∑ v, d(v).

Equivalently, with `p = 2E/(nN)` and `V` the degree variance, it gives
`n²p(3p-2) + 3V ≤ np`. Cauchy–Schwarz and handshaking then yield
`6*E ≤ (2*n+1)*N`, or `p ≤ 2/3 + 1/(3*n)`. This module is independent
of the conjecture and its specification.
-/

open SimpleGraph Finset Erdos86Partial

namespace Erdos86TwoThirds

/-- Indicator that the cube edge in direction `i` at `u` is in `H`. -/
noncomputable def edgeIndicator {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (u : Fin n → Bool) (i : Fin n) : ℕ := by
  classical
  exact if H.Adj u (flip u i) then 1 else 0

/-- An edge is seen from both of its endpoints. -/
lemma edgeIndicator_flip_self {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (u : Fin n → Bool) (i : Fin n) :
    edgeIndicator H (flip u i) i = edgeIndicator H u i := by
  classical
  simp only [edgeIndicator, flip_same]
  rw [H.adj_comm]

lemma edgeIndicator_mul_self {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (u : Fin n → Bool) (i : Fin n) :
    edgeIndicator H u i * edgeIndicator H u i = edgeIndicator H u i := by
  classical
  simp only [edgeIndicator]
  split_ifs <;> simp

/-- The occupied corner in a pair of coordinate directions. -/
noncomputable def corner {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (u : Fin n → Bool) (i j : Fin n) : ℕ :=
  edgeIndicator H u i * edgeIndicator H u j

/-- The number of occupied square edges incident with `u`. -/
noncomputable def faceDegree {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (u : Fin n → Bool) (i j : Fin n) : ℕ :=
  edgeIndicator H u i + edgeIndicator H u j

/-- The four indicated cube edges cannot all be present in a C₄-free graph. -/
lemma square_not_full {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hfree : ¬ cycleGraph 4 ⊑ H) (u : Fin n → Bool)
    (i j : Fin n) (hij : i ≠ j) :
    ¬ (H.Adj u (flip u i) ∧ H.Adj u (flip u j) ∧
      H.Adj (flip u i) (flip (flip u i) j) ∧
      H.Adj (flip u j) (flip (flip u j) i)) := by
  rintro ⟨ha, hb, hc, hd⟩
  apply hfree
  apply opposite_paths_form_square H u i j hij ha hb
  · simpa only [flip_commute (flip u i) j i, flip_same, flip_commute u i j] using hd.symm
  · simpa only [flip_same] using hc.symm

/-- A face with at most three occupied edges has at most two occupied corners,
with the sharp weighted inequality `3 corners ≤ 2 edges`. -/
lemma face_corner_bound {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hfree : ¬ cycleGraph 4 ⊑ H) (u : Fin n → Bool)
    (i j : Fin n) (hij : i ≠ j) :
    3 * (corner H u i j + corner H (flip u i) i j +
        corner H (flip u j) i j + corner H (flip (flip u i) j) i j) ≤
      faceDegree H u i j + faceDegree H (flip u i) i j +
        faceDegree H (flip u j) i j + faceDegree H (flip (flip u i) j) i j := by
  classical
  have hnot := square_not_full H hfree u i j hij
  have hi : edgeIndicator H (flip (flip u i) j) i = edgeIndicator H (flip u j) i := by
    rw [flip_commute u i j, edgeIndicator_flip_self]
  have hj : edgeIndicator H (flip (flip u i) j) j = edgeIndicator H (flip u i) j :=
    edgeIndicator_flip_self H (flip u i) j
  simp only [corner, faceDegree, edgeIndicator_flip_self, hi, hj]
  by_cases ha : H.Adj u (flip u i) <;>
  by_cases hb : H.Adj u (flip u j) <;>
  by_cases hc : H.Adj (flip u i) (flip (flip u i) j) <;>
  by_cases hd : H.Adj (flip u j) (flip (flip u j) i) <;>
  simp_all [edgeIndicator]

/-- Sums over the vertices are invariant under a coordinate flip. -/
lemma sum_flip {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → ℕ) :
    (∑ u, f (Erdos86Partial.flip u i)) = ∑ u, f u := by
  classical
  exact Fintype.sum_bijective (fun u : Fin n → Bool => Erdos86Partial.flip u i)
    (show Function.Involutive (fun u : Fin n → Bool => Erdos86Partial.flip u i) from fun u => flip_same u i).bijective
    (fun u => f (Erdos86Partial.flip u i)) f (fun _ => rfl)

/-- Sums over the vertices are invariant under two coordinate flips. -/
lemma sum_flip_two {n : ℕ} (i j : Fin n) (f : (Fin n → Bool) → ℕ) :
    (∑ u, f (Erdos86Partial.flip (Erdos86Partial.flip u i) j)) = ∑ u, f u := by
  rw [sum_flip i (fun u => f (Erdos86Partial.flip u j)), sum_flip j f]

/-- Averaging the local face inequality over its four vertices. -/
theorem pair_corner_bound {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hfree : ¬ cycleGraph 4 ⊑ H) (i j : Fin n) (hij : i ≠ j) :
    3 * (∑ u, corner H u i j) ≤ ∑ u, faceDegree H u i j := by
  classical
  have hsum := Finset.sum_le_sum (s := univ) (fun u _ => face_corner_bound H hfree u i j hij)
  have hleft : (∑ u, 3 * (corner H u i j + corner H (flip u i) i j +
      corner H (flip u j) i j + corner H (flip (flip u i) j) i j)) =
      4 * (3 * ∑ u, corner H u i j) := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_flip i (fun u => corner H u i j), sum_flip j (fun u => corner H u i j),
      sum_flip_two i j (fun u => corner H u i j)]
    ring
  have hright : (∑ u, (faceDegree H u i j + faceDegree H (flip u i) i j +
      faceDegree H (flip u j) i j + faceDegree H (flip (flip u i) j) i j)) =
      4 * ∑ u, faceDegree H u i j := by
    simp only [Finset.sum_add_distrib, sum_flip i (fun u => faceDegree H u i j),
      sum_flip j (fun u => faceDegree H u i j), sum_flip_two i j (fun u => faceDegree H u i j)]
    ring
  rw [hleft, hright] at hsum
  exact Nat.le_of_mul_le_mul_left hsum (by decide)


/-- The sum of the incident-edge indicators is the direction degree. -/
lemma sum_edgeIndicator {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (u : Fin n → Bool) :
    (∑ i : Fin n, edgeIndicator H u i) = (directions H u).card := by
  classical
  rw [directions, Finset.card_filter]
  rfl

/-- The face inequality, with the diagonal pair treated separately. -/
lemma pair_corner_bound_with_diagonal {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hfree : ¬ cycleGraph 4 ⊑ H) (i j : Fin n) :
    3 * (∑ u, corner H u i j) ≤
      ∑ u, (edgeIndicator H u i + edgeIndicator H u j +
        if i = j then edgeIndicator H u i else 0) := by
  classical
  by_cases hij : i = j
  · subst j
    simp only [corner, edgeIndicator_mul_self, if_true, Finset.sum_add_distrib]
    omega
  · simpa only [if_neg hij, add_zero, faceDegree] using pair_corner_bound H hfree i j hij

/-- Interchange the sum over vertices with both sums over directions. -/
lemma sum_directions_vertices_comm {n : ℕ}
    (F : Fin n → Fin n → (Fin n → Bool) → ℕ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ u : Fin n → Bool, F i j u) =
      ∑ u : Fin n → Bool, ∑ i : Fin n, ∑ j : Fin n, F i j u := by
  classical
  calc
    (∑ i : Fin n, ∑ j : Fin n, ∑ u : Fin n → Bool, F i j u) =
        ∑ i : Fin n, ∑ u : Fin n → Bool, ∑ j : Fin n, F i j u := by
          apply Finset.sum_congr rfl
          intro i _
          exact Finset.sum_comm
    _ = ∑ u : Fin n → Bool, ∑ i : Fin n, ∑ j : Fin n, F i j u := Finset.sum_comm

/-- Counting all ordered pairs of occupied directions at one vertex. -/
lemma sum_corners_eq_degree_square {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (u : Fin n → Bool) :
    (∑ i : Fin n, ∑ j : Fin n, corner H u i j) = (directions H u).card ^ 2 := by
  classical
  simp only [corner]
  rw [← Finset.sum_mul_sum]
  rw [sum_edgeIndicator]
  ring

/-- The face-inequality budgets summed over all ordered pairs of directions. -/
lemma sum_pair_budgets {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (u : Fin n → Bool) :
    (∑ i : Fin n, ∑ j : Fin n, (edgeIndicator H u i + edgeIndicator H u j +
      if i = j then edgeIndicator H u i else 0)) =
      (2 * n + 1) * (directions H u).card := by
  classical
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    ← Finset.mul_sum, sum_edgeIndicator, Nat.cast_id]
  ring

/-- A C₄-free subgraph has degree second moment at most `(2n+1)/3` times
its degree first moment.  This statement also holds for `n = 0`. -/
theorem degree_moment_bound {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hfree : ¬ cycleGraph 4 ⊑ H) :
    3 * (∑ u : Fin n → Bool, (directions H u).card ^ 2) ≤
      (2 * n + 1) * (∑ u : Fin n → Bool, (directions H u).card) := by
  classical
  have hsum : (∑ i : Fin n, ∑ j : Fin n, 3 * (∑ u, corner H u i j)) ≤
      ∑ i : Fin n, ∑ j : Fin n, ∑ u, (edgeIndicator H u i + edgeIndicator H u j +
        if i = j then edgeIndicator H u i else 0) := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    exact pair_corner_bound_with_diagonal H hfree i j
  have hleft : (∑ i : Fin n, ∑ j : Fin n, 3 * (∑ u, corner H u i j)) =
      3 * (∑ u : Fin n → Bool, (directions H u).card ^ 2) := by
    calc
      _ = 3 * (∑ i : Fin n, ∑ j : Fin n, ∑ u, corner H u i j) := by
        simp only [Finset.mul_sum]
      _ = 3 * (∑ u : Fin n → Bool, ∑ i : Fin n, ∑ j : Fin n, corner H u i j) := by
        rw [sum_directions_vertices_comm (fun i j u => corner H u i j)]
      _ = _ := by simp_rw [sum_corners_eq_degree_square]
  have hright : (∑ i : Fin n, ∑ j : Fin n, ∑ u,
      (edgeIndicator H u i + edgeIndicator H u j +
        if i = j then edgeIndicator H u i else 0)) =
      (2 * n + 1) * (∑ u : Fin n → Bool, (directions H u).card) := by
    rw [sum_directions_vertices_comm (fun i j u =>
      edgeIndicator H u i + edgeIndicator H u j + if i = j then edgeIndicator H u i else 0)]
    simp_rw [sum_pair_budgets]
    rw [Finset.mul_sum]
  rw [hleft, hright] at hsum
  exact hsum



/-- The retained fraction of cube edges, written as `2E/(n 2^n)`. -/
noncomputable def edgeDensity {n : ℕ} (H : SimpleGraph (Fin n → Bool)) : ℝ :=
  2 * (H.edgeSet.ncard : ℝ) / ((n : ℝ) * (2 : ℝ) ^ n)


/-- For positive dimension the two customary density normalizations agree. -/
lemma edgeDensity_eq_normalized {n : ℕ} (hn : 0 < n)
    (H : SimpleGraph (Fin n → Bool)) :
    edgeDensity H = (H.edgeSet.ncard : ℝ) / ((n : ℝ) * 2 ^ (n - 1)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : (0 : ℝ) < 2 ^ (n - 1 : ℕ) := by positivity
  have hpow : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn]
    simp [pow_succ, mul_comm]
  unfold edgeDensity
  rw [hpow]
  field_simp [ne_of_gt hnR, ne_of_gt hp]

/-- The variance of the number of selected coordinate directions at a uniformly
chosen cube vertex.  For a cube subgraph this is the variance of its degree. -/
noncomputable def degreeVariance {n : ℕ} (H : SimpleGraph (Fin n → Bool)) : ℝ :=
  (∑ u : Fin n → Bool, ((directions H u).card : ℝ) ^ 2) / (2 : ℝ) ^ n -
    ((∑ u : Fin n → Bool, ((directions H u).card : ℝ)) / (2 : ℝ) ^ n) ^ 2

/-- The degree variance is nonnegative, without any graph assumptions. -/
lemma degreeVariance_nonneg {n : ℕ} (H : SimpleGraph (Fin n → Bool)) :
    0 ≤ degreeVariance H := by
  classical
  have hNpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hcs : (∑ u : Fin n → Bool, ((directions H u).card : ℝ)) ^ 2 ≤
      (2 : ℝ) ^ n * (∑ u : Fin n → Bool, ((directions H u).card : ℝ) ^ 2) := by
    simpa using (sq_sum_le_card_mul_sum_sq (s := univ)
      (f := fun u : Fin n → Bool => ((directions H u).card : ℝ)))
  unfold degreeVariance
  apply sub_nonneg.mpr
  rw [div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hNpos)).mpr
  have hid : ((∑ u : Fin n → Bool, ((directions H u).card : ℝ) ^ 2) / (2 : ℝ) ^ n) *
      ((2 : ℝ) ^ n) ^ 2 = (2 : ℝ) ^ n *
        (∑ u : Fin n → Bool, ((directions H u).card : ℝ) ^ 2) := by
    field_simp [ne_of_gt hNpos]
  rw [hid]
  exact hcs

/-- The variance-refined finite bound: with `p = 2E/(n 2^n)` and
`V = Var(d)`, one has `n²p(3p-2) + 3V ≤ np`. -/
theorem density_variance_bound {n : ℕ} (hn : 0 < n)
    (H : SimpleGraph (Fin n → Bool)) (hle : H ≤ hypercube n)
    (hfree : ¬ cycleGraph 4 ⊑ H) :
    (n : ℝ) ^ 2 * edgeDensity H * (3 * edgeDensity H - 2) +
      3 * degreeVariance H ≤ (n : ℝ) * edgeDensity H := by
  classical
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hNpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hs : (∑ u : Fin n → Bool, ((directions H u).card : ℝ)) =
      2 * (H.edgeSet.ncard : ℝ) := by
    exact_mod_cast sum_card_directions H hle
  have hm : 3 * (∑ u : Fin n → Bool, ((directions H u).card : ℝ) ^ 2) ≤
      (2 * (n : ℝ) + 1) * (2 * (H.edgeSet.ncard : ℝ)) := by
    have hmN := degree_moment_bound H hfree
    have hmR : 3 * (∑ u : Fin n → Bool, ((directions H u).card : ℝ) ^ 2) ≤
        (2 * (n : ℝ) + 1) * (∑ u : Fin n → Bool, ((directions H u).card : ℝ)) := by
      exact_mod_cast hmN
    simpa only [hs] using hmR
  have hid : (n : ℝ) ^ 2 * edgeDensity H * (3 * edgeDensity H - 2) +
      3 * degreeVariance H - (n : ℝ) * edgeDensity H =
      (3 * (∑ u : Fin n → Bool, ((directions H u).card : ℝ) ^ 2) -
        (2 * (n : ℝ) + 1) * (2 * (H.edgeSet.ncard : ℝ))) / (2 : ℝ) ^ n := by
    unfold edgeDensity degreeVariance
    rw [hs]
    field_simp [ne_of_gt hnpos, ne_of_gt hNpos]
    ring
  have hquot : (3 * (∑ u : Fin n → Bool, ((directions H u).card : ℝ) ^ 2) -
      (2 * (n : ℝ) + 1) * (2 * (H.edgeSet.ncard : ℝ))) / (2 : ℝ) ^ n ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hm) hNpos.le
  linarith [hid, hquot]

/-- The first and second moment inequality yields a bound for the sum of
vertex degrees. -/
theorem sum_degree_bound {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hfree : ¬ cycleGraph 4 ⊑ H) :
    3 * (∑ u : Fin n → Bool, (directions H u).card) ≤ (2 * n + 1) * 2 ^ n := by
  classical
  let S : ℕ := ∑ u : Fin n → Bool, (directions H u).card
  let Q : ℕ := ∑ u : Fin n → Bool, (directions H u).card ^ 2
  have hcs : S ^ 2 ≤ 2 ^ n * Q := by
    simpa [S, Q] using (sq_sum_le_card_mul_sum_sq (s := univ)
      (f := fun u : Fin n → Bool => (directions H u).card))
  have hm : 3 * Q ≤ (2 * n + 1) * S := by
    simpa [S, Q] using degree_moment_bound H hfree
  have hquad : 3 * S ^ 2 ≤ 2 ^ n * ((2 * n + 1) * S) := by
    calc
      3 * S ^ 2 ≤ 3 * (2 ^ n * Q) := Nat.mul_le_mul_left 3 hcs
      _ = 2 ^ n * (3 * Q) := by ring
      _ ≤ 2 ^ n * ((2 * n + 1) * S) := Nat.mul_le_mul_left (2 ^ n) hm
  change 3 * S ≤ (2 * n + 1) * 2 ^ n
  by_cases hS : S = 0
  · simp [hS]
  · have hSpos : 0 < S := Nat.pos_of_ne_zero hS
    have hcancel : S * (3 * S) ≤ S * ((2 * n + 1) * 2 ^ n) := by
      nlinarith [hquad]
    exact Nat.le_of_mul_le_mul_left hcancel hSpos

/-- Exact finite two-thirds estimate in integer form, including `n = 0`:
if `N = 2^n` and `E` is the number of edges, then `6E ≤ (2n+1)N`. -/
theorem square_free_edge_bound {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hle : H ≤ hypercube n) (hfree : ¬ cycleGraph 4 ⊑ H) :
    6 * H.edgeSet.ncard ≤ (2 * n + 1) * 2 ^ n := by
  have h := sum_degree_bound H hfree
  rw [sum_card_directions H hle] at h
  nlinarith

/-- The finite bound for the edge density, with the usual cube-edge
normalization `n * 2^(n-1)`. -/
theorem square_free_density_bound {n : ℕ} (hn : 0 < n)
    (H : SimpleGraph (Fin n → Bool)) (hle : H ≤ hypercube n)
    (hfree : ¬ cycleGraph 4 ⊑ H) :
    ((H.edgeSet.ncard : ℝ) / ((n : ℝ) * 2 ^ (n - 1))) ≤
      2 / 3 + 1 / (3 * (n : ℝ)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : (0 : ℝ) < 2 ^ (n - 1 : ℕ) := by positivity
  have hpow : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn]
    simp [pow_succ, mul_comm]
  have hedgeN := square_free_edge_bound H hle hfree
  have hedge : 6 * (H.edgeSet.ncard : ℝ) ≤
      (2 * (n : ℝ) + 1) * (2 * 2 ^ (n - 1 : ℕ)) := by
    rw [← hpow]
    exact_mod_cast hedgeN
  apply (div_le_iff₀ (mul_pos hnR hp)).2
  have hrhs : (2 / 3 + 1 / (3 * (n : ℝ))) * ((n : ℝ) * 2 ^ (n - 1 : ℕ)) =
      ((2 * (n : ℝ) + 1) * (2 ^ (n - 1 : ℕ))) / 3 := by
    field_simp [ne_of_gt hnR]
  rw [hrhs]
  nlinarith [hedge]

/-- The same density inequality with `p = 2E/(n 2^n)`. -/
theorem square_free_doubled_density_bound {n : ℕ} (hn : 0 < n)
    (H : SimpleGraph (Fin n → Bool)) (hle : H ≤ hypercube n)
    (hfree : ¬ cycleGraph 4 ⊑ H) :
    (2 * (H.edgeSet.ncard : ℝ)) / ((n : ℝ) * 2 ^ n) ≤
      2 / 3 + 1 / (3 * (n : ℝ)) := by
  change edgeDensity H ≤ 2 / 3 + 1 / (3 * (n : ℝ))
  rw [edgeDensity_eq_normalized hn]
  exact square_free_density_bound hn H hle hfree

/-- The density bound with the number of edges of the full cube as denominator. -/
theorem square_free_density_ratio_bound {n : ℕ} (hn : 0 < n)
    (H : SimpleGraph (Fin n → Bool)) (hle : H ≤ hypercube n)
    (hfree : ¬ cycleGraph 4 ⊑ H) :
    (H.edgeSet.ncard : ℝ) / ((hypercube n).edgeSet.ncard : ℝ) ≤
      2 / 3 + 1 / (3 * (n : ℝ)) := by
  simpa only [cube_edges, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
    square_free_density_bound hn H hle hfree

/-- Every fixed density strictly above two-thirds forces a square in all
sufficiently large dimensions. -/
theorem square_in_dense_subgraph_eventually (δ : ℝ) (hδ : 2 / 3 < δ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ H : SimpleGraph (Fin n → Bool),
      H ≤ hypercube n →
      δ * n * 2 ^ (n - 1 : ℕ) ≤ (H.edgeSet.ncard : ℝ) →
      cycleGraph 4 ⊑ H := by
  have hgap : 0 < δ - 2 / 3 := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt ((1 : ℝ) / (3 * (δ - 2 / 3)))
  filter_upwards [Filter.eventually_ge_atTop (max m 1)] with n hn H hle hsize
  by_contra hfree
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hnm : m ≤ n := le_trans (le_max_left m 1) hn
  have hnmR : (m : ℝ) ≤ n := by exact_mod_cast hnm
  have hnlarge : (1 : ℝ) / (3 * (δ - 2 / 3)) < n := lt_of_lt_of_le hm hnmR
  have hsmall : (1 : ℝ) / (3 * (n : ℝ)) < δ - 2 / 3 := by
    apply (div_lt_iff₀ (by positivity)).2
    have ht := (div_lt_iff₀ (show (0 : ℝ) < 3 * (δ - 2 / 3) by positivity)).1 hnlarge
    nlinarith [ht]
  have hdenpos : (0 : ℝ) < (n : ℝ) * 2 ^ (n - 1 : ℕ) := by positivity
  have hdensity : δ ≤ (H.edgeSet.ncard : ℝ) / ((n : ℝ) * 2 ^ (n - 1 : ℕ)) := by
    apply (le_div_iff₀ hdenpos).2
    simpa only [mul_assoc] using hsize
  have hupper := square_free_density_bound hnpos H hle hfree
  linarith


/-- Uniformly over all C₄-free cube subgraphs, the density is at most
`2/3 + o(1)`. -/
theorem density_eventually_lt_two_thirds_add (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ H : SimpleGraph (Fin n → Bool),
      H ≤ hypercube n → ¬ cycleGraph 4 ⊑ H → edgeDensity H < 2 / 3 + ε := by
  have hδ : (2 : ℝ) / 3 < 2 / 3 + ε := by linarith
  filter_upwards [square_in_dense_subgraph_eventually (2 / 3 + ε) hδ,
    Filter.eventually_ge_atTop 1] with n hforce hn H hle hfree
  by_contra hnot
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hp : (0 : ℝ) < 2 ^ (n - 1 : ℕ) := by positivity
  have hdens : 2 / 3 + ε ≤ (H.edgeSet.ncard : ℝ) / ((n : ℝ) * 2 ^ (n - 1)) := by
    rw [← edgeDensity_eq_normalized hnpos H]
    exact le_of_not_gt hnot
  have hsize : (2 / 3 + ε) * n * 2 ^ (n - 1 : ℕ) ≤ (H.edgeSet.ncard : ℝ) := by
    simpa only [mul_assoc] using (le_div_iff₀ (mul_pos hnR hp)).1 hdens
  exact hfree (hforce H hle hsize)

/-- In the epsilon notation of the original cube problem, the result applies
unconditionally to every `ε > 1/6`. -/
theorem erdos86_above_two_thirds (ε : ℝ) (hε : 1 / 6 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ H : SimpleGraph (Fin n → Bool),
      H ≤ hypercube n →
      (1 / 2 + ε) * n * 2 ^ (n - 1 : ℕ) ≤ (H.edgeSet.ncard : ℝ) →
      cycleGraph 4 ⊑ H := by
  apply square_in_dense_subgraph_eventually (1 / 2 + ε)
  linarith

#print axioms square_not_full
#print axioms face_corner_bound
#print axioms pair_corner_bound
#print axioms degree_moment_bound
#print axioms degreeVariance_nonneg
#print axioms density_variance_bound
#print axioms sum_degree_bound
#print axioms square_free_edge_bound
#print axioms square_free_density_bound
#print axioms square_free_doubled_density_bound
#print axioms square_free_density_ratio_bound
#print axioms square_in_dense_subgraph_eventually
#print axioms density_eventually_lt_two_thirds_add
#print axioms erdos86_above_two_thirds

end Erdos86TwoThirds
