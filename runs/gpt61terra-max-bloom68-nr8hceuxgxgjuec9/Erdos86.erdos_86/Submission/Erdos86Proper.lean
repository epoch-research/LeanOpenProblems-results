import Submission.Erdos86TwoThirds

/-!
# Proper two-colourings of the cube: the Erdős 86 bound

This file is independent of the problem specification.  We assume that no
2-dimensional face is monochromatic: in other words, every face contains
between one and three edges of `H`.  In particular, this holds if both `H`
and its edge-complement inside the cube are C₄-free.

For a vertex `u` and coordinate `i`, give the `i`-edge sign `+1` if it is
in `H` and `-1` otherwise.  The signed degree is `s(u) = 2 d(u) - n`.
On every non-monochromatic face the sum of the four signed corner products
is nonpositive.  Averaging over faces gives

    ∑ u, s(u)^2 ≤ n * 2^n.

Cauchy–Schwarz and handshaking then bound the edge density by
`1/2 + 1/(2√n)`.  The resulting asymptotic conclusion assumes the
additional, genuinely nonautomatic, no-empty-face hypothesis; it is not a
solution to the unrestricted Erdős 86 problem.  Finally, a prefix-parity
construction shows that the extra hypothesis is satisfiable in every dimension,
with density exactly `1/2 + 1/(2n)` for `n > 0`.
-/

open SimpleGraph Finset Erdos86Partial Erdos86TwoThirds

namespace Erdos86Proper

/-- Number of edges of `H` in the coordinate square based at `u`. -/
noncomputable def faceEdgeCount {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (u : Fin n → Bool) (i j : Fin n) : ℕ :=
  edgeIndicator H u i + edgeIndicator H u j +
    edgeIndicator H (flip u i) j + edgeIndicator H (flip u j) i

/-- Every two-dimensional coordinate face has at least one and at most three
edges of `H`.  This is a genuinely stronger assumption than C₄-freeness of `H`. -/
def ProperFaces {n : ℕ} (H : SimpleGraph (Fin n → Bool)) : Prop :=
  ∀ (u : Fin n → Bool) (i j : Fin n), i ≠ j →
    1 ≤ faceEdgeCount H u i j ∧ faceEdgeCount H u i j ≤ 3

/-- The extra hypothesis: every coordinate face contains an edge of `H`. -/
def NoEmptyFaces {n : ℕ} (H : SimpleGraph (Fin n → Bool)) : Prop :=
  ∀ (u : Fin n → Bool) (i j : Fin n), i ≠ j → 1 ≤ faceEdgeCount H u i j

/-- A C₄-free graph cannot occupy all four edges of a coordinate face. -/
lemma faceEdgeCount_le_three_of_free {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hred : ¬ cycleGraph 4 ⊑ H) (u : Fin n → Bool) (i j : Fin n) (hij : i ≠ j) :
    faceEdgeCount H u i j ≤ 3 := by
  classical
  have hfull := square_not_full H hred u i j hij
  by_cases ha : H.Adj u (flip u i) <;>
  by_cases hb : H.Adj u (flip u j) <;>
  by_cases hc : H.Adj (flip u i) (flip (flip u i) j) <;>
  by_cases hd : H.Adj (flip u j) (flip (flip u j) i) <;>
  simp_all [faceEdgeCount, edgeIndicator]

/-- A C₄-free edge complement ensures that no coordinate face of `H` is empty.
The complement here is relative to the cube, not to the complete graph. -/
theorem noEmptyFaces_of_complement_free {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hblue : ¬ cycleGraph 4 ⊑ ((hypercube n) \ H)) : NoEmptyFaces H := by
  classical
  intro u i j hij
  have hempty := square_not_full ((hypercube n) \ H) hblue u i j hij
  simp only [sdiff_adj, flip_adj, true_and] at hempty
  by_cases ha : H.Adj u (flip u i) <;>
  by_cases hb : H.Adj u (flip u j) <;>
  by_cases hc : H.Adj (flip u i) (flip (flip u i) j) <;>
  by_cases hd : H.Adj (flip u j) (flip (flip u j) i) <;>
  simp_all [faceEdgeCount, edgeIndicator]

/-- C₄-freeness plus the extra no-empty-face hypothesis gives proper faces. -/
theorem properFaces_of_free_noEmpty {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hred : ¬ cycleGraph 4 ⊑ H) (hnonempty : NoEmptyFaces H) : ProperFaces H := by
  intro u i j hij
  exact ⟨hnonempty u i j hij, faceEdgeCount_le_three_of_free H hred u i j hij⟩

/-- If both colours are C₄-free, then every coordinate face is proper. -/
theorem properFaces_of_both_free {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hred : ¬ cycleGraph 4 ⊑ H)
    (hblue : ¬ cycleGraph 4 ⊑ ((hypercube n) \ H)) : ProperFaces H :=
  properFaces_of_free_noEmpty H hred (noEmptyFaces_of_complement_free H hblue)

/-- Every embedded four-cycle in a cube subgraph is a coordinate face. -/
theorem c4_is_face {n : ℕ} (G : SimpleGraph (Fin n → Bool))
    (hle : G ≤ hypercube n) (hcycle : cycleGraph 4 ⊑ G) :
    ∃ (u : Fin n → Bool) (i j : Fin n), i ≠ j ∧
      G.Adj u (flip u i) ∧ G.Adj u (flip u j) ∧
      G.Adj (flip u i) (flip (flip u i) j) ∧
      G.Adj (flip u j) (flip (flip u j) i) := by
  obtain ⟨f⟩ := hcycle
  have h01 : G.Adj (f 0) (f 1) := f.toHom.map_adj (by decide)
  have h12 : G.Adj (f 1) (f 2) := f.toHom.map_adj (by decide)
  have h23 : G.Adj (f 2) (f 3) := f.toHom.map_adj (by decide)
  have h03 : G.Adj (f 0) (f 3) := f.toHom.map_adj (by decide)
  have h02 : f 0 ≠ f 2 := by
    intro h
    have hh : (0 : Fin 4) = 2 := f.injective h
    exact (by decide : (0 : Fin 4) ≠ 2) hh
  have h13 : f 1 ≠ f 3 := by
    intro h
    have hh : (1 : Fin 4) = 3 := f.injective h
    exact (by decide : (1 : Fin 4) ≠ 3) hh
  obtain ⟨i, hi⟩ := adj_exists_flip (hle h01)
  obtain ⟨j, hj⟩ := adj_exists_flip (hle h12)
  obtain ⟨k, hk⟩ := adj_exists_flip (hle h03)
  obtain ⟨l, hl⟩ := adj_exists_flip (hle h23.symm)
  have hij : i ≠ j := by
    intro heq
    subst j
    apply h02
    calc
      f 0 = flip (flip (f 0) i) i := (flip_same _ _).symm
      _ = f 2 := by rw [← hi, ← hj]
  have hik : i ≠ k := by
    intro heq
    apply h13
    rw [hi, hk, heq]
  have heq : flip (flip (f 0) i) j = flip (flip (f 0) k) l := by
    calc
      flip (flip (f 0) i) j = f 2 := by rw [← hi, ← hj]
      _ = flip (flip (f 0) k) l := by rw [hl, hk]
  have hli : l = i := by
    by_contra hli
    have heqi := congrFun heq i
    simp [Erdos86Partial.flip, hij, hik, Ne.symm hli] at heqi
  have hkj : k = j := by
    subst l
    by_contra hkj
    have heqj := congrFun heq j
    simp [Erdos86Partial.flip, Ne.symm hij, Ne.symm hkj] at heqj
  refine ⟨f 0, i, j, hij, ?_, ?_, ?_, ?_⟩
  · simpa only [← hi] using h01
  · simpa only [← hkj, ← hk] using h03
  · simpa only [← hi, ← hj] using h12
  · have hj2 : f 2 = flip (flip (f 0) j) i := by
      rw [hj, hi, flip_commute]
    have hflip : f 2 = flip (f 3) i := by
      rw [hk, hkj]
      exact hj2
    have hlast : G.Adj (f 3) (flip (f 3) i) := by
      rw [← hflip]
      exact h23.symm
    simpa only [← hkj, ← hk] using hlast

/-- A cube subgraph is C₄-free exactly when no coordinate face is full. -/
theorem free_iff_noFullFaces {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hle : H ≤ hypercube n) :
    (¬ cycleGraph 4 ⊑ H) ↔
      ∀ (u : Fin n → Bool) (i j : Fin n), i ≠ j → faceEdgeCount H u i j ≤ 3 := by
  constructor
  · intro hfree u i j hij
    exact faceEdgeCount_le_three_of_free H hfree u i j hij
  · intro hnotfull hcycle
    obtain ⟨u, i, j, hij, ha, hb, hc, hd⟩ := c4_is_face H hle hcycle
    have hcount := hnotfull u i j hij
    simp [faceEdgeCount, edgeIndicator, ha, hb, hc, hd] at hcount

/-- No coordinate face of `H` is empty if and only if its edge complement
inside the cube is C₄-free.  This equivalence does not require `H ≤ Q_n`. -/
theorem noEmptyFaces_iff_complement_free {n : ℕ} (H : SimpleGraph (Fin n → Bool)) :
    NoEmptyFaces H ↔ ¬ cycleGraph 4 ⊑ ((hypercube n) \ H) := by
  constructor
  · intro hnonempty hcycle
    have hle : ((hypercube n) \ H) ≤ hypercube n := by
      intro u v huv
      exact (sdiff_adj _ _ _ _).1 huv |>.1
    obtain ⟨u, i, j, hij, ha, hb, hc, hd⟩ :=
      c4_is_face ((hypercube n) \ H) hle hcycle
    have hcount := hnonempty u i j hij
    simp only [sdiff_adj] at ha hb hc hd
    simp [faceEdgeCount, edgeIndicator, ha.2, hb.2, hc.2, hd.2] at hcount
  · exact noEmptyFaces_of_complement_free H

/-- For a cube subgraph, having one to three selected edges in every two-face
is precisely the same as both edge colours being C₄-free. -/
theorem properFaces_iff_both_free {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hle : H ≤ hypercube n) :
    ProperFaces H ↔ (¬ cycleGraph 4 ⊑ H ∧
      ¬ cycleGraph 4 ⊑ ((hypercube n) \ H)) := by
  constructor
  · intro hp
    have hred : ¬ cycleGraph 4 ⊑ H := by
      apply (free_iff_noFullFaces H hle).2
      intro u i j hij
      exact (hp u i j hij).2
    have hnonempty : NoEmptyFaces H := fun u i j hij => (hp u i j hij).1
    exact ⟨hred, (noEmptyFaces_iff_complement_free H).1 hnonempty⟩
  · rintro ⟨hred, hblue⟩
    exact properFaces_of_both_free H hred hblue

/-- The empty graph on the 2-cube is C₄-free but has an empty face; indeed its
relative edge-complement contains a C₄.  Thus the additional hypothesis is
not a consequence of the original C₄-freeness assumption. -/
theorem noEmptyFaces_is_genuinely_extra :
    ∃ H : SimpleGraph (Fin 2 → Bool), H ≤ hypercube 2 ∧
      (¬ cycleGraph 4 ⊑ H) ∧ ¬ NoEmptyFaces H ∧
      cycleGraph 4 ⊑ ((hypercube 2) \ H) := by
  classical
  have hnot : ¬ NoEmptyFaces (⊥ : SimpleGraph (Fin 2 → Bool)) := by
    intro h
    have hcount := h (fun _ => false) 0 1 (by decide)
    simp [faceEdgeCount, edgeIndicator] at hcount
  refine ⟨⊥, bot_le, ?_, hnot, ?_⟩
  · rintro ⟨f⟩
    have h := f.toHom.map_adj (show (cycleGraph 4).Adj 0 1 by decide)
    simp only [bot_adj] at h
  · by_contra hfree
    exact hnot (noEmptyFaces_of_complement_free _ hfree)

/-- The sign of an edge in a coordinate direction. -/
noncomputable def edgeSign {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (u : Fin n → Bool) (i : Fin n) : ℝ :=
  2 * (edgeIndicator H u i : ℝ) - 1

/-- Each edge sign is independent of the choice of endpoint. -/
lemma edgeSign_flip_self {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (u : Fin n → Bool) (i : Fin n) :
    edgeSign H (flip u i) i = edgeSign H u i := by
  simp only [edgeSign, edgeIndicator_flip_self]

/-- Every edge sign is either `+1` or `-1`. -/
lemma edgeSign_sq {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (u : Fin n → Bool) (i : Fin n) : (edgeSign H u i)^2 = 1 := by
  classical
  simp only [edgeSign, edgeIndicator]
  split_ifs <;> norm_num

/-- Product of the signs of the two edges at a corner of a face. -/
noncomputable def signedCorner {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (u : Fin n → Bool) (i j : Fin n) : ℝ :=
  edgeSign H u i * edgeSign H u j

/-- On a non-monochromatic face the sum of the four corner products is
nonpositive (it is `-4` exactly for two opposite selected edges). -/
lemma face_signed_bound {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hproper : ProperFaces H) (u : Fin n → Bool)
    (i j : Fin n) (hij : i ≠ j) :
    signedCorner H u i j + signedCorner H (flip u i) i j +
      signedCorner H (flip u j) i j + signedCorner H (flip (flip u i) j) i j ≤ 0 := by
  classical
  have hf := hproper u i j hij
  have hi : edgeSign H (flip (flip u i) j) i = edgeSign H (flip u j) i := by
    rw [flip_commute u i j, edgeSign_flip_self]
  have hj : edgeSign H (flip (flip u i) j) j = edgeSign H (flip u i) j :=
    edgeSign_flip_self H (flip u i) j
  simp only [signedCorner, edgeSign_flip_self, hi, hj]
  by_cases ha : H.Adj u (flip u i) <;>
  by_cases hb : H.Adj u (flip u j) <;>
  by_cases hc : H.Adj (flip u i) (flip (flip u i) j) <;>
  by_cases hd : H.Adj (flip u j) (flip (flip u j) i) <;>
  simp_all [faceEdgeCount, edgeSign, edgeIndicator] <;> norm_num

/-- Flipping a coordinate permutes the vertices of the cube, for real sums. -/
lemma sum_flip_real {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → ℝ) :
    (∑ u, f (Erdos86Partial.flip u i)) = ∑ u, f u := by
  classical
  exact Fintype.sum_bijective (fun u : Fin n → Bool => Erdos86Partial.flip u i)
    (show Function.Involutive (fun u : Fin n → Bool => Erdos86Partial.flip u i) from
      fun u => flip_same u i).bijective
    (fun u => f (Erdos86Partial.flip u i)) f (fun _ => rfl)

/-- Flipping two coordinates also preserves real sums over vertices. -/
lemma sum_flip_two_real {n : ℕ} (i j : Fin n) (f : (Fin n → Bool) → ℝ) :
    (∑ u, f (Erdos86Partial.flip (Erdos86Partial.flip u i) j)) = ∑ u, f u := by
  rw [sum_flip_real i (fun u => f (Erdos86Partial.flip u j)), sum_flip_real j f]

/-- Signed corner correlations in distinct directions are nonpositive. -/
theorem pair_signed_bound {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hproper : ProperFaces H) (i j : Fin n) (hij : i ≠ j) :
    (∑ u, signedCorner H u i j) ≤ 0 := by
  classical
  have hsum := Finset.sum_le_sum (s := univ)
    (fun u _ => face_signed_bound H hproper u i j hij)
  simp only [Finset.sum_add_distrib, sum_flip_real i (fun u => signedCorner H u i j),
    sum_flip_real j (fun u => signedCorner H u i j),
    sum_flip_two_real i j (fun u => signedCorner H u i j), Finset.sum_const_zero] at hsum
  linarith

/-- The diagonal pair contributes exactly the number of vertices. -/
lemma pair_signed_bound_with_diagonal {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hproper : ProperFaces H) (i j : Fin n) :
    (∑ u, signedCorner H u i j) ≤ if i = j then (2 : ℝ) ^ n else 0 := by
  classical
  by_cases hij : i = j
  · subst j
    simp only [if_true, signedCorner, ← pow_two, edgeSign_sq, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    simp
  · simpa only [if_neg hij] using pair_signed_bound H hproper i j hij

/-- The sum of edge signs is the signed degree `2d(u)-n`. -/
lemma sum_edgeSign {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (u : Fin n → Bool) :
    (∑ i : Fin n, edgeSign H u i) = 2 * ((directions H u).card : ℝ) - (n : ℝ) := by
  classical
  simp only [edgeSign, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Nat.cast_sum, sum_edgeIndicator, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Interchange the sums over vertices and the two direction indices. -/
lemma sum_directions_vertices_comm_real {n : ℕ}
    (F : Fin n → Fin n → (Fin n → Bool) → ℝ) :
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

/-- Second-moment bound, valid also in dimension zero. -/
theorem signed_degree_square_bound {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hproper : ProperFaces H) :
    (∑ u : Fin n → Bool, (2 * ((directions H u).card : ℝ) - (n : ℝ)) ^ 2) ≤
      (n : ℝ) * (2 : ℝ) ^ n := by
  classical
  have hsum : (∑ i : Fin n, ∑ j : Fin n, ∑ u, signedCorner H u i j) ≤
      ∑ i : Fin n, ∑ j : Fin n, (if i = j then (2 : ℝ) ^ n else 0) := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    exact pair_signed_bound_with_diagonal H hproper i j
  have hleft : (∑ i : Fin n, ∑ j : Fin n, ∑ u, signedCorner H u i j) =
      ∑ u : Fin n → Bool, (2 * ((directions H u).card : ℝ) - (n : ℝ)) ^ 2 := by
    rw [sum_directions_vertices_comm_real (fun i j u => signedCorner H u i j)]
    apply Finset.sum_congr rfl
    intro u _
    simp only [signedCorner]
    rw [← Finset.sum_mul_sum, sum_edgeSign]
    ring
  have hright : (∑ i : Fin n, ∑ j : Fin n, (if i = j then (2 : ℝ) ^ n else 0)) =
      (n : ℝ) * (2 : ℝ) ^ n := by
    simp
  rw [hleft, hright] at hsum
  exact hsum

/-- Handshaking expresses the first signed-degree moment in terms of edges. -/
lemma signed_degree_sum_edges {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hle : H ≤ hypercube n) :
    (∑ u : Fin n → Bool, (2 * ((directions H u).card : ℝ) - (n : ℝ))) =
      4 * (H.edgeSet.ncard : ℝ) - (n : ℝ) * (2 : ℝ) ^ n := by
  classical
  have hs : (∑ u : Fin n → Bool, ((directions H u).card : ℝ)) =
      2 * (H.edgeSet.ncard : ℝ) := by
    exact_mod_cast sum_card_directions H hle
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hs, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  simp
  ring

/-- Handshaking and Cauchy–Schwarz give a finite, two-sided edge-count
inequality.  This form is valid for all dimensions, including zero. -/
theorem signed_edge_square_bound {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hle : H ≤ hypercube n) (hproper : ProperFaces H) :
    (4 * (H.edgeSet.ncard : ℝ) - (n : ℝ) * (2 : ℝ) ^ n) ^ 2 ≤
      (n : ℝ) * ((2 : ℝ) ^ n) ^ 2 := by
  classical
  have hfirst := signed_degree_sum_edges H hle
  have hcs : (∑ u : Fin n → Bool,
      (2 * ((directions H u).card : ℝ) - (n : ℝ))) ^ 2 ≤
      (2 : ℝ) ^ n * (∑ u : Fin n → Bool,
        (2 * ((directions H u).card : ℝ) - (n : ℝ)) ^ 2) := by
    simpa using (sq_sum_le_card_mul_sum_sq (s := univ)
      (f := fun u : Fin n → Bool => 2 * ((directions H u).card : ℝ) - (n : ℝ)))
  have hm := signed_degree_square_bound H hproper
  calc
    (4 * (H.edgeSet.ncard : ℝ) - (n : ℝ) * (2 : ℝ) ^ n) ^ 2 =
        (∑ u : Fin n → Bool, (2 * ((directions H u).card : ℝ) - (n : ℝ))) ^ 2 := by
          rw [hfirst]
    _ ≤ (2 : ℝ) ^ n * (∑ u : Fin n → Bool,
        (2 * ((directions H u).card : ℝ) - (n : ℝ)) ^ 2) := hcs
    _ ≤ (2 : ℝ) ^ n * ((n : ℝ) * (2 : ℝ) ^ n) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = (n : ℝ) * ((2 : ℝ) ^ n) ^ 2 := by ring

/-- The squared deviation of twice the edge density from one is at most `1/n`. -/
theorem proper_density_square_bound {n : ℕ} (hn : 0 < n)
    (H : SimpleGraph (Fin n → Bool)) (hle : H ≤ hypercube n)
    (hproper : ProperFaces H) :
    (2 * Erdos86TwoThirds.edgeDensity H - 1) ^ 2 ≤ 1 / (n : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hNpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hdenpos : (0 : ℝ) < (n : ℝ) * (2 : ℝ) ^ n := mul_pos hnR hNpos
  have hid : 2 * Erdos86TwoThirds.edgeDensity H - 1 =
      (4 * (H.edgeSet.ncard : ℝ) - (n : ℝ) * (2 : ℝ) ^ n) /
        ((n : ℝ) * (2 : ℝ) ^ n) := by
    unfold Erdos86TwoThirds.edgeDensity
    field_simp [ne_of_gt hnR, ne_of_gt hNpos]
    ring
  rw [hid, div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hdenpos)).2
  have hrhs : (1 / (n : ℝ)) * (((n : ℝ) * (2 : ℝ) ^ n) ^ 2) =
      (n : ℝ) * ((2 : ℝ) ^ n) ^ 2 := by
    field_simp [ne_of_gt hnR]
  rw [hrhs]
  exact signed_edge_square_bound H hle hproper

/-- A two-sided form: a proper colouring uses between
`1/2 - 1/(2√n)` and `1/2 + 1/(2√n)` of the cube edges. -/
theorem proper_density_abs_bound {n : ℕ} (hn : 0 < n)
    (H : SimpleGraph (Fin n → Bool)) (hle : H ≤ hypercube n)
    (hproper : ProperFaces H) :
    |Erdos86TwoThirds.edgeDensity H - 1 / 2| ≤ 1 / (2 * Real.sqrt (n : ℝ)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hrootpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnR
  have hroot_sq : (Real.sqrt (n : ℝ)) ^ 2 = n := Real.sq_sqrt hnR.le
  have hsq := proper_density_square_bound hn H hle hproper
  have hrhs_sq : (1 / Real.sqrt (n : ℝ)) ^ 2 = 1 / (n : ℝ) := by
    rw [div_pow, hroot_sq]
    norm_num
  have habssq : |2 * Erdos86TwoThirds.edgeDensity H - 1| ≤ 1 / Real.sqrt (n : ℝ) := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).1
    simpa only [sq_abs, hrhs_sq] using hsq
  have hsign : |2 * Erdos86TwoThirds.edgeDensity H - 1| =
      2 * |Erdos86TwoThirds.edgeDensity H - 1 / 2| := by
    have heq : 2 * Erdos86TwoThirds.edgeDensity H - 1 =
        2 * (Erdos86TwoThirds.edgeDensity H - 1 / 2) := by ring
    rw [heq, abs_mul]
    norm_num
  have hright : (2 : ℝ) * (1 / (2 * Real.sqrt (n : ℝ))) = 1 / Real.sqrt (n : ℝ) := by
    field_simp
  rw [hsign] at habssq
  linarith

/-- Explicit finite upper-density bound under the proper-face hypothesis. -/
theorem proper_density_bound {n : ℕ} (hn : 0 < n)
    (H : SimpleGraph (Fin n → Bool)) (hle : H ≤ hypercube n)
    (hproper : ProperFaces H) :
    Erdos86TwoThirds.edgeDensity H ≤ 1 / 2 + 1 / (2 * Real.sqrt (n : ℝ)) := by
  have h := (abs_le.mp (proper_density_abs_bound hn H hle hproper)).2
  linarith

/-- With both colours C₄-free, the fraction of retained cube edges is at most
`1/2 + 1/(2√n)`, for every positive dimension. -/
theorem both_free_density_ratio_bound {n : ℕ} (hn : 0 < n)
    (H : SimpleGraph (Fin n → Bool)) (hle : H ≤ hypercube n)
    (hred : ¬ cycleGraph 4 ⊑ H)
    (hblue : ¬ cycleGraph 4 ⊑ ((hypercube n) \ H)) :
    (H.edgeSet.ncard : ℝ) / ((hypercube n).edgeSet.ncard : ℝ) ≤
      1 / 2 + 1 / (2 * Real.sqrt (n : ℝ)) := by
  have h := proper_density_bound hn H hle (properFaces_of_both_free H hred hblue)
  rw [edgeDensity_eq_normalized hn] at h
  simpa only [cube_edges, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h

/-- Explicit dimension threshold at which the error `1/(2√n)` is below `ε`. -/
lemma correction_lt {n : ℕ} (ε : ℝ) (hε : 0 < ε)
    (hnlarge : (1 / (2 * ε)) ^ 2 < (n : ℝ)) :
    1 / (2 * Real.sqrt (n : ℝ)) < ε := by
  have hnR : (0 : ℝ) < n := lt_of_le_of_lt (sq_nonneg _) hnlarge
  have hrootpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnR
  have hs : (1 / (2 * ε)) ^ 2 < (Real.sqrt (n : ℝ)) ^ 2 := by
    simpa only [Real.sq_sqrt hnR.le] using hnlarge
  have hroot : 1 / (2 * ε) < Real.sqrt (n : ℝ) :=
    (sq_lt_sq₀ (by positivity) hrootpos.le).1 hs
  have hprod := mul_lt_mul_of_pos_right hroot (show (0 : ℝ) < 2 * ε by positivity)
  have heq : (1 / (2 * ε)) * (2 * ε) = 1 := by field_simp
  rw [heq] at hprod
  apply (div_lt_iff₀ (show (0 : ℝ) < 2 * Real.sqrt (n : ℝ) by positivity)).2
  nlinarith

/-- An explicit finite version of the original conclusion under the extra
no-empty-face hypothesis.  It is enough that `n > (1/(2ε))²`. -/
theorem square_forced_of_noEmpty {n : ℕ} (ε : ℝ) (hε : 0 < ε)
    (hnlarge : (1 / (2 * ε)) ^ 2 < (n : ℝ))
    (H : SimpleGraph (Fin n → Bool)) (hle : H ≤ hypercube n)
    (hnonempty : NoEmptyFaces H)
    (hsize : (1 / 2 + ε) * n * 2 ^ (n - 1 : ℕ) ≤ (H.edgeSet.ncard : ℝ)) :
    cycleGraph 4 ⊑ H := by
  classical
  have hnR : (0 : ℝ) < n := lt_of_le_of_lt (sq_nonneg _) hnlarge
  have hnpos : 0 < n := by exact_mod_cast hnR
  have hdenpos : (0 : ℝ) < (n : ℝ) * 2 ^ (n - 1 : ℕ) := by positivity
  have hdensity : 1 / 2 + ε ≤ Erdos86TwoThirds.edgeDensity H := by
    rw [edgeDensity_eq_normalized hnpos]
    apply (le_div_iff₀ hdenpos).2
    simpa only [mul_assoc] using hsize
  by_contra hfree
  have hupper := proper_density_bound hnpos H hle (properFaces_of_free_noEmpty H hfree hnonempty)
  have hsmall := correction_lt ε hε hnlarge
  linarith

/-- For every `ε > 0`, a subgraph of the cube with no empty two-face and at
least `(1/2+ε)` of the cube edges eventually contains a four-cycle.
This is conditional on the genuinely extra no-empty-face assumption. -/
theorem erdos86_with_noEmptyFaces (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ H : SimpleGraph (Fin n → Bool),
      H ≤ hypercube n → NoEmptyFaces H →
      (1 / 2 + ε) * n * 2 ^ (n - 1 : ℕ) ≤ (H.edgeSet.ncard : ℝ) →
      cycleGraph 4 ⊑ H := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((1 / (2 * ε)) ^ 2)
  filter_upwards [Filter.eventually_ge_atTop m] with n hn H hle hnonempty hsize
  have hnmR : (m : ℝ) ≤ n := by exact_mod_cast hn
  exact square_forced_of_noEmpty ε hε (lt_of_lt_of_le hm hnmR) H hle hnonempty hsize

/-- The same asymptotic conclusion with the extra hypothesis that the relative
edge complement `Q_n \ H` is C₄-free. -/
theorem erdos86_under_complement_free (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ H : SimpleGraph (Fin n → Bool),
      H ≤ hypercube n → ¬ cycleGraph 4 ⊑ ((hypercube n) \ H) →
      (1 / 2 + ε) * n * 2 ^ (n - 1 : ℕ) ≤ (H.edgeSet.ncard : ℝ) →
      cycleGraph 4 ⊑ H := by
  filter_upwards [erdos86_with_noEmptyFaces ε hε] with n hforce H hle hblue hsize
  exact hforce H hle (noEmptyFaces_of_complement_free H hblue) hsize

/-- Uniform two-sided asymptotics for all proper face-colourings. -/
theorem proper_density_eventually_abs_lt (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ H : SimpleGraph (Fin n → Bool),
      H ≤ hypercube n → ProperFaces H → |Erdos86TwoThirds.edgeDensity H - 1 / 2| < ε := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((1 / (2 * ε)) ^ 2)
  filter_upwards [Filter.eventually_ge_atTop m] with n hn H hle hproper
  have hnmR : (m : ℝ) ≤ n := by exact_mod_cast hn
  have hnlarge : (1 / (2 * ε)) ^ 2 < (n : ℝ) := lt_of_lt_of_le hm hnmR
  have hnR : (0 : ℝ) < n := lt_of_le_of_lt (sq_nonneg _) hnlarge
  have hnpos : 0 < n := by exact_mod_cast hnR
  exact lt_of_le_of_lt (proper_density_abs_bound hnpos H hle hproper)
    (correction_lt ε hε hnlarge)

/- ## A nonvacuous family of proper colourings -/

/-- The parity of the vertex coordinates preceding direction `i`. -/
noncomputable def prefixValue {n : ℕ} (u : Fin n → Bool) (i : Fin n) : ZMod 2 :=
  ∑ k ∈ Finset.Iio i, if u k then 1 else 0

/-- Flipping at or after `i` leaves its prefix parity unchanged. -/
lemma prefix_flip_ge {n : ℕ} (u : Fin n → Bool) (k i : Fin n) (h : i ≤ k) :
    prefixValue (flip u k) i = prefixValue u i := by
  unfold prefixValue
  apply Finset.sum_congr rfl
  intro a ha
  have hne : a ≠ k := ne_of_lt (lt_of_lt_of_le (Finset.mem_Iio.mp ha) h)
  simp [Erdos86Partial.flip, hne]

/-- Flipping a coordinate before `i` toggles its prefix parity. -/
lemma prefix_flip_lt {n : ℕ} (u : Fin n → Bool) (k i : Fin n) (h : k < i) :
    prefixValue (flip u k) i = prefixValue u i + 1 := by
  have hl (a : Fin n) : (if flip u k a then (1 : ZMod 2) else 0) =
      (if u a then 1 else 0) + if a = k then 1 else 0 := by
    by_cases ha : a = k
    · subst a
      cases hval : u k
      · simp [Erdos86Partial.flip, hval]
      · simp [Erdos86Partial.flip, hval]
        decide
    · simp [Erdos86Partial.flip, ha]
  unfold prefixValue
  simp_rw [hl, Finset.sum_add_distrib]
  simp [h]

/-- Select an edge precisely when the parity of preceding coordinates is zero.
The condition has the same value at both endpoints of an edge. -/
noncomputable def parityGraph (n : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj u v := ∃ i, v = flip u i ∧ prefixValue u i = 0
  symm := ⟨by
    intro u v huv
    obtain ⟨i, rfl, hi⟩ := huv
    refine ⟨i, (flip_same u i).symm, ?_⟩
    simpa only [prefix_flip_ge u i i le_rfl] using hi⟩
  loopless := ⟨by
    intro u h
    obtain ⟨i, hi, _⟩ := h
    exact (flip_adj u i).ne hi⟩

/-- The prefix-parity graph is a subgraph of the cube. -/
lemma parityGraph_le (n : ℕ) : parityGraph n ≤ hypercube n := by
  intro u v huv
  obtain ⟨i, rfl, hi⟩ := huv
  exact flip_adj u i

/-- Explicit membership criterion for a coordinate edge. -/
lemma parityGraph_adj {n : ℕ} (u : Fin n → Bool) (i : Fin n) :
    (parityGraph n).Adj u (flip u i) ↔ prefixValue u i = 0 := by
  constructor
  · rintro ⟨j, heq, hj⟩
    have hij : i = j := flip_injective u heq
    simpa [← hij] using hj
  · intro hi
    exact ⟨i, rfl, hi⟩

/-- The two possible parity values. -/
lemma zmod_two_zero_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hall : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  exact hall x

/-- The number of edges in a face does not depend on the order of its directions. -/
lemma faceEdgeCount_comm {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (u : Fin n → Bool) (i j : Fin n) : faceEdgeCount H u i j = faceEdgeCount H u j i := by
  unfold faceEdgeCount
  ac_rfl

/-- On any face in directions `i < j`, the two `j`-edges have opposite colours. -/
lemma parityGraph_proper_ordered {n : ℕ} (u : Fin n → Bool) (i j : Fin n) (hij : i < j) :
    1 ≤ faceEdgeCount (parityGraph n) u i j ∧ faceEdgeCount (parityGraph n) u i j ≤ 3 := by
  classical
  have hval := zmod_two_zero_one (prefixValue u j)
  rcases hval with h0 | h1
  · have hb : (parityGraph n).Adj u (flip u j) := (parityGraph_adj u j).2 h0
    have hc : ¬ (parityGraph n).Adj (flip u i) (flip (flip u i) j) := by
      rw [parityGraph_adj, prefix_flip_lt u i j hij, h0]
      decide
    by_cases ha : (parityGraph n).Adj u (flip u i) <;>
    by_cases hd : (parityGraph n).Adj (flip u j) (flip (flip u j) i) <;>
    simp_all [faceEdgeCount, edgeIndicator]
  · have hb : ¬ (parityGraph n).Adj u (flip u j) := by
      rw [parityGraph_adj, h1]
      decide
    have hc : (parityGraph n).Adj (flip u i) (flip (flip u i) j) := by
      rw [parityGraph_adj, prefix_flip_lt u i j hij, h1]
      decide
    by_cases ha : (parityGraph n).Adj u (flip u i) <;>
    by_cases hd : (parityGraph n).Adj (flip u j) (flip (flip u j) i) <;>
    simp_all [faceEdgeCount, edgeIndicator]

/-- The prefix-parity construction has no monochromatic coordinate face. -/
lemma parityGraph_proper (n : ℕ) : ProperFaces (parityGraph n) := by
  intro u i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact parityGraph_proper_ordered u i j h
  · simpa only [faceEdgeCount_comm] using parityGraph_proper_ordered u j i h

/-- The two-colour hypothesis is nonvacuous for every dimension. -/
theorem exists_both_free (n : ℕ) :
    ∃ H : SimpleGraph (Fin n → Bool), H ≤ hypercube n ∧
      (¬ cycleGraph 4 ⊑ H) ∧ ¬ cycleGraph 4 ⊑ ((hypercube n) \ H) := by
  refine ⟨parityGraph n, parityGraph_le n, ?_⟩
  exact (properFaces_iff_both_free _ (parityGraph_le n)).1 (parityGraph_proper n)

/-- The prefix at the first coordinate is empty. -/
lemma prefix_zero {n : ℕ} (hn : 0 < n) (u : Fin n → Bool) :
    prefixValue u ⟨0, hn⟩ = 0 := by
  unfold prefixValue
  apply Finset.sum_eq_zero
  intro x hx
  have hx' := Finset.mem_Iio.mp hx
  have hx'' : x.val < 0 := hx'
  omega

/-- A flip below `i` reverses the sign of an `i`-edge. -/
lemma edgeSign_flip_lt {n : ℕ} (u : Fin n → Bool) (k i : Fin n) (hki : k < i) :
    edgeSign (parityGraph n) (flip u k) i = -edgeSign (parityGraph n) u i := by
  classical
  rcases zmod_two_zero_one (prefixValue u i) with h0 | h1
  · simp [edgeSign, edgeIndicator, parityGraph_adj, prefix_flip_lt u k i hki, h0]
    norm_num
  · have htwo : (1 : ZMod 2) + 1 = 0 := by decide
    simp [edgeSign, edgeIndicator, parityGraph_adj, prefix_flip_lt u k i hki, h1, htwo]
    norm_num

/-- All directions except the first have balanced edge signs. -/
lemma sum_paritySign {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (∑ u : Fin n → Bool, edgeSign (parityGraph n) u i) =
      if i = ⟨0, hn⟩ then (2 : ℝ)^n else 0 := by
  classical
  let z : Fin n := ⟨0, hn⟩
  have hz (u : Fin n → Bool) : edgeSign (parityGraph n) u z = 1 := by
    simp [edgeSign, edgeIndicator, parityGraph_adj, z, prefix_zero hn u]
    norm_num
  by_cases hiz : i = z
  · subst i
    rw [if_pos rfl]
    simp_rw [hz]
    simp
  · have hzi : z < i := by
      have : 0 < i.val := by
        have : i.val ≠ 0 := by
          intro hi
          apply hiz
          apply Fin.ext
          exact hi
        omega
      exact this
    have hflip : (∑ u : Fin n → Bool, edgeSign (parityGraph n) (flip u z) i) =
        -(∑ u : Fin n → Bool, edgeSign (parityGraph n) u i) := by
      simp_rw [edgeSign_flip_lt _ z i hzi, Finset.sum_neg_distrib]
    have hinv := sum_flip_real z (fun u => edgeSign (parityGraph n) u i)
    have hi0 : i ≠ (⟨0, hn⟩ : Fin n) := by simpa [z] using hiz
    simp only [if_neg hi0]
    linarith

/-- For `n > 0`, the example has density exactly `1/2 + 1/(2n)`. -/
theorem parityGraph_density {n : ℕ} (hn : 0 < n) :
    Erdos86TwoThirds.edgeDensity (parityGraph n) = 1 / 2 + 1 / (2 * (n : ℝ)) := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hN : (0 : ℝ) < (2 : ℝ)^n := by positivity
  have hsign : (∑ u : Fin n → Bool,
      (2 * ((directions (parityGraph n) u).card : ℝ) - (n : ℝ))) = (2 : ℝ)^n := by
    simp_rw [← sum_edgeSign]
    rw [Finset.sum_comm]
    simp_rw [sum_paritySign hn]
    simp
  have hsign' := signed_degree_sum_edges (parityGraph n) (parityGraph_le n)
  have hedge : 4 * ((parityGraph n).edgeSet.ncard : ℝ) = ((n : ℝ) + 1) * (2 : ℝ)^n := by
    rw [hsign] at hsign'
    linarith
  unfold Erdos86TwoThirds.edgeDensity
  field_simp [ne_of_gt hnR, ne_of_gt hN]
  nlinarith [hedge]

/-- In every positive dimension there are C₄-free graphs of density
`1/2 + 1/(2n)` whose edge-complements are also C₄-free. -/
theorem exists_both_free_with_density {n : ℕ} (hn : 0 < n) :
    ∃ H : SimpleGraph (Fin n → Bool), H ≤ hypercube n ∧
      (¬ cycleGraph 4 ⊑ H) ∧ (¬ cycleGraph 4 ⊑ ((hypercube n) \ H)) ∧
      Erdos86TwoThirds.edgeDensity H = 1 / 2 + 1 / (2 * (n : ℝ)) := by
  refine ⟨parityGraph n, parityGraph_le n, ?_, ?_, parityGraph_density hn⟩
  · exact ((properFaces_iff_both_free _ (parityGraph_le n)).1 (parityGraph_proper n)).1
  · exact ((properFaces_iff_both_free _ (parityGraph_le n)).1 (parityGraph_proper n)).2

#print axioms c4_is_face
#print axioms free_iff_noFullFaces
#print axioms noEmptyFaces_iff_complement_free
#print axioms properFaces_iff_both_free
#print axioms noEmptyFaces_is_genuinely_extra
#print axioms properFaces_of_both_free
#print axioms face_signed_bound
#print axioms pair_signed_bound
#print axioms signed_degree_square_bound
#print axioms signed_edge_square_bound
#print axioms proper_density_square_bound
#print axioms proper_density_abs_bound
#print axioms proper_density_bound
#print axioms both_free_density_ratio_bound
#print axioms square_forced_of_noEmpty
#print axioms erdos86_with_noEmptyFaces
#print axioms erdos86_under_complement_free
#print axioms proper_density_eventually_abs_lt
#print axioms parityGraph_proper
#print axioms exists_both_free
#print axioms parityGraph_density
#print axioms exists_both_free_with_density

end Erdos86Proper
