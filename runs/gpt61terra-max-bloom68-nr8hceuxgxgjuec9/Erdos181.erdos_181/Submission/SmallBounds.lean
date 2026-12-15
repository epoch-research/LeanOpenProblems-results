import Submission.Partial

/-!
# A 12-vertex coloring without a monochromatic 3-cube

The first color is the following explicit graph. Vertex 0 is universal. The
vertices 2 through 11 form five classes of two; consecutive classes on a
5-cycle are completely joined, and there are no other edges among these ten
vertices. Vertex 1 is joined to 0 and to the first of the five classes. The
second color is the graph complement.

A 3-cube is `K₄,₄` with a perfect matching removed. For each of the 495 possible
4-vertex sets in the first bipartition, the finite certificate checks that
four distinct vertices in the other bipartition cannot satisfy the twelve
required adjacencies, in either color. The certificate is checked by Lean's
kernel using `decide +kernel`. A separate finite check proves that the compact
bit-mask adjacency table used by the certificate agrees with the explicit
structural definition of the graph. Extra edges are allowed: the result
excludes ordinary subgraph copies, not merely induced copies.

This gives `13 ≤ R(Q₃)` and improves the lower bound on every real uniform
multiplier from `3/2` to `13/8`. It does not assert the matching upper bound.
-/

namespace Erdos181Partial

open SimpleGraph

/-- Adjacency masks used only for the finite certificate. -/
private def cubeRow (x : Fin 12) : ℕ :=
  match x.val with
  | 0 => 4094
  | 1 => 13
  | 2 | 3 => 3123
  | 4 | 5 => 205
  | 6 | 7 => 817
  | 8 | 9 => 3265
  | _ => 781

private def cubeEdge (x y : Fin 12) : Bool := (cubeRow x).testBit y.val


/-- The five doubled classes are {2,3}, {4,5}, {6,7}, {8,9}, {10,11}.
    Consecutive classes of the 5-cycle are completely joined; 0 is universal,
    and 1 is joined only to 0 and the first class. -/
def twelveCubeRedAdj (x y : Fin 12) : Prop :=
  x ≠ y ∧
  (x.val = 0 ∨ y.val = 0 ∨
    (x.val = 1 ∧ y.val / 2 = 1) ∨ (y.val = 1 ∧ x.val / 2 = 1) ∨
    (2 ≤ x.val ∧ 2 ≤ y.val ∧
      ((((x.val - 2) / 2) + 1) % 5 = (y.val - 2) / 2 ∨
       (((y.val - 2) / 2) + 1) % 5 = (x.val - 2) / 2)))

private instance twelveCubeRedAdjDecidable (x y : Fin 12) : Decidable (twelveCubeRedAdj x y) := by
  unfold twelveCubeRedAdj
  infer_instance

def twelveCubeColoring : SimpleGraph (Fin 12) where
  Adj := twelveCubeRedAdj
  symm.symm := by
    intro x y h
    obtain ⟨hne, h⟩ := h
    refine ⟨hne.symm, ?_⟩
    tauto
  loopless.irrefl := fun _ h => h.1 rfl

/-- The compact bit-mask checker agrees with the structured graph. -/
private lemma cubeEdge_correct : ∀ x y, cubeEdge x y = true ↔ twelveCubeColoring.Adj x y := by
  change ∀ x y, cubeEdge x y = true ↔ twelveCubeRedAdj x y
  decide +kernel

/-- `x` is outside `{a,b,c,d}` and has the chosen color to `b,c,d`. -/
private def extensionCandidate (col : Bool) (a b c d x : Fin 12) : Bool :=
  (x != a) && (x != b) && (x != c) && (x != d) &&
  (cubeEdge b x == col) && (cubeEdge c x == col) && (cubeEdge d x == col)

/-- No four distinct vertices realize all four required triple-neighborhoods. -/
private def noFourExtension (col : Bool) (a b c d : Fin 12) : Prop :=
  ∀ p : Fin 12, extensionCandidate col a b c d p = true →
  ∀ q : Fin 12, q ≠ p → extensionCandidate col b a c d q = true →
  ∀ r : Fin 12, r ≠ p → r ≠ q → extensionCandidate col c a b d r = true →
  ∀ s : Fin 12, s ≠ p → s ≠ q → s ≠ r → extensionCandidate col d a b c s = true → False

private instance noFourExtensionDecidable (col : Bool) (a b c d : Fin 12) : Decidable (noFourExtension col a b c d) := by
  unfold noFourExtension
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Exhaust the 495 sorted 4-sets, for both colors, by kernel reduction. -/
private lemma sortedFourCertificate : ∀ (col : Bool) (a b c d : Fin 12),
    a < b → b < c → c < d → noFourExtension col a b c d := by
  decide +kernel


-- These vertices give the bipartition of `Q₃` as `K₄,₄` minus a matching.
private def evenCubeVertex : Fin 4 → Fin 3 → Bool :=
  ![![false, false, false], ![false, true, true],
    ![true, false, true], ![true, true, false]]

private def oddCubeVertex : Fin 4 → Fin 3 → Bool :=
  ![![true, true, true], ![true, false, false],
    ![false, true, false], ![false, false, true]]

private lemma evenCubeVertex_injective : Function.Injective evenCubeVertex := by decide +kernel
private lemma oddCubeVertex_injective : Function.Injective oddCubeVertex := by decide +kernel
private lemma evenCubeVertex_ne_oddCubeVertex : ∀ i j, evenCubeVertex i ≠ oddCubeVertex j := by decide +kernel
private lemma evenCubeVertex_adj_oddCubeVertex : ∀ i j : Fin 4, i ≠ j →
    (hypercube 3).Adj (evenCubeVertex i) (oddCubeVertex j) := by
  change ∀ i j : Fin 4, i ≠ j →
    (Finset.univ.filter fun k : Fin 3 => evenCubeVertex i k ≠ oddCubeVertex j k).card = 1
  decide +kernel

private lemma candidate_of_edges {col : Bool} {a b c d x : Fin 12}
    (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c) (hd : x ≠ d)
    (hbx : cubeEdge b x = col) (hcx : cubeEdge c x = col) (hdx : cubeEdge d x = col) :
    extensionCandidate col a b c d x = true := by
  simp [extensionCandidate, ha, hb, hc, hd, hbx, hcx, hdx]


/-- A finite, sorted certificate rules out a graph containing K₄,₄ minus a matching. -/
private lemma no_four_by_four (col : Bool) (P Q : Fin 4 → Fin 12)
    (hP : Function.Injective P) (hQ : Function.Injective Q)
    (hPQne : ∀ i j, P i ≠ Q j)
    (hPQedge : ∀ i j, i ≠ j → cubeEdge (P i) (Q j) = col) : False := by
  classical
  let S : Finset (Fin 12) := Finset.univ.image P
  have hS : S.card = 4 := by
    simp [S, Finset.card_image_of_injective, hP]
  let ord : Fin 4 ↪o Fin 12 := S.orderEmbOfFin hS
  have hex (i : Fin 4) : ∃ j, P j = ord i := by
    have hm : ord i ∈ S := Finset.orderEmbOfFin_mem S hS i
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
    exact ⟨j, hj⟩
  choose perm hperm using hex
  have hperm_inj : Function.Injective perm := by
    intro i j hij
    have heq : ord i = ord j := by rw [← hperm i, ← hperm j, hij]
    exact ord.injective heq
  let A : Fin 4 → Fin 12 := fun i => P (perm i)
  let B : Fin 4 → Fin 12 := fun i => Q (perm i)
  have hA : StrictMono A := by
    intro i j hij
    change P (perm i) < P (perm j)
    rw [hperm i, hperm j]
    exact ord.strictMono hij
  have hBne (i j : Fin 4) (hij : i ≠ j) : B i ≠ B j :=
    hQ.ne (hperm_inj.ne hij)
  have hgood (i j k l : Fin 4) (hji : j ≠ i) (hki : k ≠ i) (hli : l ≠ i) :
      extensionCandidate col (A i) (A j) (A k) (A l) (B i) = true := by
    apply candidate_of_edges
    · exact (hPQne (perm i) (perm i)).symm
    · exact (hPQne (perm j) (perm i)).symm
    · exact (hPQne (perm k) (perm i)).symm
    · exact (hPQne (perm l) (perm i)).symm
    · exact hPQedge _ _ (hperm_inj.ne hji)
    · exact hPQedge _ _ (hperm_inj.ne hki)
    · exact hPQedge _ _ (hperm_inj.ne hli)
  have h0 := hgood 0 1 2 3 (by decide) (by decide) (by decide)
  have h1 := hgood 1 0 2 3 (by decide) (by decide) (by decide)
  have h2 := hgood 2 0 1 3 (by decide) (by decide) (by decide)
  have h3 := hgood 3 0 1 2 (by decide) (by decide) (by decide)
  have cert := sortedFourCertificate col (A 0) (A 1) (A 2) (A 3)
    (hA (by decide)) (hA (by decide)) (hA (by decide))
  exact cert (B 0) h0 (B 1) (hBne 1 0 (by decide)) h1
    (B 2) (hBne 2 0 (by decide)) (hBne 2 1 (by decide)) h2
    (B 3) (hBne 3 0 (by decide)) (hBne 3 1 (by decide))
    (hBne 3 2 (by decide)) h3


private def cubeColorGraph (col : Bool) : SimpleGraph (Fin 12) := if col then twelveCubeColoring else twelveCubeColoringᶜ

private lemma cubeEdge_of_colorGraph_adj (col : Bool) (x y : Fin 12)
    (h : (cubeColorGraph col).Adj x y) : cubeEdge x y = col := by
  cases col with
  | false =>
      change twelveCubeColoringᶜ.Adj x y at h
      rw [SimpleGraph.compl_adj] at h
      have hnot : ¬ twelveCubeColoring.Adj x y := h.2
      have he : ¬ cubeEdge x y = true := fun ht => hnot ((cubeEdge_correct x y).mp ht)
      cases hh : cubeEdge x y <;> simp_all
  | true =>
      exact (cubeEdge_correct x y).mpr h

/-- Every ordinary graph copy of the 3-cube would yield the forbidden matrix. -/
private theorem no_cube_color (col : Bool) : ¬ (hypercube 3).IsContained (cubeColorGraph col) := by
  rintro ⟨f⟩
  let P : Fin 4 → Fin 12 := fun i => f (evenCubeVertex i)
  let Q : Fin 4 → Fin 12 := fun i => f (oddCubeVertex i)
  have hP : Function.Injective P := f.injective.comp evenCubeVertex_injective
  have hQ : Function.Injective Q := f.injective.comp oddCubeVertex_injective
  have hPQne (i j : Fin 4) : P i ≠ Q j := by
    intro h
    exact evenCubeVertex_ne_oddCubeVertex i j (f.injective h)
  have hPQedge (i j : Fin 4) (hij : i ≠ j) : cubeEdge (P i) (Q j) = col :=
    cubeEdge_of_colorGraph_adj col _ _ (f.toHom.map_adj (evenCubeVertex_adj_oddCubeVertex i j hij))
  exact no_four_by_four col P Q hP hQ hPQne hPQedge

/-- The explicit coloring has no (not necessarily induced) cube in either color. -/
theorem cube_twelve_coloring_avoids :
    ¬ (hypercube 3).IsContained twelveCubeColoring ∧
      ¬ (hypercube 3).IsContained twelveCubeColoringᶜ := by
  constructor
  · simpa [cubeColorGraph] using no_cube_color true
  · simpa [cubeColorGraph] using no_cube_color false

/-- There is a 2-coloring of all pairs of `Fin 12` with no monochromatic cube. -/
theorem cube_three_twelve_coloring_witness :
    ∃ C : SimpleGraph (Fin 12),
      ¬ (hypercube 3).IsContained C ∧ ¬ (hypercube 3).IsContained Cᶜ :=
  ⟨twelveCubeColoring, cube_twelve_coloring_avoids⟩

/-- The 3-dimensional cube has diagonal Ramsey number at least 13. -/
theorem cube_three_ramsey_ge_thirteen : 13 ≤ diagonalGraphRamsey (hypercube 3) := by
  have h : 12 < diagonalGraphRamsey (hypercube 3) :=
    (Erdos181Partial.diag_gt_iff_bad_coloring _ 12).2 cube_three_twelve_coloring_witness
  omega

/-- Every real uniform multiplier for all cube Ramsey numbers is at least `13/8`. -/
theorem cube_uniform_constant_ge_thirteen_eighths (C : ℝ)
    (hC : ∀ n : ℕ, (diagonalGraphRamsey (hypercube n) : ℝ) ≤ C * 2 ^ n) :
    (13 : ℝ) / 8 ≤ C := by
  have hlower : (13 : ℝ) ≤ (diagonalGraphRamsey (hypercube 3) : ℝ) := by
    exact_mod_cast cube_three_ramsey_ge_thirteen
  have hupper : (diagonalGraphRamsey (hypercube 3) : ℝ) ≤ C * 8 := by
    have h := hC 3
    norm_num at h
    exact h
  linarith

/-- In fact any smaller multiplier already fails in dimension three. -/
theorem cube_constant_below_thirteen_eighths_fails (C : ℝ) (hC : C < (13 : ℝ) / 8) :
    C * 2 ^ 3 < (diagonalGraphRamsey (hypercube 3) : ℝ) := by
  have hlower : (13 : ℝ) ≤ (diagonalGraphRamsey (hypercube 3) : ℝ) := by
    exact_mod_cast cube_three_ramsey_ge_thirteen
  norm_num
  linarith


#print axioms cube_twelve_coloring_avoids
#print axioms cube_three_twelve_coloring_witness
#print axioms cube_three_ramsey_ge_thirteen
#print axioms cube_uniform_constant_ge_thirteen_eighths
#print axioms cube_constant_below_thirteen_eighths_fails

end Erdos181Partial
