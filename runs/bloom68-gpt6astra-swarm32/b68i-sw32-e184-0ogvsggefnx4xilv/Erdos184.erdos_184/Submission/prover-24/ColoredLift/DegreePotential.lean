import Submission.ColoredLift.Bound

/-!
# Degree-sensitive potentials for colored lifts

This additive module replaces the logarithmic-in-vertex-count cleanup budget
by the uncolored potential at the current dyadic level. For `k = |A|` and
`m = |E(H)|`, the exact cycle-and-single-edge decomposition of a proper colored
lift has at most `8 * k * (j + 1)^2 + 2 * (m / 2^j)` pieces, for every `j`.
In particular `m ≤ k * 2^(j+1)` gives `12 * k * (j+1)^2` pieces.

The support transport preserves the edge count exactly. All division and
logarithms are natural-number operations, and empty vertex and color types
are included. No bound depends on the number of colors. This is local
supporting infrastructure, not a linear Erdős–Gallai decomposition theorem.
-/

namespace ColoredLift

open SimpleGraph LongRainbow

section Support

variable {V W : Type*} [Fintype V] [Fintype W]

open scoped Classical in
/-- An injective support pullback preserves the exact number of edges. -/
lemma card_edges_comap_of_support (G : SimpleGraph W) (f : V → W)
    (hf : Function.Injective f)
    (hs : ∀ u v, G.Adj u v → u ∈ Set.range f) :
    (G.comap f).edgeFinset.card = G.edgeFinset.card := by
  classical
  calc
    (G.comap f).edgeFinset.card = (G.comap f).edgeSet.ncard := by
      rw [← coe_edgeFinset, Set.ncard_coe_finset]
    _ = (Sym2.map f '' (G.comap f).edgeSet).ncard :=
      (Set.ncard_image_of_injective _ (Sym2.map.injective hf)).symm
    _ = G.edgeFinset.card := by
      rw [image_edgeSet_comap G f hs, ← coe_edgeFinset, Set.ncard_coe_finset]

open scoped Classical in
/-- Apply the uncolored potential on a smaller support, without changing `m`. -/
lemma hasDecomposition_potential_of_support (G : SimpleGraph W) (f : V → W)
    (hf : Function.Injective f)
    (hs : ∀ u v, G.Adj u v → u ∈ Set.range f) (j : ℕ) :
    HasDecomposition G
      (2 * Fintype.card V * j + G.edgeFinset.card / 2 ^ j + Fintype.card V) := by
  classical
  have h : HasDecomposition (G.comap f)
      (2 * Fintype.card V * j + (G.comap f).edgeFinset.card / 2 ^ j + Fintype.card V) :=
    (G.comap f).exists_cycle_edge_decomposition_card_le_potential j
  have hc := card_edges_comap_of_support G f hf hs
  simp only [edgeFinset_card, ← Nat.card_eq_fintype_card] at h hc ⊢
  rw [hc] at h
  exact h.map (Hom.comap f G) hf (image_edgeSet_comap G f hs)

end Support

section TotalColoring

variable {A B : Type*} [Fintype A] [Fintype B]

open scoped Classical in
/-- Dyadic chosen-color cleanup: use precisely the edges of the selected core. -/
theorem chosenColors_decomposition_degree_potential (H : SimpleGraph A)
    (c : Sym2 A → B) (hp : Proper H c) (S : Finset B) (j : ℕ) :
    HasDecomposition (graph (restrictColors H c S) c)
      (2 * (Fintype.card A + S.card) * j +
        (2 * (restrictColors H c S).edgeFinset.card) / 2 ^ j +
        (Fintype.card A + S.card)) := by
  classical
  have h := hasDecomposition_potential_of_support (graph (restrictColors H c S) c)
    (colorSupportEmbedding (A := A) S) (colorSupportEmbedding S).injective
    (chosenColors_supported H c S) j
  simpa only [card_colorSupport, card_graph_edges (hp.mono (restrictColors_le H c S))]
    using h

open scoped Classical in
/-- At most `k` selected colors need only `2*k` support vertices. -/
theorem chosenColors_decomposition_degree_potential_le (H : SimpleGraph A)
    (c : Sym2 A → B) (hp : Proper H c) (S : Finset B)
    (hS : S.card ≤ Fintype.card A) (j : ℕ) :
    HasDecomposition (graph (restrictColors H c S) c)
      (4 * Fintype.card A * j +
        (2 * (restrictColors H c S).edgeFinset.card) / 2 ^ j + 2 * Fintype.card A) := by
  apply (chosenColors_decomposition_degree_potential H c hp S j).mono
  have hnj := Nat.mul_le_mul_right j hS
  nlinarith

/-- The rounding loss in doubling a numerator is at most one. -/
lemma double_div_le (m : ℕ) {d : ℕ} (hd : 0 < d) :
    (2 * m) / d ≤ 2 * (m / d) + 1 := by
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hd).mpr
  have h := Nat.lt_mul_div_succ m hd
  nlinarith

/-- A division-free dyadic edge budget controls the previous-scale quotient. -/
lemma div_pow_le_two_mul_of_le {m k j : ℕ} (h : m ≤ k * 2 ^ (j + 1)) :
    m / 2 ^ j ≤ 2 * k := by
  calc
    m / 2 ^ j ≤ ((2 * k) * 2 ^ j) / 2 ^ j :=
      Nat.div_le_div_right (by simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using h)
    _ = 2 * k := Nat.mul_div_cancel _ (pow_pos (by decide) _)

open scoped Classical in
/-- The degree-sensitive dyadic potential, uniform in the ambient color type.
The decomposition is exact, and its pieces are connected 2-regular subgraphs
or single-edge subgraphs of the lift. -/
theorem decomposition_degree_potential (H : SimpleGraph A) (c : Sym2 A → B)
    (hp : Proper H c) (j : ℕ) :
    HasDecomposition (graph H c)
      (8 * Fintype.card A * (j + 1) ^ 2 + 2 * (H.edgeFinset.card / 2 ^ j)) := by
  classical
  by_cases hk : Fintype.card A = 0
  · have hm : H.edgeFinset.card = 0 := Nat.eq_zero_of_le_zero
      (by simpa [hk] using H.card_edgeFinset_le_card_choose_two)
    apply (hasDecomposition_singleEdges (graph H c)).mono
    simp [card_graph_edges hp, hk, hm]
  · have hkpos : 0 < Fintype.card A := Nat.pos_of_ne_zero hk
    induction j generalizing H with
    | zero =>
      apply (hasDecomposition_singleEdges (graph H c)).mono
      rw [card_graph_edges hp]
      simp only [pow_zero, Nat.div_one]
      omega
    | succ j outer =>
      generalize hcard : H.edgeFinset.card = m
      induction m using Nat.strong_induction_on generalizing H with
      | h m inner =>
        let ell := max 3 (2 ^ (j + 1))
        by_cases hcycle : ∃ n, ell ≤ n ∧ RainbowCycle H c n
        · obtain ⟨n, hn, hr⟩ := hcycle
          obtain ⟨K, hK, hKn, C, hC, hCeq⟩ := rainbowCycle_lifts hr
          let R := H \ K
          have hsum : R.edgeFinset.card + n = m := by
            rw [← hcard, ← hKn]
            change (H \ K).edgeFinset.card + K.edgeFinset.card = H.edgeFinset.card
            rw [edgeFinset_sdiff]
            exact Finset.card_sdiff_add_card_eq_card (edgeFinset_mono hK)
          have hnpos : 0 < n := by dsimp [ell] at hn; omega
          have hRlt : R.edgeFinset.card < m := by omega
          have dR := inner R.edgeFinset.card hRlt R (hp.mono sdiff_le)
            (by simp only [edgeFinset_card, ← Nat.card_eq_fintype_card])
          have dR' : HasDecomposition ((graph H c) \ C.spanningCoe)
              (8 * Fintype.card A * (j + 1 + 1) ^ 2 +
                2 * (R.edgeFinset.card / 2 ^ (j + 1))) := by
            rw [hCeq, ← graph_sdiff hp hK]
            exact dR
          apply (dR'.insert_cycle hC).mono
          have hpow : 0 < 2 ^ (j + 1) := pow_pos (by decide) _
          have hdiv : R.edgeFinset.card / 2 ^ (j + 1) + 1 ≤ m / 2 ^ (j + 1) := by
            calc
              R.edgeFinset.card / 2 ^ (j + 1) + 1 =
                  (R.edgeFinset.card + 2 ^ (j + 1)) / 2 ^ (j + 1) :=
                (Nat.add_div_right _ hpow).symm
              _ ≤ m / 2 ^ (j + 1) :=
                Nat.div_le_div_right (by dsimp [ell] at hn; omega)
          omega
        · have hno : ∀ n, ell ≤ n → ¬ RainbowCycle H c n := by
            intro n hn hc
            exact hcycle ⟨n, hn, hc⟩
          obtain ⟨S, hS, hshort⟩ := exists_selectedColors_residual_le H c hno
          let K := restrictColors H c S
          let R := H \ K
          have dK := chosenColors_decomposition_degree_potential_le H c hp S
            (hS.trans (Nat.sub_le _ _)) (j + 1)
          have dR := outer R (hp.mono sdiff_le)
          have hsum : R.edgeFinset.card + K.edgeFinset.card = m := by
            rw [← hcard]
            change (H \ K).edgeFinset.card + K.edgeFinset.card = H.edgeFinset.card
            rw [edgeFinset_sdiff]
            exact Finset.card_sdiff_add_card_eq_card (edgeFinset_mono (restrictColors_le H c S))
          have hell : ell - 3 ≤ 2 ^ (j + 1) := by
            change max 3 (2 ^ (j + 1)) - 3 ≤ 2 ^ (j + 1)
            by_cases h : 3 ≤ 2 ^ (j + 1)
            · rw [max_eq_right h]
              exact Nat.sub_le _ _
            · rw [max_eq_left (Nat.le_of_not_ge h)]
              simp
          have hRbound : R.edgeFinset.card ≤ Fintype.card A * 2 ^ (j + 1) := by
            calc
              R.edgeFinset.card ≤ (ell - 3) * (Fintype.card A - 1) := hshort
              _ ≤ 2 ^ (j + 1) * Fintype.card A :=
                Nat.mul_le_mul hell (Nat.sub_le _ _)
              _ = Fintype.card A * 2 ^ (j + 1) := Nat.mul_comm _ _
          have hdiv := div_pow_le_two_mul_of_le hRbound
          have hcore : (2 * K.edgeFinset.card) / 2 ^ (j + 1) ≤
              2 * (m / 2 ^ (j + 1)) + 1 := by
            exact (Nat.div_le_div_right (Nat.mul_le_mul_left 2 (by omega :
              K.edgeFinset.card ≤ m))).trans (double_div_le m (pow_pos (by decide) _))
          apply (HasDecomposition.lift_split hp (restrictColors_le H c S) dK dR).mono
          dsimp only [K] at hcore
          simp only [edgeFinset_card, ← Nat.card_eq_fintype_card] at hkpos hdiv hcore ⊢
          nlinarith [Nat.zero_le (Nat.card A * j)]

open scoped Classical in
/-- A sparse dyadic level gives a quadratic-in-level bound with absolute constant 12. -/
theorem decomposition_of_edge_le_dyadic (H : SimpleGraph A) (c : Sym2 A → B)
    (hp : Proper H c) (j : ℕ)
    (hm : H.edgeFinset.card ≤ Fintype.card A * 2 ^ (j + 1)) :
    HasDecomposition (graph H c) (12 * Fintype.card A * (j + 1) ^ 2) := by
  classical
  apply (decomposition_degree_potential H c hp j).mono
  have hdiv := div_pow_le_two_mul_of_le hm
  have hj : 1 ≤ (j + 1) ^ 2 := Nat.succ_le_of_lt (pow_pos (Nat.succ_pos j) _)
  have hmul := Nat.mul_le_mul_left (4 * Fintype.card A) hj
  nlinarith

open scoped Classical in
/-- The dyadic threshold obtained from integer edge density, including `|A| = 0`. -/
lemma edge_le_card_mul_pow_log_density (H : SimpleGraph A) :
    H.edgeFinset.card ≤ Fintype.card A *
      2 ^ (Nat.log 2 (H.edgeFinset.card / Fintype.card A + 1) + 1) := by
  classical
  by_cases hk : Fintype.card A = 0
  · simpa [hk] using H.card_edgeFinset_le_card_choose_two
  · exact (Nat.lt_mul_div_succ H.edgeFinset.card (Nat.pos_of_ne_zero hk)).le.trans
      (Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self (by decide) _).le)

open scoped Classical in
/-- A logarithmic bound in edge density `m/k`, not in the vertex count. -/
theorem decomposition_edge_density (H : SimpleGraph A) (c : Sym2 A → B)
    (hp : Proper H c) :
    HasDecomposition (graph H c)
      (12 * Fintype.card A *
        (Nat.log 2 (H.edgeFinset.card / Fintype.card A + 1) + 1) ^ 2) :=
  decomposition_of_edge_le_dyadic H c hp _ (edge_le_card_mul_pow_log_density H)

open scoped Classical in
/-- Conventional integer average degree `2*m/k` also gives the same constant. -/
theorem decomposition_average_degree (H : SimpleGraph A) (c : Sym2 A → B)
    (hp : Proper H c) :
    HasDecomposition (graph H c)
      (12 * Fintype.card A *
        (Nat.log 2 (2 * H.edgeFinset.card / Fintype.card A + 1) + 1) ^ 2) := by
  classical
  apply (decomposition_edge_density H c hp).mono
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  apply Nat.add_le_add_right
  apply Nat.log_mono_right
  exact Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1

end TotalColoring

section EdgeColoring

variable {A B : Type*} [Fintype A] [Fintype B]

open scoped Classical in
/-- The full dyadic potential for a coloring defined only on actual edges. -/
theorem edgeColoring_decomposition_degree_potential (H : SimpleGraph A)
    (c : H.edgeSet → B) (hp : ProperEdgeColoring H c) (j : ℕ) :
    HasDecomposition (edgeColorGraph H c)
      (8 * Fintype.card A * (j + 1) ^ 2 + 2 * (H.edgeFinset.card / 2 ^ j)) := by
  classical
  cases isEmpty_or_nonempty B with
  | inl hB =>
    let : IsEmpty B := hB
    rw [edgeColorGraph_eq_bot_of_isEmpty]
    refine ⟨∅, by simp, ?_, by simp⟩
    simp [IsDecomposition]
  | inr hB =>
    let : Nonempty B := hB
    rw [edgeColorGraph_eq_extend]
    exact decomposition_degree_potential H (extendColor H c) (extendColor_proper hp) j

open scoped Classical in
/-- Sparse-level consequence for an edge-subtype coloring. -/
theorem edgeColoring_decomposition_of_edge_le_dyadic (H : SimpleGraph A)
    (c : H.edgeSet → B) (hp : ProperEdgeColoring H c) (j : ℕ)
    (hm : H.edgeFinset.card ≤ Fintype.card A * 2 ^ (j + 1)) :
    HasDecomposition (edgeColorGraph H c) (12 * Fintype.card A * (j + 1) ^ 2) := by
  classical
  apply (edgeColoring_decomposition_degree_potential H c hp j).mono
  have hdiv := div_pow_le_two_mul_of_le hm
  have hj : 1 ≤ (j + 1) ^ 2 := Nat.succ_le_of_lt (pow_pos (Nat.succ_pos j) _)
  have hmul := Nat.mul_le_mul_left (4 * Fintype.card A) hj
  nlinarith

open scoped Classical in
/-- Integer edge-density bound for a proper edge-subtype coloring. -/
theorem edgeColoring_decomposition_edge_density (H : SimpleGraph A)
    (c : H.edgeSet → B) (hp : ProperEdgeColoring H c) :
    HasDecomposition (edgeColorGraph H c)
      (12 * Fintype.card A *
        (Nat.log 2 (H.edgeFinset.card / Fintype.card A + 1) + 1) ^ 2) :=
  edgeColoring_decomposition_of_edge_le_dyadic H c hp _ (edge_le_card_mul_pow_log_density H)

open scoped Classical in
/-- Integer average-degree bound for a proper edge-subtype coloring. -/
theorem edgeColoring_decomposition_average_degree (H : SimpleGraph A)
    (c : H.edgeSet → B) (hp : ProperEdgeColoring H c) :
    HasDecomposition (edgeColorGraph H c)
      (12 * Fintype.card A *
        (Nat.log 2 (2 * H.edgeFinset.card / Fintype.card A + 1) + 1) ^ 2) := by
  classical
  apply (edgeColoring_decomposition_edge_density H c hp).mono
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  apply Nat.add_le_add_right
  apply Nat.log_mono_right
  exact Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1

end EdgeColoring

end ColoredLift
