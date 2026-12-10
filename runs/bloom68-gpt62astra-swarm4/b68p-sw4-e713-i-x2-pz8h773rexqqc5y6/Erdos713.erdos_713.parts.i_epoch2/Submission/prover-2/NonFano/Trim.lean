import Submission.NonFano.Sampling

/-! # High-degree trimming at the three-halves scale

The hypothesis of the sampling estimate is purely hereditary and local in size:
only edge bounds on induced subgraphs of the one input graph are used. The trim
itself is spanning, so even isolated vertices of a forbidden graph cause no issue.
-/

namespace NonFano
open Finset SimpleGraph

/-- The three-halves scale in a convenient form also valid at zero. -/
noncomputable def scale32 (n : ℕ) : ℝ := n * Real.sqrt n

theorem scale32_eq_rpow (n : ℕ) : scale32 n = (n : ℝ) ^ (3/2 : ℝ) := by
  rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num, Real.rpow_add_of_nonneg (by positivity) (by norm_num)
    (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]; rfl

theorem scale32_nonneg (n : ℕ) : 0 ≤ scale32 n := by unfold scale32; positivity

theorem scale32_pos {n : ℕ} (hn : 0 < n) : 0 < scale32 n := by unfold scale32; positivity

@[simp] theorem scale32_zero : scale32 0 = 0 := by simp [scale32]

private theorem scale32_le_four {m s : ℕ} (h : m ≤ 2*s) : scale32 m ≤ 4 * scale32 s := by
  have hm : (m : ℝ) ≤ 2 * s := by exact_mod_cast h
  have h2 : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hs : Real.sqrt m ≤ 2 * Real.sqrt s := calc
    _ ≤ Real.sqrt (2*s) := Real.sqrt_le_sqrt hm
    _ ≤ _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; gcongr
  exact (mul_le_mul hm hs (Real.sqrt_nonneg _) (by positivity)).trans_eq (by unfold scale32; ring)

variable {V W : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A scale bound only on vertex subsets of this graph, not all graphs or all orders. -/
def InducedBound (c : ℝ) : Prop :=
  ∀ U : Finset V, ((onSet G U).edgeFinset.card : ℝ) ≤ c * scale32 U.card

omit [DecidableEq V] [DecidableRel G.Adj] in
@[simp] theorem onSet_univ : onSet G univ = G := by ext; simp

theorem InducedBound.edges_le {c : ℝ} (h : InducedBound G c) :
    (G.edgeFinset.card : ℝ) ≤ c * scale32 (Fintype.card V) := by
  simpa [edgeFinset_onSet] using h univ

/-- On an `F`-free host, a prefix of the extremal profile is enough. -/
theorem inducedBound_of_extremalNumber (F : SimpleGraph W) (hf : F.Free G) {c : ℝ}
    (h : ∀ k ≤ Fintype.card V, (extremalNumber k F : ℝ) ≤ c * scale32 k) : InducedBound G c := by
  intro U; rw [card_edges_onSet]
  have hf' : F.Free (G.induce (U : Set V)) := fun h' => hf (h'.trans ⟨Copy.induce G _⟩)
  have hcard := card_edgeFinset_le_extremalNumber hf'
  have hU : Fintype.card (U : Set V) = U.card := Fintype.card_coe U
  rw [hU] at hcard
  exact (Nat.cast_le.mpr hcard).trans (h U.card U.card_le_univ)

/-- The sampler estimate on *any* specified set: there is no threshold or
almost-regularity hypothesis here. -/
theorem degree_mass_le (S : Finset V) {c : ℝ} (hc : 0 ≤ c) (h : InducedBound G c) :
    ((∑ v ∈ S, G.degree v : ℕ) : ℝ) ≤ 8*c * Fintype.card V * Real.sqrt S.card := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  obtain ⟨T,hT,hm⟩ := exists_degree_sample G S
  have hs : (S ∪ T).card ≤ 2*S.card := by have := card_union_le S T; omega
  have hm' : (S.card : ℝ) * (∑ v ∈ S, G.degree v : ℕ) ≤
      Fintype.card V * (2 * ((onSet G (S ∪ T)).edgeFinset.card : ℝ)) := by exact_mod_cast hm
  apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < S.card by exact_mod_cast card_pos.mpr hS)).mp
  calc
    _ ≤ _ := hm'
    _ ≤ (Fintype.card V : ℝ) * (2 * (c * scale32 (S ∪ T).card)) := by
      gcongr _ * (2 * ?_); exact h _
    _ ≤ (Fintype.card V : ℝ) * (2 * (c * (4 * scale32 S.card))) := by
      gcongr _ * (2 * (_ * ?_)); exact scale32_le_four hs
    _ = _ := by unfold scale32; ring

/-- Vertices strictly above an absolute degree cutoff. -/
noncomputable def highSet (D : ℝ) : Finset V := univ.filter fun v => D < (G.degree v : ℝ)

omit [DecidableEq V] in
@[simp] theorem mem_highSet {D : ℝ} {v : V} : v ∈ highSet G D ↔ D < (G.degree v : ℝ) := by
  simp [highSet]

/-- Delete all edges at a high vertex, keeping exactly the original vertex type. -/
noncomputable abbrev trimmed (D : ℝ) := onSet G (highSet G D)ᶜ

theorem trimmed_le (D : ℝ) : trimmed G D ≤ G := onSet_le ..

theorem free_trimmed (F : SimpleGraph W) (hf : F.Free G) (D : ℝ) : F.Free (trimmed G D) :=
  fun h => hf (h.mono_right (trimmed_le G D))

theorem trimmed_maxDegree_le {D : ℝ} (hD : 0 ≤ D) : ((trimmed G D).maxDegree : ℝ) ≤ D := by
  apply (Nat.cast_le.mpr ((trimmed G D).maxDegree_le_of_forall_degree_le ⌊D⌋₊ ?_)).trans (Nat.floor_le hD)
  intro v; apply Nat.le_floor
  by_cases hv : v ∈ highSet G D
  · have hzero : (trimmed G D).degree v = 0 := ((trimmed G D).degree_eq_zero _).mpr <|
      fun _ ha => (mem_compl.mp ha.1) hv
    simpa [hzero] using hD
  · exact (Nat.cast_le.mpr (SimpleGraph.degree_le_of_le (v := v) (trimmed_le G D))).trans <|
      le_of_not_gt ((mem_highSet G).not.mp hv)

omit [DecidableEq V] in
/-- Markov's degree-count bound without any division. -/
theorem highSet_card_mul_le (D : ℝ) :
    ((highSet G D).card : ℝ) * D ≤ 2 * G.edgeFinset.card := by
  calc
    _ = ∑ _ ∈ highSet G D, D := by simp
    _ ≤ ∑ v ∈ highSet G D, (G.degree v : ℝ) := sum_le_sum fun _ hv => ((mem_highSet G).mp hv).le
    _ ≤ ∑ v, (G.degree v : ℝ) := sum_le_univ_sum_of_nonneg fun _ => by positivity
    _ = _ := by exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- No asymptotic errors: deleting an arbitrary set of `s` vertices costs at most
`8 c n sqrt(s)` under the induced bound. -/
theorem deletion_loss_le (S : Finset V) {c : ℝ} (hc : 0 ≤ c) (h : InducedBound G c) :
    (G.edgeFinset.card : ℝ) ≤ (onSet G Sᶜ).edgeFinset.card + 8*c*Fintype.card V*Real.sqrt S.card := by
  have hm := (Nat.cast_le (α := ℝ)).mpr (card_edges_le_onSet_compl_add G S)
  push_cast only [Nat.cast_add] at hm
  exact hm.trans (add_le_add le_rfl (degree_mass_le G S hc h))

/-- Quantitative high-degree trim. The explicit loss constant is `8*c*sqrt(2*c)`;
`K` may be any positive real, and the estimate holds at every order. -/
theorem trim_loss_le {c K : ℝ} (hc : 0 ≤ c) (hK : 0 < K) (h : InducedBound G c) :
    (G.edgeFinset.card : ℝ) ≤ (trimmed G (K * Real.sqrt (Fintype.card V))).edgeFinset.card +
      (8*c*Real.sqrt (2*c) / Real.sqrt K) * scale32 (Fintype.card V) := by
  let n := Fintype.card V
  let S := highSet G (K * Real.sqrt n)
  have hS : (S.card : ℝ) * K ≤ 2*c*n := by
    by_cases hn : n = 0
    · have hs0 := S.card_le_univ; change S.card ≤ n at hs0; simp [hn] at hs0; simp [hs0,hn]
    · apply (mul_le_mul_iff_left₀ (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)))).mp
      calc
        _ = (S.card : ℝ) * (K * Real.sqrt n) := by ring
        _ ≤ 2*G.edgeFinset.card := highSet_card_mul_le G _
        _ ≤ 2 * (c * scale32 n) := by gcongr 2 * ?_; exact h.edges_le G
        _ = _ := by unfold scale32; ring
  have hsqrt := Real.sqrt_le_sqrt hS
  rw [Real.sqrt_mul (Nat.cast_nonneg S.card), Real.sqrt_mul (by positivity : 0 ≤ 2*c)] at hsqrt
  have hs : Real.sqrt S.card ≤ Real.sqrt (2*c) * Real.sqrt n / Real.sqrt K :=
    (le_div_iff₀ (Real.sqrt_pos_of_pos hK)).mpr hsqrt
  apply (deletion_loss_le G S hc h).trans
  apply add_le_add le_rfl
  calc
    _ ≤ 8*c*n * (Real.sqrt (2*c) * Real.sqrt n / Real.sqrt K) := by gcongr
    _ = _ := by dsimp [scale32,n]; ring

/-- Three-halves extremal bounds give the quantitative, order-preserving trim for
all `F`-free hosts. `F` need not be connected, bipartite, or free of isolates. -/
theorem trim_loss_of_extremalNumber (F : SimpleGraph W) {c K : ℝ} (hc : 0 ≤ c) (hK : 0 < K)
    (h : ∀ n : ℕ, (extremalNumber n F : ℝ) ≤ c * (n : ℝ)^(3/2 : ℝ)) (hf : F.Free G) :
    (G.edgeFinset.card : ℝ) ≤ (trimmed G (K * Real.sqrt (Fintype.card V))).edgeFinset.card +
      (8*c*Real.sqrt (2*c) / Real.sqrt K) * (Fintype.card V : ℝ)^(3/2 : ℝ) := by
  rw [← scale32_eq_rpow]; apply trim_loss_le G hc hK
  exact inducedBound_of_extremalNumber G F hf fun n _ => (scale32_eq_rpow n).symm ▸ h n

end NonFano
