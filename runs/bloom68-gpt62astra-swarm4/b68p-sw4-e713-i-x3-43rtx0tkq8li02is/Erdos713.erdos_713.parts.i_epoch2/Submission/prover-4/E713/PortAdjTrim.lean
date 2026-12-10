import Submission.E713.PortAdjThreshold

/-! # Asymptotically lossless trimming of adjacent pairs

For each fixed `k`, consider the codegree cutoff `⌈√n / (k+1)⌉₊`. Eventually
every row loses at most `√n / (k+1)` darts at that cutoff: the hypothesis
bounds its near-count by a constant while `√n` tends to infinity. Choosing the
greatest feasible `k ≤ n` makes `k` tend to infinity without any monotonicity
assumption on the graph family, the orders, or the near-count bounds.
-/

open Filter SimpleGraph Finset
open scoped Classical Topology

namespace E713.Port

/-- Bounded pointwise search implements the diagonal argument even on a
general filter: for each fixed `k`, both `k ≤ n i` and `P i k` hold eventually. -/
private theorem adjTrim_slowChoice {I : Type*} {l : Filter I} {n : I → ℕ}
    (hn : Tendsto n l atTop) {P : I → ℕ → Prop} (hP : ∀ k, ∀ᶠ i in l, P i k) :
    ∃ q : I → ℕ, Tendsto q l atTop ∧ ∀ᶠ i in l, P i (q i) := by
  classical
  let q (i : I) := Nat.findGreatest (P i) (n i)
  refine ⟨q, tendsto_atTop.2 (fun k => ?_), ?_⟩
  · filter_upwards [hn.eventually_ge_atTop k, hP k] with i hn' hP'
    exact Nat.le_findGreatest hn' hP'
  · filter_upwards [hP 0] with i h₀
    exact Nat.findGreatest_spec (Nat.zero_le _) h₀

/-- If at each fixed positive threshold all near-counts are uniformly bounded
eventually, one can delete `o(n√n)` darts to obtain uniformly `o(√n)`
codegree on edges. All graphs are on the original vertex sets. -/
theorem exists_adjTrim {I : Type*} {l : Filter I} {n : I → ℕ}
    (G : ∀ i, SimpleGraph (Fin (n i))) (hn : Tendsto n l atTop)
    (hnear : ∀ η : ℝ, 0 < η → ∃ B : ℕ, ∀ᶠ i in l, ∀ a,
      (nearF (G i) a ⌈η * Real.sqrt (n i)⌉₊).card ≤ B) :
    ∃ H : ∀ i, SimpleGraph (Fin (n i)), (∀ i, H i ≤ G i) ∧
      Tendsto (fun i => ((Darts (G i) : ℝ) - Darts (H i)) / (n i * Real.sqrt (n i))) l (𝓝 0) ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ i in l, ∀ a b, (H i).Adj a b → C (H i) a b < ⌈η * Real.sqrt (n i)⌉₊ := by
  let t (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  let T (i : I) (k : ℕ) := ⌈t k * Real.sqrt (n i)⌉₊
  let P (i : I) (k : ℕ) := ∀ a, ((nearF (G i) a (T i k)).card : ℝ) ≤ t k * Real.sqrt (n i)
  have hs : Tendsto (fun i => Real.sqrt (n i)) l atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  have hP (k : ℕ) : ∀ᶠ i in l, P i k := by
    have ht : 0 < t k := by dsimp [t]; positivity
    obtain ⟨B, hB⟩ := hnear (t k) ht
    have hscale : Tendsto (fun i => t k * Real.sqrt (n i)) l atTop := hs.const_mul_atTop ht
    filter_upwards [hB, hscale.eventually_ge_atTop (B : ℝ)] with i hi hB'
    intro a
    exact (Nat.cast_le.mpr (hi a)).trans hB'
  obtain ⟨q, hq, hPq⟩ := adjTrim_slowChoice hn hP
  have htq : Tendsto (fun i => t (q i)) l (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hq
  let H (i : I) := adjTrimAt (G i) (T i (q i))
  have hsub (i : I) : H i ≤ G i := adjTrimAt_le ..
  refine ⟨H, hsub, ?_, ?_⟩
  · apply squeeze_zero' _ _ htq
    · apply Eventually.of_forall
      intro i
      apply div_nonneg (sub_nonneg.mpr _) (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
      exact_mod_cast adjTrim_darts_le (hsub i)
    · filter_upwards [hPq, hn.eventually_gt_atTop 0] with i hi hni
      have hnpos : 0 < (n i : ℝ) := by exact_mod_cast hni
      apply (div_le_iff₀ (mul_pos hnpos (Real.sqrt_pos_of_pos hnpos))).2
      calc
        _ ≤ (n i : ℝ) * (t (q i) * Real.sqrt (n i)) := by
          simpa only [Fintype.card_fin] using adjTrimAt_darts_loss_le (G i) (T i (q i)) (hB := hi)
        _ = _ := by ring
  · intro η hη
    filter_upwards [htq.eventually_lt_const hη] with i hi
    intro a b hab
    exact (adjTrimAt_edge_lt (G := G i) (T := T i (q i)) (K := H i) le_rfl hab).trans_le
      (Nat.ceil_le_ceil (mul_le_mul_of_nonneg_right hi.le (Real.sqrt_nonneg _)))

section Subgraph

variable {I : Type*} {l : Filter I} {n : I → ℕ} {H K : ∀ i, SimpleGraph (Fin (n i))}

/-- The edge threshold can be used directly after a further subgraph operation,
such as peeling vertices of low positive degree. -/
theorem adjTrim_edge_lt_of_le (hsub : ∀ᶠ i in l, K i ≤ H i)
    (hedge : ∀ η : ℝ, 0 < η → ∀ᶠ i in l, ∀ a b, (H i).Adj a b → C (H i) a b < ⌈η * Real.sqrt (n i)⌉₊) :
    ∀ η : ℝ, 0 < η → ∀ᶠ i in l, ∀ a b, (K i).Adj a b → C (K i) a b < ⌈η * Real.sqrt (n i)⌉₊ := by
  intro η hη
  filter_upwards [hsub, hedge η hη] with i hs hi
  intro a b hab
  exact (adjTrim_C_le hs a b).trans_lt (hi a b (hs hab))

/-- Real strict-threshold form of `adjTrim_edge_lt_of_le`. -/
theorem adjTrim_edge_lt_real_of_le (hsub : ∀ᶠ i in l, K i ≤ H i)
    (hedge : ∀ η : ℝ, 0 < η → ∀ᶠ i in l, ∀ a b, (H i).Adj a b → C (H i) a b < ⌈η * Real.sqrt (n i)⌉₊) :
    ∀ η : ℝ, 0 < η → ∀ᶠ i in l, ∀ a b, (K i).Adj a b → (C (K i) a b : ℝ) < η * Real.sqrt (n i) :=
  fun η hη => (adjTrim_edge_lt_of_le hsub hedge η hη).mono fun _ hi a b hab => Nat.lt_ceil.mp (hi a b hab)

/-- Near-count hypotheses also survive edge deletion, with unchanged bounds. -/
theorem adjTrim_near_of_le (hsub : ∀ᶠ i in l, K i ≤ H i)
    (hnear : ∀ η : ℝ, 0 < η → ∃ B : ℕ, ∀ᶠ i in l, ∀ a,
      (nearF (H i) a ⌈η * Real.sqrt (n i)⌉₊).card ≤ B) :
    ∀ η : ℝ, 0 < η → ∃ B : ℕ, ∀ᶠ i in l, ∀ a,
      (nearF (K i) a ⌈η * Real.sqrt (n i)⌉₊).card ≤ B := by
  intro η hη
  obtain ⟨B, hB⟩ := hnear η hη
  refine ⟨B, ?_⟩
  filter_upwards [hsub, hB] with i hs hi
  intro a
  exact (card_le_card (adjTrim_near_subset hs a _)).trans (hi a)

end Subgraph
end E713.Port
