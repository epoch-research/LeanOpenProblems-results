import Submission.Statements
import Submission.Cores
import Submission.Clusters
import Submission.Recurrence
import Submission.Greedy
import Submission.GeneralBounds
import Submission.GeneralCore

/-! # Linear cost by dense-core retirement

First reduce to a sparse quotient, retaining a credit for the vertices retired
from the tight core. Then split the quotient, with the original order (not the
quotient order) setting the thresholds. Both alternatives feed the same halving
recurrence.
-/

namespace EG
open Filter Finset GeneralAux

private abbrev DenseBound (M : ℝ) : Prop := ∀ (T : Vert) (J : Edges), On T J →
  CoreDegree J T ((T.card : ℝ) ^ (0.999 : ℝ)) → (cost J : ℝ) ≤ M * T.card

/-- Certificate before the common sparse splitting step. -/
private def HasQuotient (n : ℕ) (E : Edges) (C : ℝ) : Prop :=
  ∃ (k : ℝ) (W : Vert) (Q : Edges), 0 ≤ k ∧ On W Q ∧
    (W.card : ℝ) ≤ n - k + 2 * Recurrence.logError n ∧
    (Q.card : ℝ) ≤ (n : ℝ) ^ 2 / (Real.log n) ^ 12 ∧
    (cost E : ℝ) ≤ cost Q + C * (k + Recurrence.logError n)

private theorem logError_nonneg (n : ℕ) : 0 ≤ Recurrence.logError n :=
  div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

/-- If the initial core is small, finish it but do not retire any vertices:
the off-core edges still have their original support. -/
private theorem small_quotient {S K : Vert} {E : Edges} {C : ℝ} (hC : 0 ≤ C) (dense : DenseBound C)
    (hOn : On S E) (hKS : K ⊆ S) (hsmall : (K.card : ℝ) ≤ Recurrence.logError S.card)
    (hdeg : CoreDegree E K ((S.card : ℝ) ^ (0.999 : ℝ)))
    (hoff : ((E \ inside E K).card : ℝ) ≤ (S.card : ℝ) ^ 2 / (Real.log S.card) ^ 12) :
    HasQuotient S.card E C := by
  classical
  let J := inside E K
  let Q := E \ J
  have hJ : J ⊆ E := filter_subset ..
  have hpow : (K.card : ℝ) ^ (0.999 : ℝ) ≤ (S.card : ℝ) ^ (0.999 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_card hKS)) (by norm_num)
  have localCost := dense K J (on_inside hOn K) (by
    intro x hx; rw [nb_inside hx (Subset.refl K)]; exact hpow.trans (hdeg x hx))
  have join : cost E ≤ cost Q + cost J := by
    simpa only [union_empty, sdiff_empty] using reassemble hJ (empty_subset J)
  have total : (cost E : ℝ) ≤ cost Q + (cost J : ℝ) := by exact_mod_cast join
  refine ⟨0, S, Q, le_rfl, fun e he => hOn e (mem_sdiff.mp he).1, ?_, hoff, ?_⟩
  · linarith only [logError_nonneg S.card]
  · simpa only [zero_add] using total.trans (add_le_add le_rfl
      (localCost.trans (mul_le_mul_of_nonneg_left hsmall hC)))

/-- Retire `K` using the larger core `T` as a buffer. There is no charge for
an individual edge to a vertex outside `T`: the bulk lemma lifts the quotient
at a cost proportional only to `K.card`. -/
private theorem stable_quotient {S K T : Vert} {E : Edges} {M c : ℝ} (hM : 0 ≤ M)
    (dense : DenseBound M) (bulk : BulkLemma) (hn : LargeOrder S.card) (hOn : On S E)
    (p : StableCorePair S E S.card c K T) : HasQuotient S.card E (10 + M * (100 : ℝ)^8) := by
  classical
  let N : ℝ := S.card
  let J := inside E T
  let F := E \ J
  let H := coreExceptional S E K T (N * c ^ 30)
  have hKS := p.nested.trans p.subset
  have hk : 0 < (K.card : ℝ) := (div_pos hn.pos (pow_pos (by linarith only [hn.log_ge]) 2)).trans p.large
  have tiny := hn.tiny p.le_initial
  have hc1 : c ≤ 1 := by linarith only [tiny]
  have upper (j : ℕ) (hj : j ≠ 0) : c ^ j ≤ 1 / (Real.log N) ^ 12 :=
    (pow_le_of_le_one p.pos.le hc1 hj).trans p.le_initial
  obtain ⟨P, hpair, hcover, parts, portals⟩ :=
    tight_parts p.nested (Nat.cast_le.mpr (card_le_card hKS)) hk p.pos p.first_degree
  have sub (A : Vert) (hA : A ∈ P) : A ⊆ K := hcover ▸ subset_biUnion_of_mem id hA
  have mass : (∑ A ∈ P, A.card) = K.card := (card_biUnion hpair).symm.trans (congrArg card hcover)
  have onF : On S F := fun e he => hOn e (mem_sdiff.mp he).1
  obtain ⟨W, Q, U, onQ, hQedges, hW, used, usedDegree, fee⟩ :=
    bulk S H P F J ⌊N * c ^ 30⌋₊ ⌊N * c ^ 10⌋₊ (c / 8) onF hpair (by
      intro A hA
      have hAS := (sub A hA).trans hKS
      refine ⟨hAS, retirement_budget hn.pos.le p.pos tiny (hn.degree_ge.trans p.threshold_floor)
        (parts A hA).1 (Nat.cast_le.mpr (card_le_card hAS)) p.exceptional, (parts A hA).2,
        (sdiff_disjoint : Disjoint F J).mono_right (filter_subset ..), ?_⟩
      intro x hx
      exact low_off_degree p.nested (mem_sdiff.mpr ⟨sub A hA (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩))
  -- Quotient order: subtract the tight core, adding back just exceptions and portals.
  have hHK : H ⊆ K := filter_subset ..
  have ord : (W.card : ℝ) + K.card ≤ N + H.card + P.card := by
    dsimp only [N]
    exact_mod_cast quotient_order hHK hcover hW
  have exceptions : (H.card : ℝ) ≤ Recurrence.logError S.card := calc
    _ ≤ N * c ^ 70 := p.exceptional
    _ ≤ N * (1 / (Real.log N) ^ 12) := mul_le_mul_of_nonneg_left (upper 70 (by decide)) hn.pos.le
    _ = N / (Real.log N) ^ 12 := by ring
    _ ≤ _ := hn.log_error (by decide)
  have portalFee := portals.trans (hn.portals p.pos hc1 p.threshold_floor)
  refine ⟨(K.card : ℝ), W, Q, Nat.cast_nonneg _, onQ, ?_, ?_, ?_⟩
  · change (W.card : ℝ) ≤ N - K.card + 2 * Recurrence.logError S.card
    linarith only [ord, exceptions, portalFee]
  · calc
      (Q.card : ℝ) ≤ F.card := Nat.cast_le.mpr hQedges
      _ ≤ N ^ 2 * c ^ 100 := p.off_edges
      _ ≤ N ^ 2 * (1 / (Real.log N) ^ 12) := mul_le_mul_of_nonneg_left (upper 100 (by decide)) (sq_nonneg N)
      _ = _ := by change N ^ 2 * (1 / (Real.log N) ^ 12) = N ^ 2 / (Real.log N) ^ 12; ring
  -- Finish the unused buffer. The degree bound alone is not enough: use the
  -- support conclusion of the bulk lemma to protect every vertex of `T \ K`.
  · have hUK : U ⊆ inside J K := used.trans (biUnion_subset.mpr (by
      intro A hA e he
      exact mem_filter.mpr ⟨(mem_filter.mp he).1,
        fun v hv => sub A hA (mem_sdiff.mp ((mem_filter.mp he).2 v hv)).1⟩))
    have losses (x : ℕ) : ((nb U T x).card : ℝ) ≤ 3 * (c / 8) * N / 10 := by
      simpa only [max_eq_left (by linarith only [p.pos] : 0 ≤ c / 8)] using usedDegree T x
    have weak : c ^ 100 ≤ c / 2 := calc
      _ ≤ c ^ 2 := pow_le_pow_of_le_one p.pos.le hc1 (by decide)
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left (show c ≤ 1 / 2 by linarith only [tiny]) p.pos.le]
    have gap : N * c ^ 100 + 3 * (c / 8) * N / 10 ≤ N * c := by
      linarith only [mul_le_mul_of_nonneg_left weak hn.pos.le, mul_nonneg hn.pos.le p.pos.le]
    have restDeg : CoreDegree (J \ U) T (N * c ^ 100) := buffer_degree p.nested p.first_degree
      p.second_degree (fun e he => (mem_filter.mp (hUK he)).2) losses gap
    have hpow : (T.card : ℝ) ^ (0.999 : ℝ) ≤ N ^ (0.999 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_card p.subset)) (by norm_num)
    have rest := dense T (J \ U) (fun e he => on_inside hOn T e (mem_sdiff.mp he).1)
      (fun x hx => (hpow.trans p.threshold_floor).trans (restDeg x hx))
    have growth : (T.card : ℝ) ≤ (100 : ℝ)^8 * K.card := by exact_mod_cast p.growth
    have denseFee := rest.trans (mul_le_mul_of_nonneg_left growth hM)
    rw [mass] at fee
    have liftFee : (cost (F ∪ U) : ℝ) ≤ cost Q + 10 * (K.card : ℝ) := by exact_mod_cast fee
    have total : (cost E : ℝ) ≤ cost (F ∪ U) + (cost (J \ U) : ℝ) := by
      exact_mod_cast reassemble (show J ⊆ E from filter_subset ..) (hUK.trans (filter_subset ..))
    have paid : (cost E : ℝ) ≤ cost Q + (10 + M * (100 : ℝ)^8) * K.card := by
      linarith only [total, liftFee, denseFee]
    exact paid.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (logError_nonneg S.card)) (by positivity)))

/-- Split either quotient at the original order scale. Its vertex overhead is
at most two log errors, and the splitting overhead is at most four more. -/
private theorem split_quotients {n : ℕ} {C : ℝ} (hn : LargeOrder n)
    (hsplit : SparseThresholds n (sparseT n) (sparseL n))
    (h : ∀ (S : Vert) (E : Edges), S.card = n → On S E → HasQuotient n E C) :
    CostReductionAt 6 (C + 1) n := by
  intro S E hs hOn
  obtain ⟨k, W, Q, hk, onQ, ord, edges, pay⟩ := h S E hs hOn
  have hW : W.card ≤ 2 * n := by
    exact_mod_cast (show (W.card : ℝ) ≤ 2 * (n : ℝ) by linarith only [ord, hk, hn.two_errors_le])
  obtain ⟨_, D, _, _, hD, _, mass, fee⟩ := sparse_split_with_fee hsplit onQ hW edges
  refine ⟨k, D, hk, fun X hX => ⟨(hD X hX).1, (hD X hX).2.2.2⟩, ?_, ?_⟩
  · rw [mul_div_assoc] at mass
    linarith only [mass, ord, hn.log_error (by decide : 2 ≤ 5)]
  · linarith only [pay, fee, hn.log_error (by decide : 2 ≤ 4), hk]

/-- A dense minimum-degree bound and the bulk lifting lemma imply a uniform
linear cost bound for all finite labelled graphs. -/
theorem general_of_tools (bulk : BulkLemma) (dense : DenseClaim) :
    ∃ C : ℝ, ∀ (S : Vert) (E : Edges), On S E → (cost E : ℝ) ≤ C * S.card := by
  obtain ⟨M₀, hd⟩ := dense
  let M := max M₀ 0
  let C := 10 + M * (100 : ℝ)^8
  have hM : 0 ≤ M := le_max_right ..
  have hMC : M ≤ C := by dsimp only [C]; linarith only [hM]
  have denseM : DenseBound M := fun T J hOn hdeg =>
    (hd T J hOn hdeg).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Nat.cast_nonneg _))
  apply cost_linear_of_reduction (A := 6) (B := C + 1)
  filter_upwards [eventually_largeOrder, eventually_sparse_thresholds, stable_core_thresholds]
    with n hn hsplit hcore
  apply split_quotients hn hsplit
  intro S E hs hOn
  subst n
  rcases hcore S E rfl hOn with small | ⟨c, K, T, p⟩
  · exact small_quotient (hM.trans hMC) (fun A J hA hdeg => (denseM A J hA hdeg).trans
      (mul_le_mul_of_nonneg_right hMC (Nat.cast_nonneg _))) hOn (kCore_subset ..) small.1 small.2.1 small.2.2
  · exact stable_quotient hM denseM bulk hn hOn p

end EG
