import Submission.NonFano.Trim

/-! # Uniform degree caps and sampling at unbounded orders

These wrappers allow an asymptotic input bound (rather than a bound at every
order), and preserve the very same host orders when extracting capped graphs.
-/

namespace NonFano
open SimpleGraph Finset Asymptotics Filter
universe u
variable {W : Type*} (F : SimpleGraph W)

/-- Absorb a finite initial segment of an extremal profile into the `O` constant.
In particular the conclusion includes `n=0`, where the scale vanishes. -/
theorem all_size_bound_of_isBigO
    (hO : (fun n : ℕ => (extremalNumber n F : ℝ)) =O[atTop] (fun n => (n : ℝ)^(3/2 : ℝ))) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, (extremalNumber n F : ℝ) ≤ c * (n : ℝ)^(3/2 : ℝ) := by
  obtain ⟨c,hc,h⟩ := hO.exists_pos
  obtain ⟨N,hN⟩ := eventually_atTop.mp h.bound
  let f := fun n : ℕ => (extremalNumber n F : ℝ) / scale32 n
  let C := c + ∑ k ∈ range N, f k
  have hf (k : ℕ) : 0 ≤ f k := div_nonneg (by positivity) (scale32_nonneg _)
  have hcC : c ≤ C := le_add_of_nonneg_right (sum_nonneg fun k _ => hf k)
  refine ⟨C,hc.trans_le hcC,?_⟩; intro n
  by_cases hn : N ≤ n
  · have hnorm := hN n hn
    simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (extremalNumber n F)),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hnorm
    exact hnorm.trans (mul_le_mul_of_nonneg_right hcC (by positivity))
  rw [← scale32_eq_rpow]
  rcases n with _ | n
  · have h0 : extremalNumber 0 F ≤ 0 := by
      rw [← Fintype.card_fin 0, extremalNumber_le_iff]; intro G _ _
      simpa using (card_edgeFinset_le_card_choose_two (G := G))
    simp [Nat.eq_zero_of_le_zero h0]
  · have hsingle : f (n+1) ≤ ∑ k ∈ range N, f k :=
      single_le_sum (fun i _ => hf i) (mem_range.mpr (lt_of_not_ge hn))
    have hall : f (n+1) ≤ C := hsingle.trans (le_add_of_nonneg_left hc.le)
    exact (div_le_iff₀ (scale32_pos (Nat.succ_pos n))).mp hall

/-- Starting with genuine asymptotic big-O for a forbidden graph, one coefficient
works at all cutoffs and all orders. The loss is `A*n^(3/2)/sqrt K`. -/
theorem trim_loss_of_isBigO
    (hO : (fun n : ℕ => (extremalNumber n F : ℝ)) =O[atTop] (fun n => (n : ℝ)^(3/2 : ℝ))) :
    ∃ A : ℝ, 0 < A ∧ ∀ K : ℝ, 0 < K → ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], F.Free G →
      (G.edgeFinset.card : ℝ) ≤ (trimmed G (K * Real.sqrt (Fintype.card V))).edgeFinset.card +
        (A / Real.sqrt K) * (Fintype.card V : ℝ)^(3/2 : ℝ) := by
  obtain ⟨c,hc,h⟩ := all_size_bound_of_isBigO F hO
  exact ⟨8*c*Real.sqrt (2*c),by positivity,fun _ hK _ _ _ G _ hf =>
    trim_loss_of_extremalNumber G F hc.le hK h hf⟩

/-- Choose the maximum-degree multiplier once, before seeing the host or its order. -/
theorem exists_uniform_cap (hO : (fun n : ℕ => (extremalNumber n F : ℝ)) =O[atTop]
      (fun n => (n : ℝ)^(3/2 : ℝ))) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], F.Free G →
      (G.edgeFinset.card : ℝ) ≤ (trimmed G (K * Real.sqrt (Fintype.card V))).edgeFinset.card +
        ε * (Fintype.card V : ℝ)^(3/2 : ℝ) := by
  obtain ⟨A,hA,h⟩ := trim_loss_of_isBigO.{u} F hO
  refine ⟨(A/ε)^2,by positivity,?_⟩
  intro V _ _ G _ hf
  have h' := h ((A/ε)^2) (by positivity) G hf
  rwa [Real.sqrt_sq (by positivity : 0 ≤ A/ε), div_div_eq_mul_div, mul_div_cancel_left₀ _ hA.ne'] at h'

/-- On an unbounded set of orders where the extremal profile beats `p`, one fixed
cap yields `F`-free witnesses above `p-ε` on those orders. Uses the exact finite
sampler, so there is no shrinking of the orders along the resulting sequence. -/
theorem exists_capped_at_unbounded_orders (hO : (fun n : ℕ => (extremalNumber n F : ℝ)) =O[atTop]
      (fun n => (n : ℝ)^(3/2 : ℝ))) {p ε : ℝ} (hp : 0 ≤ p) (hε : 0 < ε)
    (hu : ∀ N : ℕ, ∃ n ≥ N, p * (n : ℝ)^(3/2 : ℝ) < (extremalNumber n F : ℝ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, ∃ n ≥ N, ∃ H : SimpleGraph (Fin n), ∃ _ : DecidableRel H.Adj,
      F.Free H ∧ (H.maxDegree : ℝ) ≤ K * Real.sqrt n ∧
      (p-ε) * (n : ℝ)^(3/2 : ℝ) < H.edgeFinset.card := by
  obtain ⟨K,hK,hcap⟩ := exists_uniform_cap.{0} F hO hε
  refine ⟨K,hK,?_⟩; intro N
  obtain ⟨n,hn,h⟩ := hu N
  have h' : p * (n : ℝ)^(3/2 : ℝ) < (extremalNumber (Fintype.card (Fin n)) F : ℝ) := by simpa using h
  obtain ⟨G,i,hf,he⟩ := (lt_extremalNumber_iff_of_nonneg F (by positivity)).mp h'
  let H := trimmed G (K * Real.sqrt n)
  refine ⟨n,hn,H,inferInstance,free_trimmed G F hf _,trimmed_maxDegree_le G (by positivity),?_⟩
  have hm := hcap G hf
  let e := fun q : ℕ => ((trimmed G (K*Real.sqrt q)).edgeFinset.card : ℝ)
  change _ ≤ e (Fintype.card (Fin n)) + _ at hm
  simp only [Fintype.card_fin] at hm
  dsimp only [e] at hm
  dsimp [H]; linarith

end NonFano
