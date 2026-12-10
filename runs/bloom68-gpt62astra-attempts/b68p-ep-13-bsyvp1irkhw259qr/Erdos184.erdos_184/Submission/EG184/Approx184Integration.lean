import Submission.EG184.Approx184Glue

/-! # CFS approximate packing (arXiv:1310.0632, §3)

`approx_of_split_and_reservoir` is the deterministic integration theorem. Its
inputs are the two technical lemmas, with all quantifiers and budgets explicit.
The same proof supports other cut-loss exponents `d ≥ 17/9`.
-/
open SimpleGraph Filter
open scoped Classical

namespace EG184Work.CFS
universe u

/-- One orientation per crossing edge (the first end belongs to `X`). -/
def CutExpansion {V : Type*} [Fintype V] (J : SimpleGraph V) (s : ℝ) : Prop :=
  ∀ X : Finset V, s * (min X.card Xᶜ.card : ℕ) ≤ (Rel.interedges J.Adj X Xᶜ).card

/-- The cut-splitting interface. Expansion is measured using the **local**
order of each induced block; the deleted boundary is measured on ambient labels. -/
def CutSplit (c d : ℝ) : Prop :=
  ∃ A : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
    ∃ (k : ℕ) (S : Fin k → Finset V), (Pairwise fun i j ↦ Disjoint (S i) (S j)) ∧
      ∑ i, (S i).card ≤ Fintype.card V ∧
      ((G \ blockUnion G S).edgeFinset.card : ℝ) ≤ A * (Fintype.card V : ℝ)^d ∧
      ∀ i, CutExpansion (G.induce (S i : Set V)) (c * ((S i).card : ℝ)^(8/9:ℝ))

/-- The sampled-reservoir input. The large-order qualification is intentional:
small graphs are handled without any assumption on their expansion or routes.
`ReturnOracle` here asks only for eight forbidden vertices (rather than the
paper's `2√n`); the internal-edge budget is the one in the paper. -/
def SampledReservoir (c : ℝ) : Prop :=
  ∃ M N : ℕ, ∀ {V : Type u} [Fintype V] (J : SimpleGraph V),
    let n := Fintype.card V
    N ≤ n → CutExpansion J (c * (n:ℝ)^(8/9:ℝ)) →
    ∃ U : Finset V, (U.card : ℝ) ≤ M * (n:ℝ)^(8/9:ℝ) ∧
      ReturnOracle J U (M * (n:ℝ)^(2/9:ℝ)) ((n:ℝ)^(4/3:ℝ) / 2)

/-- A uniform natural constant and an actual spanning remainder. In particular
it is the *complement of the remainder*, not the original graph, whose cost is
claimed to be linear. -/
def Approx (d : ℝ) : Prop :=
  ∃ C : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), ∃ R ≤ G,
    (R.edgeFinset.card : ℝ) ≤ C * (Fintype.card V : ℝ)^d ∧ cost (G \ R) ≤ C * Fintype.card V

/-- The gap between `1+2/9` and `4/3` absorbs the loose constants in both
Lovász's path partition and the return-length estimate. -/
private theorem eventually_budget (M : ℕ) : ∃ N : ℕ, ∀ n ≥ N,
    2 * (n : ℝ) * (M * (n:ℝ)^(2/9:ℝ)) ≤ (n:ℝ)^(4/3:ℝ) / 2 := by
  have hh := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/9)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (4 * (M : ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hh
  refine ⟨N, fun n hn ↦ ?_⟩
  have h : 4 * (M : ℝ) ≤ (n:ℝ)^(1/9:ℝ) := hN n hn
  have h' := mul_le_mul_of_nonneg_right h (show 0 ≤ (n:ℝ)^(11/9:ℝ) by positivity)
  rw [← Real.rpow_add' (by positivity) (by norm_num : (1/9:ℝ) + 11/9 ≠ 0),
    show (1/9:ℝ) + 11/9 = 4/3 by norm_num,
    Real.rpow_of_add_eq (by positivity : 0 ≤ (n:ℝ)) (by norm_num : (11/9:ℝ) ≠ 0)
      (by norm_num : (2/9:ℝ) + 1 = 11/9), Real.rpow_one] at h'
  linarith

private theorem budget_all_orders {c : ℝ} (h : SampledReservoir.{u} c) :
    ∃ D : ℕ, ∀ {V : Type u} [Fintype V] (J : SimpleGraph V),
    let n := Fintype.card V
    CutExpansion J (c * (n:ℝ)^(8/9:ℝ)) → ∃ R ≤ J,
      (R.edgeFinset.card : ℝ) ≤ D * ((n:ℝ)^(8/9:ℝ) * n) ∧ cost (J \ R) ≤ 2*n := by
  obtain ⟨M, N, h⟩ := h
  obtain ⟨N', hN'⟩ := eventually_budget M
  let D := M + N + N'
  refine ⟨D, fun {V} inst J hJ ↦ ?_⟩
  let n := Fintype.card V
  by_cases hbig : N ≤ n ∧ N' ≤ n
  · obtain ⟨U, hU, hO⟩ := h J hbig.1 hJ
    obtain ⟨R, hR, hcard, hcost⟩ := local_cost_of_oracle hO (by positivity) (hN' n hbig.2)
    refine ⟨R, hR, ?_, hcost⟩
    change (R.edgeFinset.card : ℝ) ≤ D * ((n:ℝ)^(8/9:ℝ) * n)
    have hb : (R.edgeFinset.card : ℝ) ≤ U.card * (n:ℝ) := by exact_mod_cast hcard
    calc
      _ ≤ (M * (n:ℝ)^(8/9:ℝ)) * n := hb.trans (mul_le_mul_of_nonneg_right hU (by positivity))
      _ ≤ _ := by rw [mul_assoc]; gcongr; exact_mod_cast (by dsimp [D]; omega : M ≤ D)
  · refine ⟨J, le_rfl, ?_, ?_⟩
    · change (J.edgeFinset.card : ℝ) ≤ D * ((n:ℝ)^(8/9:ℝ) * n)
      have hb : J.edgeFinset.card ≤ n^2 := card_edgeFinset_le_card_choose_two.trans (Nat.choose_le_pow ..)
      have hsmall : n ≤ D := by dsimp [D]; omega
      by_cases hn : n = 0
      · rw [hn] at hb ⊢; simp_all
      have h1 : (1:ℝ) ≤ (n:ℝ)^(8/9:ℝ) := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
      calc
        _ ≤ (n:ℝ) * n := by exact_mod_cast (by simpa [pow_two] using hb : J.edgeFinset.card ≤ n*n)
        _ ≤ D * (1 * (n:ℝ)) := by simp only [one_mul]; gcongr
        _ ≤ _ := by gcongr
    · rw [sdiff_self]
      have hz : cost (⊥ : SimpleGraph V) = 0 := Nat.eq_zero_of_le_zero (by simpa using cost_le_card_edgeFinset (⊥ : SimpleGraph V))
      simp [hz]

/-- **Global approximate packing**, for an arbitrary supplied cut-loss exponent.
The residual budget is the sum of the cut loss and the local `O(n^(17/9))`
loss; the path count is additive in the block orders, even for tiny blocks. -/
theorem approx_two_of_inputs {c d : ℝ} (hd : 17/9 ≤ d) (hs : CutSplit.{u} c d)
    (hr : SampledReservoir.{u} c) : ∃ C : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
    ∃ R ≤ G, (R.edgeFinset.card : ℝ) ≤ C * (Fintype.card V : ℝ)^d ∧
      cost (G \ R) ≤ 2 * Fintype.card V := by
  obtain ⟨A, split⟩ := hs
  obtain ⟨D, loc⟩ := budget_all_orders hr
  refine ⟨A+D, fun {V} inst G ↦ ?_⟩
  let n := Fintype.card V
  obtain ⟨k, S, hdS, hm, hboundary, hexp⟩ := split G
  have sizes (i : Fin k) : Fintype.card (S i : Set V) = (S i).card := Fintype.card_coe _
  have hlocal (i) := loc (G.induce (S i : Set V)) (by simpa only [sizes] using hexp i)
  simp only [sizes] at hlocal
  choose R _hRJ hRE hRC using hlocal
  obtain ⟨Z, hZ, hcount, hcost⟩ := glue_local_blocks S hdS R
  refine ⟨Z, hZ, ?_, ?_⟩
  · have hcount' : (Z.edgeFinset.card : ℝ) ≤ (G \ blockUnion G S).edgeFinset.card +
        ∑ i, ((R i).edgeFinset.card : ℝ) := by exact_mod_cast hcount
    have hmass := sum_rpow_masses (fun i ↦ (S i).card) hm (by norm_num : (0:ℝ) ≤ 8/9)
    have hpow : (n:ℝ)^(8/9:ℝ) * n ≤ (n:ℝ)^d := by
      rw [← Real.rpow_add_one' (by positivity) (by norm_num : (8/9:ℝ)+1 ≠ 0)]
      by_cases hn : n = 0
      · simp [hn, Real.zero_rpow (by linarith : d ≠ 0), Real.zero_rpow (by norm_num : (8/9:ℝ)+1 ≠ 0)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
    calc
      _ ≤ A * (n:ℝ)^d + ∑ i, D * (((S i).card : ℝ)^(8/9:ℝ) * (S i).card) :=
        hcount'.trans (add_le_add hboundary (Finset.sum_le_sum fun i _ ↦ hRE i))
      _ ≤ A * (n:ℝ)^d + D * (n:ℝ)^d := by
        rw [← Finset.mul_sum]; gcongr; exact hmass.trans hpow
      _ ≤ _ := by push_cast; dsimp [n]; nlinarith [Real.rpow_nonneg (Fintype.card V).cast_nonneg d]
  · calc
      _ ≤ ∑ i, 2 * (S i).card := hcost.trans (Finset.sum_le_sum fun i _ ↦ hRC i)
      _ ≤ 2 * n := by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ hm

/-- The one-constant formulation. -/
theorem approx_of_inputs {c d : ℝ} (hd : 17/9 ≤ d) (hs : CutSplit.{u} c d)
    (hr : SampledReservoir.{u} c) : Approx.{u} d := by
  obtain ⟨C, h⟩ := approx_two_of_inputs hd hs hr
  refine ⟨max C 2, fun {V} inst G ↦ ?_⟩
  obtain ⟨R,hR,he,hc⟩ := h G
  refine ⟨R,hR,he.trans ?_,hc.trans (Nat.mul_le_mul_right _ (le_max_right ..))⟩
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_left ..)) (by positivity)

/-- The exponent in the statement of the CFS approximate packing lemma. -/
theorem approx_of_split_and_reservoir {c : ℝ} (hs : CutSplit.{u} c (19/10))
    (hr : SampledReservoir.{u} c) : Approx.{u} (19/10) := approx_of_inputs (by norm_num) hs hr

end EG184Work.CFS
