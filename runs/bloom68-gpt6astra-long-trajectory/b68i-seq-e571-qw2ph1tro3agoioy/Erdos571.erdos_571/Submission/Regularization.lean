import Submission.RegularizationExtraction
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic

/-!
# The almost-regular upper-bound wrapper

For each fixed `0 < β < 1`, it suffices to bound the minimum degree of
`K(β)`-almost-regular `H`-free hosts by `C m^β` to deduce
`extremalNumber n H = O(n^(1+β))`. The minimum-degree hypothesis may hold only
for sufficiently large `m`. The constant `K(β)` is independent of `H`, `C`, and
the threshold.

The complete regularization proof is in `RegularizationBasic` and
`RegularizationExtraction`, not assumed as a source lemma. Its order-growth
bound is `m > (C/4) N^(β/2)`. The constants are deliberately looser than the
Jiang–Seiver statement quoted in arXiv:1908.02385, lines 159–165. The proof in
Conlon–Janzer–Lee, arXiv:1903.10631, §2 (corpus lines 244–266), was checked;
our finite-maximization proof avoids its suppressed floor and ceiling signs.

`BalancedMinDegreeBound` is stated on `Fin m` for convenience. The lemma
`BalancedMinDegreeBound.on_fintype` proves that this includes **every** finite
host, on any vertex labels. Freeness is ordinary subgraph freeness. No
assumption about isolated vertices of `H` is used: no isolate padding occurs.

## Main results

* `exists_almost_regular_induced`: quantitative regularization (imported).
* `extremalNumber_le_of_minDegreeBound`: all-orders bound with constant `4 C`.
* `extremalNumber_isBigO_of_eventual_minDegreeBound`: eventual hypothesis.
* `almost_regular_upper_wrapper`: the requested `∃ K ≥ 1` theorem.
-/

open Filter SimpleGraph Asymptotics

namespace Erdos571.Regularization

universe u

variable {U V W : Type*}

/-- Minimum-degree upper bounds on all almost-regular `H`-free hosts of order `m`.
The decidability instance is universally quantified, not fixed by the predicate. -/
def BalancedMinDegreeBound (H : SimpleGraph U) (K C β : ℝ) (m : ℕ) : Prop :=
  ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj], H.Free G → G.IsBalanced K →
    (G.minDegree : ℝ) ≤ C * (m : ℝ) ^ β

/-- Almost-regularity is invariant under host-graph isomorphisms. -/
lemma isBalanced_congr [Fintype V] [Fintype W] {G : SimpleGraph V}
    {G' : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (e : G ≃g G') (K : ℝ) : G.IsBalanced K ↔ G'.IsBalanced K := by
  simp only [SimpleGraph.IsBalanced, e.maxDegree_eq, e.minDegree_eq]

/-- A minimum-degree bound stated using `Fin` applies to arbitrary finite vertex
labels. Both degree extrema and `H`-freeness are transported by isomorphism. -/
theorem BalancedMinDegreeBound.on_fintype {H : SimpleGraph U} {K C β : ℝ}
    [Fintype V] (h : BalancedMinDegreeBound H K C β (Fintype.card V))
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : H.Free G) (hbal : G.IsBalanced K) :
    (G.minDegree : ℝ) ≤ C * (Fintype.card V : ℝ) ^ β := by
  classical
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.map (Fintype.equivFin V)
  let e : G ≃g G' := SimpleGraph.Iso.map (Fintype.equivFin V) G
  have hfree' : H.Free G' := (SimpleGraph.free_congr_right e).mp hfree
  have hbal' : G'.IsBalanced K := (isBalanced_congr e K).mp hbal
  have hb := h G' hfree' hbal'
  rwa [← e.minDegree_eq] at hb

/-- Passing to an induced subgraph preserves ordinary `H`-freeness, including
when `H` has isolated vertices. -/
lemma free_induce {H : SimpleGraph U} {G : SimpleGraph V} (hfree : H.Free G)
    (s : Set V) : H.Free (G.induce s) := by
  intro hcopy
  exact hfree (hcopy.trans ⟨SimpleGraph.Copy.induce G s⟩)

/-- The explicit regularized-order lower bound tends to infinity. -/
theorem regularized_order_tendsto_atTop {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ c / 4 * (n : ℝ) ^ (β / 2)) atTop atTop := by
  exact Filter.Tendsto.const_mul_atTop (by positivity)
    ((tendsto_rpow_atTop (by positivity : 0 < β / 2)).comp tendsto_natCast_atTop_atTop)

/-- Quantitative dense-host contradiction, with the order threshold displayed.
The density coefficient need only exceed four times the minimum-degree
coefficient. -/
theorem card_edges_lt_of_minDegreeBound_at_large_orders
    (H : SimpleGraph U) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {β C c : ℝ} {M : ℕ} (hβ : 0 < β) (hβ1 : β < 1) (hc : 0 < c)
    (hCc : C < c / 4)
    (hbound : ∀ m, M ≤ m → BalancedMinDegreeBound H (regularizationConstant β) C β m)
    (hn : 0 < Fintype.card V)
    (hlarge : (M : ℝ) ≤ c / 4 * (Fintype.card V : ℝ) ^ (β / 2))
    (hfree : H.Free G) :
    (G.edgeFinset.card : ℝ) < c * (Fintype.card V : ℝ) ^ (1 + β) := by
  classical
  by_contra h
  obtain ⟨t, ht, hbal, hmin, horder, _⟩ := exists_almost_regular_induced G
    hβ hβ1 hc hn (le_of_not_gt h)
  have hM : M ≤ t.card := by exact_mod_cast hlarge.trans horder.le
  have hcard : Fintype.card (t : Set V) = t.card :=
    Fintype.card_ofFinset t (fun _ ↦ Iff.rfl)
  have hb : BalancedMinDegreeBound H (regularizationConstant β) C β
      (Fintype.card (t : Set V)) := by
    rw [hcard]
    exact hbound _ hM
  have hupper := hb.on_fintype (G.induce (t : Set V)) (free_induce hfree _) hbal
  rw [hcard] at hupper
  have htpos : (0 : ℝ) < t.card := by exact_mod_cast ht.card_pos
  have hstrict := mul_lt_mul_of_pos_right hCc (Real.rpow_pos_of_pos htpos β)
  exact (not_lt_of_ge (hmin.trans hupper)) hstrict

/-- When the minimum-degree bound holds at every order, the edge bound has
constant exactly `4 C`. Empty hosts are handled explicitly. -/
theorem card_edges_le_of_minDegreeBound (H : SimpleGraph U) [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {β C : ℝ}
    (hβ : 0 < β) (hβ1 : β < 1) (hC : 0 ≤ C)
    (hbound : ∀ m, BalancedMinDegreeBound H (regularizationConstant β) C β m)
    (hfree : H.Free G) :
    (G.edgeFinset.card : ℝ) ≤ 4 * C * (Fintype.card V : ℝ) ^ (1 + β) := by
  classical
  by_cases hn : 0 < Fintype.card V
  · by_contra h
    have hlt : 4 * C * (Fintype.card V : ℝ) ^ (1 + β) < (G.edgeFinset.card : ℝ) :=
      lt_of_not_ge h
    have hnpos : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
    have hp := Real.rpow_pos_of_pos hnpos (1 + β)
    let c : ℝ := (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) ^ (1 + β)
    have hc : 0 < c := div_pos (lt_of_le_of_lt (by positivity) hlt) hp
    have hCc : C < c / 4 := by
      have hfour : 4 * C < c := (lt_div_iff₀ hp).mpr hlt
      linarith
    have he := card_edges_lt_of_minDegreeBound_at_large_orders H G hβ hβ1 hc hCc
      (M := 0) (fun m _ ↦ hbound m) hn (by simp only [Nat.cast_zero]; positivity) hfree
    have heq : c * (Fintype.card V : ℝ) ^ (1 + β) = (G.edgeFinset.card : ℝ) :=
      div_mul_cancel₀ _ hp.ne'
    rw [heq] at he
    exact (lt_irrefl _) he
  · have hn0 := Nat.eq_zero_of_not_pos hn
    have he0 : G.edgeFinset.card = 0 := by
      have he := G.card_edgeFinset_le_card_choose_two
      simpa [hn0] using he
    simp [hn0, he0, Real.zero_rpow (by linarith : 1 + β ≠ 0)]

/-- The all-orders extremal upper bound, with no restriction on forbidden labels
or on isolated vertices. -/
theorem extremalNumber_le_of_minDegreeBound (H : SimpleGraph U) {β C : ℝ}
    (hβ : 0 < β) (hβ1 : β < 1) (hC : 0 ≤ C)
    (hbound : ∀ m, BalancedMinDegreeBound H (regularizationConstant β) C β m)
    (n : ℕ) : (extremalNumber n H : ℝ) ≤ 4 * C * (n : ℝ) ^ (1 + β) := by
  classical
  rw [← Fintype.card_fin n, SimpleGraph.extremalNumber_le_iff_of_nonneg H (by positivity)]
  intro G _ hfree
  exact card_edges_le_of_minDegreeBound H G hβ hβ1 hC hbound hfree

/-- An eventual minimum-degree bound implies an eventual extremal edge bound.
No sign restriction on `C` is necessary; the displayed output constant is positive. -/
theorem extremalNumber_eventually_le_of_eventual_minDegreeBound
    (H : SimpleGraph U) {β C : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hbound : ∀ᶠ m : ℕ in atTop,
      BalancedMinDegreeBound H (regularizationConstant β) C β m) :
    ∀ᶠ n : ℕ in atTop, (extremalNumber n H : ℝ) ≤
      (4 * (max C 0 + 1)) * (n : ℝ) ^ (1 + β) := by
  classical
  obtain ⟨M, hM⟩ := eventually_atTop.mp hbound
  let c : ℝ := 4 * (max C 0 + 1)
  have hc : 0 < c := by dsimp [c]; positivity
  have hCc : C < c / 4 := by
    dsimp [c]
    have h := le_max_left C 0
    linarith
  have hlarge := (regularized_order_tendsto_atTop hβ hc).eventually_ge_atTop (M : ℝ)
  filter_upwards [hlarge, eventually_ge_atTop (1 : ℕ)] with n hnlarge hn
  rw [← Fintype.card_fin n, SimpleGraph.extremalNumber_le_iff_of_nonneg H (by positivity)]
  intro G _ hfree
  exact (card_edges_lt_of_minDegreeBound_at_large_orders H G hβ hβ1 hc hCc hM
    (by simpa only [Fintype.card_fin] using (show 0 < n by omega))
    (by simpa using hnlarge) hfree).le

/-- **Eventual almost-regular upper-bound wrapper.** Only the fixed balance
constant `regularizationConstant β` is needed, not every balance constant. -/
theorem extremalNumber_isBigO_of_eventual_minDegreeBound
    (H : SimpleGraph U) {β C : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hbound : ∀ᶠ m : ℕ in atTop,
      BalancedMinDegreeBound H (regularizationConstant β) C β m) :
    IsBigO atTop (fun n : ℕ ↦ (extremalNumber n H : ℝ))
      (fun n : ℕ ↦ (n : ℝ) ^ (1 + β)) := by
  apply isBigO_iff'.mpr
  refine ⟨4 * (max C 0 + 1), by positivity, ?_⟩
  filter_upwards [extremalNumber_eventually_le_of_eventual_minDegreeBound H hβ hβ1 hbound]
    with n hn
  simpa only [Real.norm_eq_abs,
    abs_of_nonneg (show (0 : ℝ) ≤ extremalNumber n H from Nat.cast_nonneg _),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (1 + β))] using hn

/-- All-orders hypotheses are a special case of the eventual wrapper. -/
theorem extremalNumber_isBigO_of_minDegreeBound
    (H : SimpleGraph U) {β C : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hbound : ∀ m, BalancedMinDegreeBound H (regularizationConstant β) C β m) :
    IsBigO atTop (fun n : ℕ ↦ (extremalNumber n H : ℝ))
      (fun n : ℕ ↦ (n : ℝ) ^ (1 + β)) :=
  extremalNumber_isBigO_of_eventual_minDegreeBound H hβ hβ1 (Eventually.of_forall hbound)

/-- **The essential upper wrapper:** for every fixed `β ∈ (0,1)` there is one
`K ≥ 1`, uniform in the forbidden graph, degree constant, and eventual threshold,
for which almost-regular minimum-degree bounds imply the desired extremal `O`
bound. Forbidden vertex types and finite host labels are unrestricted. -/
theorem almost_regular_upper_wrapper (β : ℝ) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (U : Type u) (H : SimpleGraph U) (C : ℝ),
      (∀ᶠ m : ℕ in atTop, BalancedMinDegreeBound H K C β m) →
      IsBigO atTop (fun n : ℕ ↦ (extremalNumber n H : ℝ))
        (fun n : ℕ ↦ (n : ℝ) ^ (1 + β)) := by
  refine ⟨regularizationConstant β, regularizationConstant_ge_one hβ, ?_⟩
  intro U H C hbound
  exact extremalNumber_isBigO_of_eventual_minDegreeBound H hβ hβ1 hbound

end Erdos571.Regularization
