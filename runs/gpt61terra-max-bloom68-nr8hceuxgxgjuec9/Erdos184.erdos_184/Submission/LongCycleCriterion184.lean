import Submission.GreedyUpper184

/-!
# A conditional linear cycle-and-edge decomposition criterion

The main hypothesis in this file is hereditary: it must hold for every
edge-subgraph on the *same* vertex set, including the graphs left after cycles
are removed.  A gain function `g` and a natural constant `C` specify that a
graph with more than `k * n` edges contains a simple cycle of length at least
`k * g k / C` (expressed without division as an integer inequality).

We peel cycles in dyadic density phases.  The number of cycles in phase `i`
is bounded by `⌊2 * C * n / g (2^i)⌋`.  Thus a uniform bound on the partial
sums of `1 / g (2^i)` gives a linear decomposition bound.  Exact floor
accounting avoids any additive rounding charge.  We also record that there are
at most `n` phases, so a conventional one-per-phase rounding charge is linear.

The quadratic and the asymptotically weaker `k * (log₂(k)+1)^2` hypotheses
both satisfy the summability criterion, with the explicit bound `(4 * C + 1) * n`.  These are
conditional results, not a proof of Erdős Problem 184.  In fact the final
obstruction theorem shows that no positive summable gain can satisfy this
particular hypothesis uniformly on all complete graphs; a route to the full
conjecture would need an additional alternative or a different local charging
hypothesis.
-/

open SimpleGraph
open scoped BigOperators
set_option linter.style.openClassical false
open scoped Classical

namespace Erdos184.LongCycleCriterion

open GreedyUpper

universe u

/-- Hereditary scaled long-cycle property.  `H ≤ G` ranges over all spanning
edge-subgraphs of `G`, and `n` is the cardinality of the original vertex type.
No division or rounding is hidden in the cycle-length hypothesis. -/
def HereditaryCycleGain {V : Type u} [Fintype V] (G : SimpleGraph V)
    (C : ℕ) (gain : ℕ → ℕ) : Prop :=
  ∀ (H : SimpleGraph V), H ≤ G → ∀ k : ℕ, 1 ≤ k →
    k * Fintype.card V < H.edgeSet.ncard →
    ∃ (v : V) (c : H.Walk v v), c.IsCycle ∧ k * gain k ≤ C * c.length

/-- The same hereditary condition with a positive real constant and a literal
real quotient for the required length. -/
def HereditaryRealCycleGain {V : Type u} [Fintype V] (G : SimpleGraph V)
    (C : ℝ) (gain : ℕ → ℕ) : Prop :=
  ∀ (H : SimpleGraph V), H ≤ G → ∀ k : ℕ, 1 ≤ k →
    k * Fintype.card V < H.edgeSet.ncard →
    ∃ (v : V) (c : H.Walk v v), c.IsCycle ∧
      ((k * gain k : ℕ) : ℝ) / C ≤ (c.length : ℝ)

/-- A real cycle constant can be rounded up once and for all, without rounding
any cycle length down. -/
theorem real_gain_implies_integer_gain {V : Type u} [Fintype V]
    {G : SimpleGraph V} {C : ℝ} {gain : ℕ → ℕ} (hC : 0 < C)
    (h : HereditaryRealCycleGain G C gain) :
    HereditaryCycleGain G ⌈C⌉₊ gain := by
  intro H hHG k hk hdense
  obtain ⟨v, c, hc, hl⟩ := h H hHG k hk hdense
  have hscaled : ((k * gain k : ℕ) : ℝ) ≤ C * (c.length : ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ hC).mp hl
  have hrounded : ((k * gain k : ℕ) : ℝ) ≤ (⌈C⌉₊ : ℝ) * (c.length : ℝ) :=
    hscaled.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (Nat.cast_nonneg _))
  refine ⟨v, c, hc, ?_⟩
  exact_mod_cast hrounded

/-- The weaker form needed by the proof: cycle bounds are assumed only at the
positive dyadic thresholds `k = 2^i`. -/
def HereditaryDyadicCycleGain {V : Type u} [Fintype V] (G : SimpleGraph V)
    (C : ℕ) (gain : ℕ → ℕ) : Prop :=
  ∀ (H : SimpleGraph V), H ≤ G → ∀ i : ℕ,
    2 ^ i * Fintype.card V < H.edgeSet.ncard →
    ∃ (v : V) (c : H.Walk v v), c.IsCycle ∧
      2 ^ i * gain (2 ^ i) ≤ C * c.length

/-- A hypothesis at every integer threshold implies the dyadic hypothesis. -/
theorem hereditary_gain_implies_dyadic {V : Type u} [Fintype V]
    {G : SimpleGraph V} {C : ℕ} {gain : ℕ → ℕ}
    (h : HereditaryCycleGain G C gain) : HereditaryDyadicCycleGain G C gain := by
  intro H hHG i hdense
  have hk : 1 ≤ 2 ^ i := by
    have hp : 0 < 2 ^ i := by positivity
    omega
  exact h H hHG (2 ^ i) hk hdense

/-- A single hereditary greedy phase, with exact integer accounting.  Each
cycle costs one piece and contributes at least `k * gain k` to the scaled
number of removed edges. -/
theorem scaled_greedy_phase {V : Type u} [Fintype V] (G : SimpleGraph V)
    (C : ℕ) (gain : ℕ → ℕ) (k B : ℕ) (hk : 1 ≤ k) (hgain : 0 < gain k)
    (hcycle : ∀ (H : SimpleGraph V), H ≤ G →
      k * Fintype.card V < H.edgeSet.ncard →
      ∃ (v : V) (c : H.Walk v v), c.IsCycle ∧ k * gain k ≤ C * c.length)
    (hbase : ∀ H : SimpleGraph V, H ≤ G →
      H.edgeSet.ncard ≤ k * Fintype.card V → HasStandardDecomposition H B) :
    ∀ H : SimpleGraph V, H ≤ G →
      HasStandardDecomposition H (B + C * H.edgeSet.ncard / (k * gain k)) := by
  classical
  have hden : 0 < k * gain k := Nat.mul_pos (by omega) hgain
  have aux : ∀ m : ℕ, ∀ H : SimpleGraph V, H ≤ G → H.edgeSet.ncard = m →
      HasStandardDecomposition H (B + C * m / (k * gain k)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro H hHG hm
      by_cases hsparse : H.edgeSet.ncard ≤ k * Fintype.card V
      · obtain ⟨D, hg, hd, hc⟩ := hbase H hHG hsparse
        exact ⟨D, hg, hd, hc.trans (Nat.le_add_right _ _)⟩
      · have hdense : k * Fintype.card V < H.edgeSet.ncard := by omega
        obtain ⟨v, c, hc, hl⟩ := hcycle H hHG hdense
        let R := H.deleteEdges c.edgeSet
        have hRG : R ≤ G := le_trans (H.deleteEdges_le c.edgeSet) hHG
        have hdecr : R.edgeSet.ncard + c.length = H.edgeSet.ncard := by
          simpa only [edgeFinset_card_eq_ncard] using card_delete_cycle H c hc
        have hlen : 0 < c.length := by
          have := hc.isCircuit.three_le_length
          omega
        have hlt : R.edgeSet.ncard < m := by omega
        obtain ⟨D, hg, hd, hD⟩ := ih R.edgeSet.ncard hlt R hRG rfl
        obtain ⟨D', hg', hd', hD'⟩ := add_cycle_to_decomposition H c hc D hg hd
        refine ⟨D', hg', hd', ?_⟩
        have hscaled : C * R.edgeSet.ncard + (k * gain k) * 1 ≤ C * m := by
          calc
            C * R.edgeSet.ncard + (k * gain k) * 1 ≤
                C * R.edgeSet.ncard + C * c.length := by
              simpa only [Nat.mul_one] using Nat.add_le_add_left hl (C * R.edgeSet.ncard)
            _ = C * m := by rw [← Nat.mul_add, hdecr, hm]
        have hquot : C * R.edgeSet.ncard / (k * gain k) + 1 ≤
            C * m / (k * gain k) := by
          calc
            C * R.edgeSet.ncard / (k * gain k) + 1 =
                (C * R.edgeSet.ncard + (k * gain k) * 1) / (k * gain k) := by
              rw [Nat.add_mul_div_left _ _ hden]
            _ ≤ C * m / (k * gain k) := Nat.div_le_div_right hscaled
        omega
  intro H hHG
  exact aux H.edgeSet.ncard H hHG rfl

/-- The cost of one phase at scale `2^i`, when the starting graph has at most
`n * 2^(i+1)` edges. -/
def phaseBudget (C n : ℕ) (gain : ℕ → ℕ) (i : ℕ) : ℕ :=
  (2 * C * n) / gain (2 ^ i)

/-- Dyadic peeling with an arbitrary positive gain profile.  The bound retains
the exact integer floor for each phase. -/
theorem dyadic_decomposition {V : Type u} [Fintype V] (G : SimpleGraph V)
    (C : ℕ) (gain : ℕ → ℕ) (hcycle : HereditaryDyadicCycleGain G C gain)
    (hgain : ∀ i : ℕ, 0 < gain (2 ^ i)) (r : ℕ) :
    ∀ H : SimpleGraph V, H ≤ G →
      H.edgeSet.ncard ≤ Fintype.card V * 2 ^ r →
      HasStandardDecomposition H
        (Fintype.card V + ∑ i ∈ Finset.range r, phaseBudget C (Fintype.card V) gain i) := by
  classical
  induction r with
  | zero =>
    intro H hHG hH
    obtain ⟨D, hg, hd, hD⟩ := has_standard_decomposition_of_edge_count H
    refine ⟨D, hg, hd, ?_⟩
    simpa using hD.trans (by simpa using hH)
  | succ r ih =>
    let n := Fintype.card V
    let k := 2 ^ r
    let B := n + ∑ i ∈ Finset.range r, phaseBudget C n gain i
    have hk : 1 ≤ k := by
      have hp : 0 < 2 ^ r := by positivity
      dsimp [k]
      omega
    have hbase : ∀ H : SimpleGraph V, H ≤ G → H.edgeSet.ncard ≤ k * n →
        HasStandardDecomposition H B := by
      intro H hHG hH
      apply ih H hHG
      simpa [n, k, Nat.mul_comm] using hH
    intro H hHG hH
    have hphase : ∀ J : SimpleGraph V, J ≤ G → k * n < J.edgeSet.ncard →
        ∃ (v : V) (c : J.Walk v v), c.IsCycle ∧ k * gain k ≤ C * c.length := by
      intro J hJG hdense
      exact hcycle J hJG r hdense
    obtain ⟨D, hg, hd, hD⟩ := scaled_greedy_phase G C gain k B hk
      (by simpa [k] using hgain r) hphase hbase H hHG
    refine ⟨D, hg, hd, ?_⟩
    have hbound : C * H.edgeSet.ncard / (k * gain k) ≤ phaseBudget C n gain r := by
      calc
        C * H.edgeSet.ncard / (k * gain k) ≤
            (C * (n * 2 ^ (r + 1))) / (k * gain k) :=
          Nat.div_le_div_right (Nat.mul_le_mul_left C (by simpa [n] using hH))
        _ = (k * (2 * C * n)) / (k * gain k) := by
          dsimp [k]
          rw [Nat.pow_succ]
          congr 1
          ring
        _ = phaseBudget C n gain r := by
          dsimp [phaseBudget, k]
          exact Nat.mul_div_mul_left _ _ (by positivity)
    simp only [Finset.sum_range_succ, ← Nat.add_assoc]
    change D.card ≤ B + phaseBudget C n gain r
    exact hD.trans (Nat.add_le_add_left hbound B)

/-- The dyadic phase count is logarithmic and is at most the number of
vertices, even for the empty vertex type.  In particular, rounding each phase
up by one would add at most `n` pieces. -/
theorem phase_count_le_vertices (n : ℕ) : Nat.clog 2 n ≤ n := by
  apply Nat.clog_le_of_le_pow
  exact (Nat.lt_pow_self (by decide : 1 < 2)).le

/-- A finite simple graph on `n` vertices has at most `n²` edges. -/
theorem edge_count_le_vertices_sq {V : Type u} [Fintype V] (G : SimpleGraph V) :
    G.edgeSet.ncard ≤ Fintype.card V * Fintype.card V := by
  classical
  have he := G.card_edgeFinset_le_card_choose_two
  rw [edgeFinset_card_eq_ncard] at he
  calc
    G.edgeSet.ncard ≤ (Fintype.card V).choose 2 := he
    _ ≤ (Fintype.card V) ^ 2 := Nat.choose_le_pow _ _
    _ = Fintype.card V * Fintype.card V := by ring

/-- The dyadic floor-budget bound for the whole graph. -/
theorem has_decomposition_with_phase_budget {V : Type u} [Fintype V]
    (G : SimpleGraph V) (C : ℕ) (gain : ℕ → ℕ)
    (hcycle : HereditaryDyadicCycleGain G C gain) (hgain : ∀ i, 0 < gain (2 ^ i)) :
    HasStandardDecomposition G
      (Fintype.card V +
        ∑ i ∈ Finset.range (Nat.clog 2 (Fintype.card V)),
          phaseBudget C (Fintype.card V) gain i) := by
  let n := Fintype.card V
  let r := Nat.clog 2 n
  have hn : n ≤ 2 ^ r := Nat.le_pow_clog (by decide : 1 < 2) n
  have he : G.edgeSet.ncard ≤ n * 2 ^ r :=
    (edge_count_le_vertices_sq G).trans (Nat.mul_le_mul_left n hn)
  exact dyadic_decomposition G C gain hcycle hgain r G le_rfl he

/-- Reciprocal gain at a dyadic density threshold. -/
noncomputable def dyadicWeight (gain : ℕ → ℕ) (i : ℕ) : ℝ :=
  1 / (gain (2 ^ i) : ℝ)

/-- The sum of integer phase budgets is bounded by the corresponding real
weighted sum.  The floor only improves the bound. -/
theorem phase_budget_sum_le (C n r : ℕ) (gain : ℕ → ℕ) :
    ((∑ i ∈ Finset.range r, phaseBudget C n gain i : ℕ) : ℝ) ≤
      (2 * (C : ℝ) * (n : ℝ)) * ∑ i ∈ Finset.range r, dyadicWeight gain i := by
  rw [Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  calc
    (phaseBudget C n gain i : ℝ) ≤
        ((2 * C * n : ℕ) : ℝ) / (gain (2 ^ i) : ℝ) := by
      exact Nat.cast_div_le
    _ = (2 * (C : ℝ) * (n : ℝ)) * dyadicWeight gain i := by
      simp only [Nat.cast_mul, Nat.cast_ofNat, dyadicWeight, div_eq_mul_inv, one_mul]

/-- Even if one pessimistically adds one piece to every phase, that rounding
allowance is at most `n`: the whole rounded budget remains linear. -/
theorem rounded_phase_budget_le (C n : ℕ) (gain : ℕ → ℕ) (S : ℝ)
    (hsum : ∀ r, (∑ i ∈ Finset.range r, dyadicWeight gain i) ≤ S) :
    ((n + ∑ i ∈ Finset.range (Nat.clog 2 n), (phaseBudget C n gain i + 1) : ℕ) : ℝ) ≤
      (2 + 2 * (C : ℝ) * S) * (n : ℝ) := by
  let r := Nat.clog 2 n
  have hr : (r : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast phase_count_le_vertices n
  have hcoeff : 0 ≤ 2 * (C : ℝ) * (n : ℝ) := by positivity
  have hphase : ((∑ i ∈ Finset.range r, phaseBudget C n gain i : ℕ) : ℝ) ≤
      (2 * (C : ℝ) * (n : ℝ)) * S := by
    exact (phase_budget_sum_le C n r gain).trans
      (mul_le_mul_of_nonneg_left (hsum r) hcoeff)
  have heq :
      ((n + ∑ i ∈ Finset.range r, (phaseBudget C n gain i + 1) : ℕ) : ℝ) =
        (n : ℝ) + ((∑ i ∈ Finset.range r, phaseBudget C n gain i : ℕ) : ℝ) + r := by
    simp [Finset.sum_add_distrib, Nat.cast_add, ← add_assoc]
  change ((n + ∑ i ∈ Finset.range r, (phaseBudget C n gain i + 1) : ℕ) : ℝ) ≤ _
  rw [heq]
  calc
    (n : ℝ) + ((∑ i ∈ Finset.range r, phaseBudget C n gain i : ℕ) : ℝ) + r ≤
        (n : ℝ) + (2 * (C : ℝ) * (n : ℝ)) * S + n := by linarith
    _ = (2 + 2 * (C : ℝ) * S) * (n : ℝ) := by ring

/-- General finite-sum criterion: a uniform bound `S` for the dyadic reciprocal
gain sums gives a decomposition into actual simple-cycle and single-edge
subgraphs with at most `(1 + 2*C*S)*n` pieces.  The hypothesis is needed only
for the given graph and its edge-subgraphs, not for every graph. -/
theorem standard_decomposition_of_bounded_dyadic_sums {V : Type u} [Fintype V]
    (G : SimpleGraph V) (C : ℕ) (gain : ℕ → ℕ)
    (hcycle : HereditaryDyadicCycleGain G C gain) (hgain : ∀ i, 0 < gain (2 ^ i))
    (S : ℝ) (hsum : ∀ r, (∑ i ∈ Finset.range r, dyadicWeight gain i) ≤ S) :
    ∃ D : Finset G.Subgraph,
      (∀ K ∈ D, Independent.IsStandardPiece G K) ∧ IsDecomposition G D ∧
      (D.card : ℝ) ≤ (1 + 2 * (C : ℝ) * S) * (Fintype.card V : ℝ) := by
  classical
  let n := Fintype.card V
  let r := Nat.clog 2 n
  obtain ⟨D, hg, hd, hD⟩ := has_decomposition_with_phase_budget G C gain hcycle hgain
  refine ⟨D, hg, hd, ?_⟩
  have hDreal : (D.card : ℝ) ≤ (n : ℝ) +
      ((∑ i ∈ Finset.range r, phaseBudget C n gain i : ℕ) : ℝ) := by
    exact_mod_cast hD
  have hcoeff : 0 ≤ 2 * (C : ℝ) * (n : ℝ) := by positivity
  calc
    (D.card : ℝ) ≤ (n : ℝ) +
        ((∑ i ∈ Finset.range r, phaseBudget C n gain i : ℕ) : ℝ) := hDreal
    _ ≤ (n : ℝ) + (2 * (C : ℝ) * (n : ℝ)) *
        ∑ i ∈ Finset.range r, dyadicWeight gain i :=
      add_le_add_right (phase_budget_sum_le C n r gain) _
    _ ≤ (n : ℝ) + (2 * (C : ℝ) * (n : ℝ)) * S :=
      add_le_add_right (mul_le_mul_of_nonneg_left (hsum r) hcoeff) _
    _ = (1 + 2 * (C : ℝ) * S) * (Fintype.card V : ℝ) := by
      dsimp [n]
      ring

/-- The general criterion in the exact admissibility language of `Spec`. -/
theorem decomposition_of_bounded_dyadic_sums {V : Type u} [Fintype V]
    (G : SimpleGraph V) (C : ℕ) (gain : ℕ → ℕ)
    (hcycle : HereditaryDyadicCycleGain G C gain) (hgain : ∀ i, 0 < gain (2 ^ i))
    (S : ℝ) (hsum : ∀ r, (∑ i ∈ Finset.range r, dyadicWeight gain i) ≤ S) :
    ∃ D : Finset G.Subgraph,
      (∀ K ∈ D, IsCycleOrEdge K.coe) ∧ IsDecomposition G D ∧
      (D.card : ℝ) ≤ (1 + 2 * (C : ℝ) * S) * (Fintype.card V : ℝ) := by
  obtain ⟨D, hg, hd, hD⟩ :=
    standard_decomposition_of_bounded_dyadic_sums G C gain hcycle hgain S hsum
  refine ⟨D, ?_, hd, hD⟩
  intro K hK
  exact Independent.standard_piece_is_admissible G K (hg K hK)

/-- Real-constant version of the generic criterion.  For `C ≥ 1`, rounding
`C` up to an integer costs at most a factor of two in the cycle contribution. -/
theorem decomposition_of_real_gain {V : Type u} [Fintype V]
    (G : SimpleGraph V) (C : ℝ) (hC : 1 ≤ C) (gain : ℕ → ℕ)
    (hcycle : HereditaryRealCycleGain G C gain) (hgain : ∀ i, 0 < gain (2 ^ i))
    (S : ℝ) (hsum : ∀ r, (∑ i ∈ Finset.range r, dyadicWeight gain i) ≤ S) :
    ∃ D : Finset G.Subgraph,
      (∀ K ∈ D, IsCycleOrEdge K.coe) ∧ IsDecomposition G D ∧
      (D.card : ℝ) ≤ (1 + 4 * C * S) * (Fintype.card V : ℝ) := by
  have hCpos : 0 < C := by linarith
  have hprofile := hereditary_gain_implies_dyadic (real_gain_implies_integer_gain hCpos hcycle)
  obtain ⟨D, hg, hd, hD⟩ :=
    decomposition_of_bounded_dyadic_sums G ⌈C⌉₊ gain hprofile hgain S hsum
  refine ⟨D, hg, hd, ?_⟩
  have hS : 0 ≤ S := by simpa using hsum 0
  have hceil : (⌈C⌉₊ : ℝ) ≤ 2 * C := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ C by linarith)
    linarith
  have hmul := mul_le_mul_of_nonneg_right hceil hS
  have hcoef : 1 + 2 * (⌈C⌉₊ : ℝ) * S ≤ 1 + 4 * C * S := by nlinarith
  exact hD.trans (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _))

/-- The special case `S = 2`, with a natural integer bound and standard pieces.
Only the dyadic threshold hypothesis is needed. -/
theorem standard_decomposition_of_dyadic_sums_le_two {V : Type u} [Fintype V]
    (G : SimpleGraph V) (C : ℕ) (gain : ℕ → ℕ)
    (hcycle : HereditaryDyadicCycleGain G C gain) (hgain : ∀ i, 0 < gain (2 ^ i))
    (hsum : ∀ r, (∑ i ∈ Finset.range r, dyadicWeight gain i) ≤ 2) :
    HasStandardDecomposition G ((4 * C + 1) * Fintype.card V) := by
  obtain ⟨D, hg, hd, hD⟩ :=
    standard_decomposition_of_bounded_dyadic_sums G C gain hcycle hgain 2 hsum
  refine ⟨D, hg, hd, ?_⟩
  have hD' : (D.card : ℝ) ≤ (((4 * C + 1) * Fintype.card V : ℕ) : ℝ) := by
    calc
      (D.card : ℝ) ≤ (1 + 2 * (C : ℝ) * 2) * (Fintype.card V : ℝ) := hD
      _ = (((4 * C + 1) * Fintype.card V : ℕ) : ℝ) := by push_cast; ring
  exact_mod_cast hD'

/-- The `S = 2` criterion in the exact admissibility language of `Spec`. -/
theorem decomposition_of_dyadic_sums_le_two {V : Type u} [Fintype V]
    (G : SimpleGraph V) (C : ℕ) (gain : ℕ → ℕ)
    (hcycle : HereditaryDyadicCycleGain G C gain) (hgain : ∀ i, 0 < gain (2 ^ i))
    (hsum : ∀ r, (∑ i ∈ Finset.range r, dyadicWeight gain i) ≤ 2) :
    ∃ D : Finset G.Subgraph,
      (∀ K ∈ D, IsCycleOrEdge K.coe) ∧ IsDecomposition G D ∧
      D.card ≤ (4 * C + 1) * Fintype.card V := by
  obtain ⟨D, hg, hd, hD⟩ :=
    standard_decomposition_of_dyadic_sums_le_two G C gain hcycle hgain hsum
  refine ⟨D, ?_, hd, hD⟩
  intro K hK
  exact Independent.standard_piece_is_admissible G K (hg K hK)

/-- A summable reciprocal dyadic gain is a reusable sufficient condition for a
linear decomposition.  The constant is explicit in the sum of the series. -/
theorem decomposition_of_summable_dyadic_gain {V : Type u} [Fintype V]
    (G : SimpleGraph V) (C : ℕ) (gain : ℕ → ℕ)
    (hcycle : HereditaryDyadicCycleGain G C gain) (hgain : ∀ i, 0 < gain (2 ^ i))
    (hsummable : Summable (dyadicWeight gain)) :
    ∃ D : Finset G.Subgraph,
      (∀ K ∈ D, IsCycleOrEdge K.coe) ∧ IsDecomposition G D ∧
      (D.card : ℝ) ≤
        (1 + 2 * (C : ℝ) * (∑' i, dyadicWeight gain i)) * (Fintype.card V : ℝ) := by
  apply decomposition_of_bounded_dyadic_sums G C gain hcycle hgain
  intro r
  apply Summable.sum_le_tsum (Finset.range r) (fun i _ ↦ ?_) hsummable
  exact one_div_nonneg.mpr (Nat.cast_nonneg _)

/-- Uniform, specification-shaped version: for one fixed gain profile and
constant, the linear bounding function works for every graph that satisfies
the hereditary dyadic hypothesis.  Logically, a uniform graph lemma for that
hypothesis would supply the specification's quantifiers.  The complete-graph
obstruction below shows that such a lemma cannot hold for a fixed positive
summable profile without additional alternatives. -/
theorem conditional_uniform_linear_bound (C : ℕ) (gain : ℕ → ℕ)
    (hgain : ∀ i, 0 < gain (2 ^ i)) (hsummable : Summable (dyadicWeight gain)) :
    ∃ f : ℕ → ℝ,
      (f =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        HereditaryDyadicCycleGain G C gain →
        ∃ D : Finset G.Subgraph,
          (∀ K ∈ D, IsCycleOrEdge K.coe) ∧ IsDecomposition G D ∧
          (D.card : ℝ) ≤ f (Fintype.card V) := by
  let A : ℝ := 1 + 2 * (C : ℝ) * (∑' i, dyadicWeight gain i)
  refine ⟨fun n : ℕ ↦ A * (n : ℝ), ?_, ?_⟩
  · exact Asymptotics.isBigO_const_mul_self A (fun n : ℕ ↦ (n : ℝ)) Filter.atTop
  · intro V _ _ G hcycle
    exact decomposition_of_summable_dyadic_gain G C gain hcycle hgain hsummable

/-- The geometric series bounds the dyadic reciprocal of quadratic gain. -/
theorem quadratic_dyadic_sum_le_two (r : ℕ) :
    (∑ i ∈ Finset.range r, dyadicWeight (fun k ↦ k) i) ≤ 2 := by
  have hgeom := geom_sum_mul_neg (1 / 2 : ℝ) r
  have hpow : 0 ≤ (1 / 2 : ℝ) ^ r := by positivity
  have hsum : (∑ i ∈ Finset.range r, (1 / 2 : ℝ) ^ i) ≤ 2 := by nlinarith
  simpa only [dyadicWeight, Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow] using hsum

/-- Quadratic gain meets the summability criterion. -/
theorem quadratic_dyadic_weight_summable : Summable (dyadicWeight (fun k ↦ k)) := by
  apply summable_of_sum_range_le (c := 2) _ quadratic_dyadic_sum_le_two
  intro i
  exact one_div_nonneg.mpr (Nat.cast_nonneg _)

/-- A simple explicit p-series estimate.  The stronger induction invariant is
`sum_{i<r} 1/(i+1)^2 + 2/(r+1) ≤ 2`; its one-step inequality is a telescoping
comparison with `2/(i+1) - 2/(i+2)`. -/
theorem reciprocal_squares_sum_le_two (r : ℕ) :
    (∑ i ∈ Finset.range r, (1 : ℝ) / ((i : ℝ) + 1) ^ 2) ≤ 2 := by
  have htel : ∀ r : ℕ,
      (∑ i ∈ Finset.range r, (1 : ℝ) / ((i : ℝ) + 1) ^ 2) +
        2 / ((r : ℝ) + 1) ≤ 2 := by
    intro r
    induction r with
    | zero => norm_num
    | succ r ih =>
      rw [Finset.sum_range_succ]
      let a : ℝ := (r : ℝ) + 1
      have ha : 0 < a := by dsimp [a]; positivity
      have ha1 : 1 ≤ a := by dsimp [a]; exact le_add_of_nonneg_left (Nat.cast_nonneg r)
      have hb : 0 < a + 1 := by positivity
      have hstep1 : 1 / a ^ 2 ≤ 2 / (a * (a + 1)) := by
        apply (div_le_div_iff₀ (sq_pos_of_pos ha) (mul_pos ha hb)).2
        nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha1)]
      have hstep2 : 2 / (a * (a + 1)) + 2 / (a + 1) = 2 / a := by
        field_simp
        ring
      have hstep : 1 / a ^ 2 + 2 / (a + 1) ≤ 2 / a := by linarith
      have hcast : ((r + 1 : ℕ) : ℝ) + 1 = a + 1 := by simp [a]
      rw [hcast]
      change (∑ i ∈ Finset.range r, (1 : ℝ) / ((i : ℝ) + 1) ^ 2) +
        1 / a ^ 2 + 2 / (a + 1) ≤ 2
      change (∑ i ∈ Finset.range r, (1 : ℝ) / ((i : ℝ) + 1) ^ 2) +
        2 / a ≤ 2 at ih
      linarith
  have h := htel r
  have hpos : 0 ≤ (2 : ℝ) / ((r : ℝ) + 1) := by positivity
  linarith

/-- A slowly superlinear cycle profile, using the natural floor binary log. -/
def logSquaredGain (k : ℕ) : ℕ := (Nat.log2 k + 1) ^ 2

@[simp] theorem logSquaredGain_pow_two (i : ℕ) :
    logSquaredGain (2 ^ i) = (i + 1) ^ 2 := by
  simp [logSquaredGain, Nat.log2_eq_log_two, Nat.log_pow (by decide : 1 < 2)]

/-- The dyadic reciprocal of `logSquaredGain` is a summable p-series, with
all of its partial sums bounded by 2. -/
theorem log_squared_dyadic_sum_le_two (r : ℕ) :
    (∑ i ∈ Finset.range r, dyadicWeight logSquaredGain i) ≤ 2 := by
  calc
    (∑ i ∈ Finset.range r, dyadicWeight logSquaredGain i) =
        ∑ i ∈ Finset.range r, (1 : ℝ) / ((i : ℝ) + 1) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [dyadicWeight]
    _ ≤ 2 := reciprocal_squares_sum_le_two r

/-- The logarithmic-squared gain also meets the summability criterion. -/
theorem log_squared_dyadic_weight_summable : Summable (dyadicWeight logSquaredGain) := by
  apply summable_of_sum_range_le (c := 2) _ log_squared_dyadic_sum_le_two
  intro i
  exact one_div_nonneg.mpr (Nat.cast_nonneg _)

/-- Quadratic gain at the dyadic thresholds produces genuine simple-cycle and
single-edge subgraphs, with the same explicit bound. -/
theorem quadratic_dyadic_gain_gives_standard_decomposition
    {V : Type u} [Fintype V] (G : SimpleGraph V) (C : ℕ)
    (hcycle : HereditaryDyadicCycleGain G C (fun k ↦ k)) :
    HasStandardDecomposition G ((4 * C + 1) * Fintype.card V) := by
  apply standard_decomposition_of_dyadic_sums_le_two G C (fun k ↦ k) hcycle
  · intro i
    positivity
  · exact quadratic_dyadic_sum_le_two

/-- Logarithmic-squared gain at the dyadic thresholds also produces genuine
simple-cycle and single-edge subgraphs. -/
theorem log_squared_dyadic_gain_gives_standard_decomposition
    {V : Type u} [Fintype V] (G : SimpleGraph V) (C : ℕ)
    (hcycle : HereditaryDyadicCycleGain G C logSquaredGain) :
    HasStandardDecomposition G ((4 * C + 1) * Fintype.card V) := by
  apply standard_decomposition_of_dyadic_sums_le_two G C logSquaredGain hcycle
  · intro i
    simp only [logSquaredGain_pow_two]
    positivity
  · exact log_squared_dyadic_sum_le_two

/-- If every edge-subgraph with more than `k*n` edges contains a simple cycle
of length at least `k²/C`, then `G` has at most `(4*C+1)*n` cycle-or-edge
pieces.  The cross-multiplied natural inequality is exact when `C > 0`, and
also makes the degenerate case `C = 0` meaningful. -/
theorem quadratic_long_cycles_give_linear_decomposition {V : Type u} [Fintype V]
    (G : SimpleGraph V) (C : ℕ)
    (hcycle : ∀ (H : SimpleGraph V), H ≤ G → ∀ k : ℕ, 1 ≤ k →
      k * Fintype.card V < H.edgeSet.ncard →
      ∃ (v : V) (c : H.Walk v v), c.IsCycle ∧ k ^ 2 ≤ C * c.length) :
    ∃ D : Finset G.Subgraph,
      (∀ K ∈ D, IsCycleOrEdge K.coe) ∧ IsDecomposition G D ∧
      D.card ≤ (4 * C + 1) * Fintype.card V := by
  have hprofile : HereditaryCycleGain G C (fun k ↦ k) := by
    intro H hHG k hk hdense
    obtain ⟨v, c, hc, hl⟩ := hcycle H hHG k hk hdense
    exact ⟨v, c, hc, by simpa only [pow_two] using hl⟩
  have hgain : ∀ i : ℕ, 0 < (fun k : ℕ ↦ k) (2 ^ i) := by
    intro i
    positivity
  exact decomposition_of_dyadic_sums_le_two G C (fun k ↦ k)
    (hereditary_gain_implies_dyadic hprofile) hgain quadratic_dyadic_sum_le_two

/-- The same linear conclusion follows from the asymptotically weaker superlinear
cycle profile `k * (⌊log₂ k⌋ + 1)^2 / C`. -/
theorem log_squared_long_cycles_give_linear_decomposition {V : Type u} [Fintype V]
    (G : SimpleGraph V) (C : ℕ)
    (hcycle : ∀ (H : SimpleGraph V), H ≤ G → ∀ k : ℕ, 1 ≤ k →
      k * Fintype.card V < H.edgeSet.ncard →
      ∃ (v : V) (c : H.Walk v v), c.IsCycle ∧
        k * (Nat.log2 k + 1) ^ 2 ≤ C * c.length) :
    ∃ D : Finset G.Subgraph,
      (∀ K ∈ D, IsCycleOrEdge K.coe) ∧ IsDecomposition G D ∧
      D.card ≤ (4 * C + 1) * Fintype.card V := by
  have hprofile : HereditaryCycleGain G C logSquaredGain := hcycle
  have hgain : ∀ i : ℕ, 0 < logSquaredGain (2 ^ i) := by
    intro i
    simp only [logSquaredGain_pow_two]
    positivity
  exact decomposition_of_dyadic_sums_le_two G C logSquaredGain
    (hereditary_gain_implies_dyadic hprofile) hgain log_squared_dyadic_sum_le_two

/-- A literal real-quotient quadratic hypothesis with any real `C ≥ 1`
implies a decomposition into at most `9*C*n` pieces. -/
theorem real_quadratic_long_cycles_give_linear_decomposition
    {V : Type u} [Fintype V] (G : SimpleGraph V) (C : ℝ) (hC : 1 ≤ C)
    (hcycle : ∀ (H : SimpleGraph V), H ≤ G → ∀ k : ℕ, 1 ≤ k →
      k * Fintype.card V < H.edgeSet.ncard →
      ∃ (v : V) (c : H.Walk v v), c.IsCycle ∧
        (k : ℝ) ^ 2 / C ≤ (c.length : ℝ)) :
    ∃ D : Finset G.Subgraph,
      (∀ K ∈ D, IsCycleOrEdge K.coe) ∧ IsDecomposition G D ∧
      (D.card : ℝ) ≤ 9 * C * (Fintype.card V : ℝ) := by
  have hprofile : HereditaryRealCycleGain G C (fun k ↦ k) := by
    intro H hHG k hk hdense
    obtain ⟨v, c, hc, hl⟩ := hcycle H hHG k hk hdense
    refine ⟨v, c, hc, ?_⟩
    simpa only [Nat.cast_mul, pow_two] using hl
  have hgain : ∀ i : ℕ, 0 < (fun k : ℕ ↦ k) (2 ^ i) := by
    intro i
    positivity
  obtain ⟨D, hg, hd, hD⟩ := decomposition_of_real_gain G C hC
    (fun k ↦ k) hprofile hgain 2 quadratic_dyadic_sum_le_two
  refine ⟨D, hg, hd, ?_⟩
  have hcoef : 1 + 4 * C * 2 ≤ 9 * C := by linarith
  exact hD.trans (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _))

/-- A literal real-quotient logarithmic-squared hypothesis with any real
`C ≥ 1` also gives at most `9*C*n` pieces. -/
theorem real_log_squared_long_cycles_give_linear_decomposition
    {V : Type u} [Fintype V] (G : SimpleGraph V) (C : ℝ) (hC : 1 ≤ C)
    (hcycle : ∀ (H : SimpleGraph V), H ≤ G → ∀ k : ℕ, 1 ≤ k →
      k * Fintype.card V < H.edgeSet.ncard →
      ∃ (v : V) (c : H.Walk v v), c.IsCycle ∧
        (k : ℝ) * ((Nat.log2 k : ℝ) + 1) ^ 2 / C ≤ (c.length : ℝ)) :
    ∃ D : Finset G.Subgraph,
      (∀ K ∈ D, IsCycleOrEdge K.coe) ∧ IsDecomposition G D ∧
      (D.card : ℝ) ≤ 9 * C * (Fintype.card V : ℝ) := by
  have hprofile : HereditaryRealCycleGain G C logSquaredGain := by
    intro H hHG k hk hdense
    obtain ⟨v, c, hc, hl⟩ := hcycle H hHG k hk hdense
    refine ⟨v, c, hc, ?_⟩
    simpa [logSquaredGain] using hl
  have hgain : ∀ i : ℕ, 0 < logSquaredGain (2 ^ i) := by
    intro i
    simp only [logSquaredGain_pow_two]
    positivity
  obtain ⟨D, hg, hd, hD⟩ := decomposition_of_real_gain G C hC
    logSquaredGain hprofile hgain 2 log_squared_dyadic_sum_le_two
  refine ⟨D, hg, hd, ?_⟩
  have hcoef : 1 + 4 * C * 2 ≤ 9 * C := by linarith
  exact hD.trans (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _))

/-- A checkable, non-vacuous sufficient condition for the hereditary gain
hypothesis.  The existing unconditional `k+2` long-cycle lemma supplies all
thresholds that can actually occur below the given edge bound. -/
theorem hereditary_gain_of_bounded_density {V : Type u} [Fintype V] (G : SimpleGraph V)
    (C K : ℕ) (gain : ℕ → ℕ) (hE : G.edgeSet.ncard ≤ K * Fintype.card V)
    (hcompat : ∀ k, 1 ≤ k → k < K → k * gain k ≤ C * (k + 2)) :
    HereditaryCycleGain G C gain := by
  classical
  intro H hHG k hk hdense
  have hmono : H.edgeSet.ncard ≤ G.edgeSet.ncard :=
    Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hHG) (Set.toFinite _)
  have hlt : k * Fintype.card V < K * Fintype.card V :=
    hdense.trans_le (hmono.trans hE)
  have hklt : k < K := Nat.lt_of_mul_lt_mul_right hlt
  have hdense' : k * Fintype.card V < H.edgeFinset.card := by
    simpa only [edgeFinset_card_eq_ncard] using hdense
  obtain ⟨v, c, hc, hl⟩ := long_cycle_of_dense H k hk hdense'
  exact ⟨v, c, hc, (hcompat k hk hklt).trans (Nat.mul_le_mul_left C hl)⟩

/-- The quadratic hypothesis is not vacuous: it holds for `K₇` with `C=1`. -/
theorem complete_seven_has_quadratic_gain :
    HereditaryCycleGain (⊤ : SimpleGraph (Fin 7)) 1 (fun k ↦ k) := by
  apply hereditary_gain_of_bounded_density _ 1 3
  · rw [← edgeFinset_card_eq_ncard, card_edgeFinset_top_eq_card_choose_two]
    norm_num [Nat.choose]
  · intro k hk hlt
    have hk' : k = 1 ∨ k = 2 := by omega
    rcases hk' with rfl | rfl <;> decide

/-- The logarithmic-squared hypothesis also holds for `K₇`, with `C=2`. -/
theorem complete_seven_has_log_squared_gain :
    HereditaryCycleGain (⊤ : SimpleGraph (Fin 7)) 2 logSquaredGain := by
  apply hereditary_gain_of_bounded_density _ 2 3
  · rw [← edgeFinset_card_eq_ncard, card_edgeFinset_top_eq_card_choose_two]
    norm_num [Nat.choose]
  · intro k hk hlt
    have hk' : k = 1 ∨ k = 2 := by omega
    rcases hk' with rfl | rfl <;> decide

/-- For these examples the hypothesis is actually triggered at `k=2`. -/
theorem complete_seven_dense_at_two :
    2 * Fintype.card (Fin 7) < (⊤ : SimpleGraph (Fin 7)).edgeSet.ncard := by
  rw [← edgeFinset_card_eq_ncard, card_edgeFinset_top_eq_card_choose_two]
  norm_num [Nat.choose]

/-- A simple cycle cannot have more edges than there are vertices. -/
theorem cycle_length_le_vertex_count {V : Type u} [Fintype V] {G : SimpleGraph V}
    {v : V} (c : G.Walk v v) (hc : c.IsCycle) : c.length ≤ Fintype.card V := by
  have ht := hc.isPath_tail.length_lt
  have he := c.length_tail_add_one hc.not_nil
  omega

/-- Complete graphs expose the limitation of a uniform superlinear hypothesis.
At `k = 2^i`, the complete graph on `2*k+2` vertices has more than `k*n`
edges, but every simple cycle has at most `n` edges.  Thus the dyadic gain at
that threshold cannot exceed `4*C`. -/
theorem complete_graph_bounds_dyadic_gain (C i : ℕ) (gain : ℕ → ℕ) :
    HereditaryDyadicCycleGain
      (⊤ : SimpleGraph (Fin (2 * 2 ^ i + 2))) C gain →
    gain (2 ^ i) ≤ 4 * C := by
  classical
  intro h
  let k : ℕ := 2 ^ i
  let n : ℕ := 2 * k + 2
  let G : SimpleGraph (Fin n) := ⊤
  change HereditaryDyadicCycleGain G C gain at h
  have hk : 1 ≤ k := by
    have hp : 0 < 2 ^ i := by positivity
    dsimp [k]
    omega
  have hcard : G.edgeSet.ncard = n.choose 2 := by
    rw [← edgeFinset_card_eq_ncard]
    simpa [G] using (card_edgeFinset_top_eq_card_choose_two (V := Fin n))
  have hchoose : n.choose 2 = (k + 1) * (2 * k + 1) := by
    dsimp [n]
    rw [Nat.choose_two_right]
    have hsub : 2 * k + 2 - 1 = 2 * k + 1 := by omega
    rw [hsub]
    have hnume : (2 * k + 2) * (2 * k + 1) = 2 * ((k + 1) * (2 * k + 1)) := by ring
    rw [hnume]
    exact Nat.mul_div_cancel_left _ (by decide : 0 < 2)
  have he : k * n < G.edgeSet.ncard := by
    rw [hcard, hchoose]
    dsimp [n]
    nlinarith
  have hdense : 2 ^ i * Fintype.card (Fin n) < G.edgeSet.ncard := by
    simpa [k] using he
  obtain ⟨v, c, hc, hl⟩ := h G le_rfl i hdense
  have hlen : c.length ≤ n := by simpa using cycle_length_le_vertex_count c hc
  have hfour : n ≤ 4 * k := by dsimp [n]; omega
  have hprod : k * gain k ≤ k * (4 * C) := by
    calc
      k * gain k ≤ C * c.length := by simpa [k] using hl
      _ ≤ C * n := Nat.mul_le_mul_left C hlen
      _ ≤ C * (4 * k) := Nat.mul_le_mul_left C hfour
      _ = k * (4 * C) := by ring
  have hgain : gain k ≤ 4 * C := Nat.le_of_mul_le_mul_left hprod (by omega)
  simpa [k] using hgain

/-- Consequently, no positive profile with a summable reciprocal dyadic gain
can satisfy the hereditary hypothesis for all complete graphs with one fixed
constant `C`.  This is a limitation of this particular sufficient criterion,
not a disproof of the decomposition conjecture. -/
theorem summable_gain_not_uniform_on_complete_graphs (C : ℕ) (gain : ℕ → ℕ)
    (hgain : ∀ i, 0 < gain (2 ^ i)) (hsum : Summable (dyadicWeight gain)) :
    ¬ ∀ n : ℕ, HereditaryDyadicCycleGain (⊤ : SimpleGraph (Fin n)) C gain := by
  intro hall
  let δ : ℝ := 1 / ((4 * C + 1 : ℕ) : ℝ)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨i, hi⟩ := (hsum.tendsto_atTop_zero.eventually (gt_mem_nhds hδ)).exists
  have hbound := complete_graph_bounds_dyadic_gain C i gain (hall (2 * 2 ^ i + 2))
  have hpos : (0 : ℝ) < (gain (2 ^ i) : ℝ) := by exact_mod_cast hgain i
  have hden : (gain (2 ^ i) : ℝ) ≤ ((4 * C + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show gain (2 ^ i) ≤ 4 * C + 1 by omega)
  have hlb : δ ≤ dyadicWeight gain i := by
    dsimp [δ, dyadicWeight]
    exact one_div_le_one_div_of_le hpos hden
  linarith

#print axioms HereditaryCycleGain
#print axioms HereditaryRealCycleGain
#print axioms HereditaryDyadicCycleGain
#print axioms phaseBudget
#print axioms dyadicWeight
#print axioms logSquaredGain
#print axioms logSquaredGain_pow_two
#print axioms real_gain_implies_integer_gain
#print axioms hereditary_gain_implies_dyadic
#print axioms scaled_greedy_phase
#print axioms dyadic_decomposition
#print axioms phase_count_le_vertices
#print axioms edge_count_le_vertices_sq
#print axioms has_decomposition_with_phase_budget
#print axioms phase_budget_sum_le
#print axioms rounded_phase_budget_le
#print axioms standard_decomposition_of_bounded_dyadic_sums
#print axioms decomposition_of_bounded_dyadic_sums
#print axioms decomposition_of_real_gain
#print axioms standard_decomposition_of_dyadic_sums_le_two
#print axioms decomposition_of_dyadic_sums_le_two
#print axioms decomposition_of_summable_dyadic_gain
#print axioms conditional_uniform_linear_bound
#print axioms quadratic_dyadic_sum_le_two
#print axioms quadratic_dyadic_weight_summable
#print axioms reciprocal_squares_sum_le_two
#print axioms log_squared_dyadic_sum_le_two
#print axioms log_squared_dyadic_weight_summable
#print axioms quadratic_dyadic_gain_gives_standard_decomposition
#print axioms log_squared_dyadic_gain_gives_standard_decomposition
#print axioms quadratic_long_cycles_give_linear_decomposition
#print axioms log_squared_long_cycles_give_linear_decomposition
#print axioms real_quadratic_long_cycles_give_linear_decomposition
#print axioms real_log_squared_long_cycles_give_linear_decomposition
#print axioms hereditary_gain_of_bounded_density
#print axioms complete_seven_has_quadratic_gain
#print axioms complete_seven_has_log_squared_gain
#print axioms complete_seven_dense_at_two
#print axioms cycle_length_le_vertex_count
#print axioms complete_graph_bounds_dyadic_gain
#print axioms summable_gain_not_uniform_on_complete_graphs

end Erdos184.LongCycleCriterion
