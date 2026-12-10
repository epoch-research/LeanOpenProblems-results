import Submission.RandomCut
import Submission.RandomEdgeCut
import Submission.RandomLabels

/-! # Public finite-coloring sampling API

Applications can use `prob_not_cut_sample_le` and `prob_not_edgeCut_le` as marginal
failure estimates in *any* finite union on the same full labeling. This module also gives
direct joint-success statements in which every test may specify its own cluster, subgraph,
set of colors and tolerances. For heterogeneous kinds of tests use `prob_not_all_le_sum`,
`exists_all_of_sum_lt_one`, or `exists_all_and_cost` instead. -/

namespace EG.Random
noncomputable section
open Finset
open scoped BigOperators
variable {V I Ω : Type*} [DecidableEq V] [Fintype V] [Fintype Ω] {m : ℕ} [NeZero m]

/-- An explicit polynomial allowance for the number of simultaneous tests. -/
theorem card_mul_failBound_lt_one {k n : ℕ} (hn : 2 ≤ n) (hk : k < (2*n)^20) :
    k*failBound n < 1 := by
  have hn₀ : 0 < n := by omega
  unfold failBound; rw [← div_eq_mul_inv]; apply (div_lt_one (by positivity)).mpr; exact_mod_cast hk

theorem sq_lt_budget {n : ℕ} (hn : 2 ≤ n) : n^2 < (2*n)^20 :=
  (Nat.pow_lt_pow_left (by omega : n < 2*n) (by decide : 2 ≠ 0)).trans_le
    (Nat.pow_le_pow_right (by omega) (by decide))

theorem exists_all_of_card_lt_budget [Nonempty Ω] (J : Finset I) (P : I → Ω → Prop) {n : ℕ}
    (hn : 2 ≤ n) (hk : J.card < (2*n)^20) (h : ∀ i ∈ J, prob (fun ω => ¬ P i ω) ≤ failBound n) :
    ∃ ω, ∀ i ∈ J, P i ω := exists_all_of_sum_lt_one J P h
      (by simpa using card_mul_failBound_lt_one hn hk)

/-- Simultaneous sampled vertex Cuts for an arbitrary finite indexed family. There is just
**one** global vertex coloring, including when different clusters or color sets overlap. -/
theorem prob_all_vertexCuts_ge (J : Finset I) (E : I → Edges V) (S : I → Finset V)
    (c : I → Finset (Fin m)) (ε t : I → ℝ) {n : ℕ}
    (h : ∀ i ∈ J, 2 ≤ (S i).card ∧ (S i).card ≤ n ∧ 0 < density (c i) ∧
      0 < ε i ∧ ε i ≤ 1/100 ∧ 0 < t i ∧
      10000*logOrder n ≤ (ε i)^2*(density (c i)*t i) ∧ Cut (E i) (S i) (100*ε i) (t i)) :
    1-J.card*failBound n ≤ prob (fun ω => ∀ i ∈ J, Cut (E i) (sample (S i) (c i) ω) (ε i)
      (ε i*(ε i*(density (c i)*t i)/16))) := by
  apply prob_all_ge; intro i hi
  obtain ⟨ho,hn,hp,he,he₁,ht,hpt,hG⟩ := h i hi
  exact prob_not_cut_sample_le _ _ _ ho hn hp he he₁ ht hpt hG

/-- Simultaneous edge Cuts in predetermined subgraphs, e.g. red on a parent and blue on
all its children, or all edge slices of a sampled bucket. One shared edge coloring. -/
theorem prob_all_edgeCuts_ge (J : Finset I) (E : I → Edges V) (S : I → Finset V)
    (c : I → Finset (Fin m)) (α t : I → ℝ) {n : ℕ} (hn : 2 ≤ n)
    (h : ∀ i ∈ J, (S i).card ≤ n ∧ α i ≤ 1 ∧ 672*logOrder n ≤ density (c i)*t i ∧
      Cut (E i) (S i) (α i) (t i)) :
    1-J.card*failBound n ≤ prob (fun ω => ∀ i ∈ J, Cut (sample (E i) (c i) ω) (S i) (α i)
      (density (c i)*t i/2)) := by
  apply prob_all_ge; intro i hi
  obtain ⟨hSn,hα,hpt,hG⟩ := h i hi
  exact prob_not_edgeCut_le _ _ _ hn hSn hα hpt hG

end
end EG.Random
