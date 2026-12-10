import Submission.LatinExtract713

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Concentration of degrees and common-neighbor coverage

For `CodegUnique G`, each ordered pair of distinct endpoints that has a common
neighbor is counted by exactly one neighborhood. All other ordered pairs,
including the diagonal, contribute to `missing`. On `q²` vertices this gives a
single nonnegative charge measuring both degree deviation and missing coverage.
-/

namespace Erdos713.PencilCharge

open Finset
open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Number of partners of `v` not covered by an ordered pair of *distinct*
vertices with a common neighbor. In particular `v` itself is counted. -/
def missing (v : V) : ℕ :=
  (univ.filter fun u => u = v ∨ ¬ ∃ x, G.Adj u x ∧ G.Adj v x).card

/-- Unfold `missing` using the caller's decision procedure for the filter. -/
theorem missing_eq_card_filter (v : V)
    [D : DecidablePred (fun u => u = v ∨ ¬ ∃ x, G.Adj u x ∧ G.Adj v x)] :
    missing G v = (@filter V _ D univ).card := by
  unfold missing
  apply congrArg card
  ext u
  simp

variable [DecidableRel G.Adj]

/-- Count with one endpoint `v` fixed: the covered partners of `v` are the
disjoint union of the neighborhoods of its neighbors with `v` erased. -/
theorem missing_add_sum_neighbors (hU : CodegUnique G) (v : V) :
    missing G v + (∑ x ∈ G.neighborFinset v, (G.degree x - 1)) = Fintype.card V := by
  let R (x : V) := (G.neighborFinset x).erase v
  have hdisj : (↑(G.neighborFinset v) : Set V).PairwiseDisjoint R := by
    intro x hx y hy hxy
    apply disjoint_left.mpr
    intro u hux huy
    obtain ⟨huv, hux'⟩ := mem_erase.mp hux
    obtain ⟨_, huy'⟩ := mem_erase.mp huy
    exact hxy (hU huv ((G.mem_neighborFinset x u).mp hux').symm
      ((G.mem_neighborFinset v x).mp hx) ((G.mem_neighborFinset y u).mp huy').symm
      ((G.mem_neighborFinset v y).mp hy))
  have hcovered : (univ.filter fun u => ¬ (u = v ∨ ¬ ∃ x, G.Adj u x ∧ G.Adj v x)) =
      (G.neighborFinset v).biUnion R := by
    ext u
    simp only [mem_filter, mem_univ, true_and, not_or, not_not, mem_biUnion, R, mem_erase,
      SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨hne, x, hux, hvx⟩
      exact ⟨x, hvx, hne, hux.symm⟩
    · rintro ⟨x, hvx, hne, hxu⟩
      exact ⟨hne, x, hxu.symm, hvx⟩
  have hcount : ((G.neighborFinset v).biUnion R).card =
      ∑ x ∈ G.neighborFinset v, (G.degree x - 1) := by
    rw [card_biUnion hdisj]
    apply sum_congr rfl
    intro x hx
    have hv : v ∈ G.neighborFinset x :=
      (G.mem_neighborFinset x v).mpr ((G.mem_neighborFinset v x).mp hx).symm
    simp only [R, card_erase_of_mem hv, SimpleGraph.card_neighborFinset_eq_degree]
  rw [← hcount, ← hcovered, missing_eq_card_filter]
  exact card_filter_add_card_filter_not _

/-- Exact ordered-pair budget, including the missing diagonal. Natural-number
subtraction in `d * (d - 1)` is harmless, also for isolated vertices. -/
theorem sum_missing_add_sum_degree_mul_pred (hU : CodegUnique G) :
    (∑ v, missing G v) + (∑ x, G.degree x * (G.degree x - 1)) = Fintype.card V ^ 2 := by
  have hswap : (∑ x, G.degree x * (G.degree x - 1)) =
      ∑ v, ∑ x ∈ G.neighborFinset v, (G.degree x - 1) := calc
    _ = ∑ x, ∑ _v ∈ G.neighborFinset x, (G.degree x - 1) := by simp
    _ = _ := sum_comm' (by simp [SimpleGraph.adj_comm])
  rw [hswap, ← sum_add_distrib]
  simp_rw [missing_add_sum_neighbors G hU]
  simp [pow_two]

/-- Charge of a vertex at the real reference degree `q`. -/
def w (q : ℝ) (v : V) : ℝ := ((G.degree v : ℝ) - q)^2 + (missing G v : ℝ)

theorem w_nonneg (q : ℝ) (v : V) : 0 ≤ w G q v :=
  add_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

theorem sq_le_w (q : ℝ) (v : V) : ((G.degree v : ℝ) - q)^2 ≤ w G q v :=
  le_add_of_nonneg_right (Nat.cast_nonneg _)

theorem missing_le_w (q : ℝ) (v : V) : (missing G v : ℝ) ≤ w G q v :=
  le_add_of_nonneg_left (sq_nonneg _)

private theorem cast_mul_pred (d : ℕ) : (↑(d * (d - 1)) : ℝ) = (d : ℝ)^2 - d := by
  cases d with
  | zero => norm_num
  | succ d => simp only [Nat.succ_sub_one, Nat.cast_mul, Nat.cast_succ]; ring

/-- Exact expansion: the second moment and `missing` enter only through their
common ordered-pair budget. -/
theorem sum_w_eq (hU : CodegUnique G) (q : ℝ) :
    (∑ v, w G q v) = (Fintype.card V : ℝ)^2 + (Fintype.card V : ℝ) * q^2 -
      (2*q - 1) * ∑ v, (G.degree v : ℝ) := by
  have hcount := congrArg (fun m : ℕ => (m : ℝ)) (sum_missing_add_sum_degree_mul_pred G hU)
  simp only [Nat.cast_add, Nat.cast_sum, cast_mul_pred, Nat.cast_pow] at hcount
  have expand (v : V) : w G q v = (missing G v : ℝ) + ((G.degree v : ℝ)^2 - G.degree v) -
      (2*q - 1) * G.degree v + q^2 := by unfold w; ring
  simp_rw [expand]
  rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib, ← mul_sum, hcount]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  ring

local notation "ε" => (1 / 10^40 : ℝ)  -- deficit in the degree sum
local notation "τ" => (1 / 10^24 : ℝ)  -- threshold for the charge divided by q²
local notation "ρ" => (1 / 10^12 : ℝ)  -- square root of τ
local notation "β" => (1 / 10^10 : ℝ)  -- permitted fraction of bad vertices

/-- On `q²` vertices, a near-extremal total degree bounds the entire charge.
The condition `q ≥ 10^40` absorbs the lower-order `q³` term. -/
theorem sum_w_le (hU : CodegUnique G) {q : ℕ} (hn : Fintype.card V = q^2)
    (hq : 10^40 ≤ q) (hd : (1 - ε) * (q : ℝ)^3 ≤ ∑ v, (G.degree v : ℝ)) :
    ∑ v, w G q v ≤ 4 * ε * (q : ℝ)^4 := by
  have hn' : (Fintype.card V : ℝ) = (q : ℝ)^2 := by exact_mod_cast hn
  have hq' : (10 : ℝ)^40 ≤ q := by exact_mod_cast hq
  have hq₁ : (1 : ℝ) ≤ q := le_trans (by norm_num) hq'
  have heq : 1 ≤ ε * (q : ℝ) := calc
    1 = ε * (10 : ℝ)^40 := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hq' (by positivity)
  rw [sum_w_eq G hU, hn']
  have hscale := mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*(q : ℝ) - 1 by linarith only [hq₁])
  have hlower := mul_le_mul_of_nonneg_right heq (show 0 ≤ (q : ℝ)^3 by positivity)
  nlinarith only [hscale, hlower, show 0 ≤ (q : ℝ)^3 by positivity]

/-- Good vertices are exactly those at or below the charge threshold. -/
def good (q : ℝ) : Finset V := univ.filter fun v => w G q v ≤ τ * q^2

/-- Bad vertices are those strictly above the threshold. -/
def bad (q : ℝ) : Finset V := univ.filter fun v => τ * q^2 < w G q v

@[simp] theorem mem_good {q : ℝ} {v : V} : v ∈ good G q ↔ w G q v ≤ τ * q^2 := mem_filter_univ _

@[simp] theorem mem_bad {q : ℝ} {v : V} : v ∈ bad G q ↔ τ * q^2 < w G q v := mem_filter_univ _

@[simp] theorem sdiff_good [DecidableEq V] (q : ℝ) : univ \ good G q = bad G q := by
  ext v
  simp only [mem_sdiff, mem_univ, true_and, mem_good, not_le, mem_bad]

/-- The degree bound actually holds on both sides of `q`. -/
theorem abs_degree_sub_le_of_mem_good {q : ℝ} (hq : 0 ≤ q) {v : V} (hv : v ∈ good G q) :
    |(G.degree v : ℝ) - q| ≤ ρ * q := by
  apply abs_le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ w G q v := sq_le_w G q v
    _ ≤ τ * q^2 := (mem_good G).mp hv
    _ = _ := by ring

/-- Both bounds needed for a good pencil line. -/
theorem good_spec {q : ℝ} (hq : 0 ≤ q) {v : V} (hv : v ∈ good G q) :
    (G.degree v : ℝ) ≤ (1 + ρ) * q ∧ (missing G v : ℝ) ≤ τ * q^2 := by
  have hu := (abs_le.mp (abs_degree_sub_le_of_mem_good G hq hv)).2
  exact ⟨by linarith only [hu], (missing_le_w G q v).trans ((mem_good G).mp hv)⟩

private theorem sum_w_subset_le (q : ℝ) (S : Finset V) : (∑ v ∈ S, w G q v) ≤ ∑ v, w G q v :=
  sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun v _ _ => w_nonneg G q v)

/-- Markov bound for the count of bad vertices. -/
theorem card_bad_le {q : ℝ} (hq : 0 < q) (hw : (∑ v, w G q v) ≤ 4 * ε * q^4) :
    ((bad G q).card : ℝ) ≤ β * q^2 := by
  apply (mul_le_mul_iff_left₀ (show 0 < τ * q^2 by positivity)).mp
  calc
    _ = ∑ _v ∈ bad G q, τ * q^2 := by simp
    _ ≤ ∑ v ∈ bad G q, w G q v := sum_le_sum fun v hv => ((mem_bad G).mp hv).le
    _ ≤ ∑ v, w G q v := sum_w_subset_le G q _
    _ ≤ 4 * ε * q^4 := hw
    _ ≤ (β * τ) * q^4 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring

/-- Completing the square bounds the degree cost of a vertex, even if its
individual degree is very large. -/
theorem mul_degree_le (q : ℝ) (v : V) :
    q * G.degree v ≤ 2*q^2 + ((G.degree v : ℝ) - q)^2 := by
  nlinarith only [sq_nonneg (2*(G.degree v : ℝ) - 3*q), sq_nonneg q]

/-- The sum of degrees on the bad set is small, without a maximum-degree
assumption. -/
theorem sum_bad_degree_le {q : ℝ} (hq : 0 < q) (hw : (∑ v, w G q v) ≤ 4 * ε * q^4) :
    (∑ v ∈ bad G q, (G.degree v : ℝ)) ≤ q^3 / 100 := by
  apply (mul_le_mul_iff_right₀ hq).mp
  calc
    _ = ∑ v ∈ bad G q, q * G.degree v := by rw [mul_sum]
    _ ≤ ∑ v ∈ bad G q, (2*q^2 + w G q v) := sum_le_sum fun v _ =>
      (mul_degree_le G q v).trans (add_le_add le_rfl (sq_le_w G q v))
    _ = ((bad G q).card : ℝ) * (2*q^2) + ∑ v ∈ bad G q, w G q v := by simp [sum_add_distrib]
    _ ≤ (β * q^2) * (2*q^2) + 4 * ε * q^4 :=
      add_le_add (mul_le_mul_of_nonneg_right (card_bad_le G hq hw) (by positivity))
        ((sum_w_subset_le G q _).trans hw)
    _ ≤ _ := by nlinarith only [sq_nonneg (q^2)]

/-- Selection-facing interface: the exceptional vertices consume at most one
percent of the reference degree sum. The concrete witness is `good G q`; its
complement also satisfies `card_bad_le`. -/
theorem exists_good [DecidableEq V] (hU : CodegUnique G) {q : ℕ} (hn : Fintype.card V = q^2)
    (hq : 10^40 ≤ q) (hd : (1 - ε) * (q : ℝ)^3 ≤ ∑ v, (G.degree v : ℝ)) :
    ∃ S : Finset V, (∀ v ∈ S, (G.degree v : ℝ) ≤ (1 + ρ) * q ∧
      (missing G v : ℝ) ≤ τ * (q : ℝ)^2) ∧
      (∑ v ∈ univ \ S, (G.degree v : ℝ)) ≤ (q : ℝ)^3 / 100 := by
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 10^40) hq)
  refine ⟨good G q, fun _ hv => good_spec G hq₀.le hv, ?_⟩
  rw [sdiff_good]
  exact sum_bad_degree_le G hq₀ (sum_w_le G hU hn hq hd)

end
end Erdos713.PencilCharge
