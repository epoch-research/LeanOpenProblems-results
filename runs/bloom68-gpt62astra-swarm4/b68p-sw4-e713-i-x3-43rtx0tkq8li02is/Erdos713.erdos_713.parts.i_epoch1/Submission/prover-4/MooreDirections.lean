import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three clean directions in a near-Moore graph

All counts are for ordered pairs on the original vertex type. `repeatMass` counts
*paths*, not just defective endpoint pairs. `pairCost` is the repeated-join cost
between two punctured pencils. A weighted first moment and a local three-sample
union bound give a center with three simultaneously clean directions.
-/

namespace Erdos713.Moore

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The possible witnesses for a two-path. -/
def common (u v : V) : Finset V := G.neighborFinset u ∩ G.neighborFinset v

def codeg (u v : V) : ℕ := (common G u v).card

@[simp] theorem mem_common {u v x : V} : x ∈ common G u v ↔ G.Adj u x ∧ G.Adj v x := by
  simp [common]

/-- Conversion to the standard mathlib codegree count. -/
theorem codeg_eq_card_commonNeighbors (u v : V) : codeg G u v = Fintype.card (G.commonNeighbors u v) := by
  rw [← Set.toFinset_card, codeg]
  congr 1; ext x; simp only [Set.mem_toFinset, mem_common, G.mem_commonNeighbors]

theorem codeg_comm (u v : V) : codeg G u v = codeg G v u := by
  simp [codeg, common, inter_comm]

@[simp] theorem codeg_self (u : V) : codeg G u u = G.degree u := by simp [codeg, common]

/-- Witnesses of repeated joins; diagonal pairs never contribute. -/
def repeats (u v : V) : Finset V :=
  if u ≠ v ∧ 1 < codeg G u v then common G u v else ∅

/-- Total mass of repeated ordered joins. -/
def repeatMass : ℕ := ∑ x, ∑ y, (repeats G x y).card

/-- Distinct endpoints for which a direction has no unique join. -/
def misses (u : V) : Finset V := univ.filter fun v => v ≠ u ∧ codeg G u v ≠ 1

/-- Number of defective ordered distinct pairs, including pairs with no witness. -/
def missTotal : ℕ := ∑ u, (misses G u).card

theorem repeatMass_eq_sum : repeatMass G =
    ∑ u, ∑ v, if u ≠ v ∧ 1 < codeg G u v then codeg G u v else 0 := by
  apply sum_congr rfl; intro u _; apply sum_congr rfl; intro v _
  by_cases h : u ≠ v ∧ 1 < codeg G u v
  · rw [repeats, if_pos h, if_pos h]; rfl
  · simp [repeats, h]

theorem missTotal_eq_sum : missTotal G =
    ∑ u, ∑ v, if v ≠ u ∧ codeg G u v ≠ 1 then 1 else 0 := by
  simp only [missTotal, misses, card_filter]

/-- Cost of all repeated joins between two palettes. -/
def cost (X Y : Finset V) : ℕ := ∑ x ∈ X, ∑ y ∈ Y, (repeats G x y).card

/-- For directions with unique join `l`, the differences are exactly their
neighborhoods with `l` removed. No choice of a join is needed in the definition. -/
def pairCost (u v : V) : ℕ := cost G (G.neighborFinset u \ G.neighborFinset v)
  (G.neighborFinset v \ G.neighborFinset u)

theorem cost_mono {X Y X' Y' : Finset V} (hx : X ⊆ X') (hy : Y ⊆ Y') :
    cost G X Y ≤ cost G X' Y' := by
  unfold cost
  exact (sum_le_sum (fun x _ => sum_le_sum_of_subset (f := fun y => (repeats G x y).card) hy)).trans
    (sum_le_sum_of_subset hx)

/-! ### Transposing two-path and punctured-pencil counts -/

private theorem flip (U : Finset V) (f : V → V → ℕ) :
    (∑ a ∈ U, ∑ x ∈ G.neighborFinset a, f a x) =
      ∑ x, ∑ a ∈ U ∩ G.neighborFinset x, f a x := by
  calc
    _ = ∑ a ∈ U, ∑ x, if G.Adj a x then f a x else 0 := by
      simp_rw [G.neighborFinset_eq_filter, sum_filter]
    _ = ∑ x, ∑ a ∈ U, if a ∈ G.neighborFinset x then f a x else 0 := by
      rw [sum_comm]; simp only [mem_neighborFinset]; congr 1; ext x
      exact sum_congr rfl fun a _ => by simp only [G.adj_comm a x]
    _ = _ := by simp_rw [sum_ite_mem]

private theorem neighbor_sum (f : V → ℕ) :
    (∑ u, ∑ x ∈ G.neighborFinset u, f x) = ∑ x, G.degree x * f x := by
  simpa using flip G univ (fun _ x => f x)

/-- Each defective pair of palette coordinates is charged at most `D²` times,
including when only unique-join direction pairs are of interest. -/
theorem sum_pairCost_le {D : ℕ} (hd : ∀ u, G.degree u ≤ D) :
    (∑ u, ∑ v, pairCost G u v) ≤ D ^ 2 * repeatMass G := by
  let W := fun x y => (repeats G x y).card
  calc
    _ ≤ ∑ u, ∑ v, cost G (G.neighborFinset u) (G.neighborFinset v) :=
      sum_le_sum fun _ _ => sum_le_sum fun _ _ => cost_mono G sdiff_subset sdiff_subset
    _ = ∑ u, ∑ x ∈ G.neighborFinset u, ∑ v, ∑ y ∈ G.neighborFinset v, W x y :=
      sum_congr rfl fun _ _ => sum_comm
    _ = ∑ x, G.degree x * ∑ y, G.degree y * W x y := by simp_rw [neighbor_sum]
    _ ≤ ∑ x, D * ∑ y, D * W x y := by gcongr <;> apply hd
    _ = _ := by simp [W, repeatMass, sq, ← mul_sum, mul_assoc]

private theorem path_sum (f : V → V → ℕ) :
    (∑ l, ∑ u ∈ G.neighborFinset l, ∑ v ∈ G.neighborFinset l, f u v) =
      ∑ u, ∑ v, codeg G u v * f u v := by
  calc
    _ = ∑ u, ∑ l ∈ G.neighborFinset u, ∑ v ∈ G.neighborFinset l, f u v := by
      simpa using flip G univ (fun l u => ∑ v ∈ G.neighborFinset l, f u v)
    _ = ∑ u, ∑ v, ∑ _l ∈ common G u v, f u v :=
      sum_congr rfl fun u _ => flip G (G.neighborFinset u) (fun _ v => f u v)
    _ = _ := by simp [codeg]

private theorem row_codeg_le {D : ℕ} (hd : ∀ u, G.degree u ≤ D) (u : V) :
    (∑ v, codeg G u v) ≤ D ^ 2 := by
  calc
    _ = ∑ l ∈ G.neighborFinset u, G.degree l := by
      simpa [codeg, common] using (flip G (G.neighborFinset u) (fun _ _ => 1)).symm
    _ ≤ ∑ _l ∈ G.neighborFinset u, D := sum_le_sum fun l _ => hd l
    _ ≤ _ := by simpa [sq] using Nat.mul_le_mul_right D (hd u)

/-! ### Deterministic version of sampling three independent neighbors -/

omit [Fintype V] [DecidableEq V] in
private theorem triple_sample (A : Finset V) (p : V → V → ℕ)
    (ht : 3 * (∑ u ∈ A, ∑ v ∈ A, p u v) < A.card ^ 2) :
    ∃ u ∈ A, ∃ v ∈ A, ∃ w ∈ A, p u v = 0 ∧ p u w = 0 ∧ p v w = 0 := by
  by_contra! h
  have h1 : (∑ u ∈ A, ∑ v ∈ A, ∑ w ∈ A, 1) ≤
      ∑ u ∈ A, ∑ v ∈ A, ∑ w ∈ A, (p u v + p u w + p v w) := by
    refine sum_le_sum fun u hu => sum_le_sum fun v hv => sum_le_sum fun w hw => ?_
    have := h u hu v hv w hw
    omega
  have h2 : (∑ u ∈ A, ∑ v ∈ A, ∑ w ∈ A, (p u v + p u w + p v w)) =
      A.card * (3 * ∑ u ∈ A, ∑ v ∈ A, p u v) := by
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, ← mul_sum]
    ring
  rw [h2] at h1
  simp only [sum_const, nsmul_eq_mul, mul_one, ← sq] at h1
  have ha : 0 < A.card := by by_contra! hz; simp [Nat.le_zero.mp hz] at ht
  exact (not_lt_of_ge h1) (by simpa [sq] using (Nat.mul_lt_mul_left ha).mpr ht)

/-- Both endpoints are different, joined uniquely, and their prospective palettes
carry little repeated-join mass. -/
structure Clean (t : ℕ) (u v : V) : Prop where
  ne : u ≠ v
  one : codeg G u v = 1
  cheap : pairCost G u v ≤ t

/-- A single center and its three sampled endpoints. -/
structure Directions (B : Finset V) (t : ℕ) where
  l : V
  u : V
  v : V
  w : V
  lu : G.Adj l u
  lv : G.Adj l v
  lw : G.Adj l w
  gu : u ∉ B
  gv : v ∉ B
  gw : w ∉ B
  uv : Clean G t u v
  uw : Clean G t u w
  vw : Clean G t v w

private def edgeScore (t : ℕ) (u v : V) : ℕ :=
  if u = v ∨ codeg G u v ≠ 1 ∨ t < pairCost G u v then 1 else 0

private theorem edgeScore_zero {t : ℕ} {u v : V} (h : edgeScore G t u v = 0) :
    Clean G t u v := by
  simp [edgeScore] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

private theorem edgeScore_charge (t : ℕ) (u v : V) :
    codeg G u v * edgeScore G t u v ≤
      (if u = v then G.degree u else 0) + (repeats G u v).card +
      (if t < pairCost G u v then 1 else 0) := by
  by_cases h : u = v
  · subst v; simp [edgeScore, repeats]
  · by_cases h1 : codeg G u v = 1
    · simp [edgeScore, repeats, h, h1]
    · by_cases hz : 1 < codeg G u v
      · simp [edgeScore, repeats, h, h1, hz]
        exact Nat.le_add_right ..
      · have := show codeg G u v = 0 by omega
        simp [this]

private theorem heavy_count_le {D : ℕ} (hd : ∀ u, G.degree u ≤ D) (t : ℕ) :
    (∑ u, ∑ v, if t < pairCost G u v then 1 else 0) ≤ D ^ 2 * repeatMass G / (t+1) := by
  apply (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr
  simp_rw [sum_mul]
  refine le_trans (sum_le_sum fun u _ => sum_le_sum fun v _ => ?_) (sum_pairCost_le G hd)
  split <;> omega

private def flag (B : Finset V) (u : V) : ℕ := if u ∈ B then 1 else 0

private theorem endpoint_bound {D : ℕ} (hd : ∀ u, G.degree u ≤ D) (B : Finset V) :
    (∑ u, ∑ v, codeg G u v * flag B u) ≤ B.card * D ^ 2 := by
  simp_rw [← sum_mul]
  calc
    _ ≤ ∑ u, D^2 * flag B u := sum_le_sum fun u _ => Nat.mul_le_mul_right _ (row_codeg_le G hd u)
    _ = _ := by simp [flag, mul_ite]

/-- A general finite moment sampler. `B` is the set of rejected endpoints.
Distinct reasons for rejecting an ordered path are: a bad endpoint, equal
endpoints, a repeated join, or a unique join of cost greater than `t`.
The budget compares these losses with the available ordered paths at large centers. -/
theorem sample_directions (B : Finset V) (lo D t : ℕ)
    (hd : ∀ u, G.degree u ≤ D) (hlo : ∀ u ∉ B, lo ≤ G.degree u)
    (hbudget : 3 * (2 * (B.card * D^2) + Fintype.card V * D + repeatMass G +
        D^2 * repeatMass G / (t+1)) < (Fintype.card V - B.card) * lo^2) :
    Nonempty (Directions G B t) := by
  let p := fun u v => flag B u + flag B v + edgeScore G t u v
  let paths := fun l => ∑ u ∈ G.neighborFinset l, ∑ v ∈ G.neighborFinset l, p u v
  have hdiag : (∑ u, ∑ v, if u = v then G.degree u else 0) ≤ Fintype.card V * D := by
    simpa using (sum_le_sum (s := (univ : Finset V)) (g := fun _ => D) (fun u _ => hd u))
  have hedge : (∑ u, ∑ v, codeg G u v * edgeScore G t u v) ≤
      Fintype.card V * D + repeatMass G + D^2 * repeatMass G / (t+1) := by
    refine le_trans (sum_le_sum fun u _ => sum_le_sum fun v _ => edgeScore_charge G t u v) ?_
    simp only [sum_add_distrib]
    exact Nat.add_le_add (Nat.add_le_add_right hdiag _) (heavy_count_le G hd t)
  have hr : (∑ u, ∑ v, codeg G u v * flag B v) ≤ B.card * D^2 := by
    rw [sum_comm]; simpa only [codeg_comm G] using endpoint_bound G hd B
  have hpaths : (∑ l, 3 * paths l) < ∑ l, G.degree l ^ 2 := by
    rw [← mul_sum]
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (show (∑ l, paths l) ≤ _ from ?_))
      (lt_of_lt_of_le hbudget ?_)
    · change (∑ l, ∑ u ∈ G.neighborFinset l, ∑ v ∈ G.neighborFinset l, p u v) ≤ _
      rw [path_sum]; simp only [p, mul_add, sum_add_distrib]
      have := endpoint_bound G hd B
      omega
    · calc
        _ = ∑ _l ∈ (univ \ B), lo^2 := by simp [card_sdiff_of_subset (subset_univ B)]
        _ ≤ ∑ l ∈ (univ \ B), G.degree l ^ 2 :=
          sum_le_sum fun u hu => Nat.pow_le_pow_left (hlo u (mem_sdiff.mp hu).2) _
        _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  obtain ⟨l, _, hl⟩ := exists_lt_of_sum_lt hpaths
  obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw⟩ := triple_sample (G.neighborFinset l) p hl
  simp only [p, Nat.add_eq_zero_iff] at huv huw hvw
  exact ⟨⟨l, u, v, w, (G.mem_neighborFinset _ _).mp hu, (G.mem_neighborFinset _ _).mp hv,
    (G.mem_neighborFinset _ _).mp hw, by simpa [flag] using huv.1.1,
    by simpa [flag] using huv.1.2, by simpa [flag] using huw.1.2,
    edgeScore_zero G huv.2, edgeScore_zero G huw.2, edgeScore_zero G hvw.2⟩⟩

/-! ### Explicit aggregate thresholds -/

/-- The vertices whose degree is outside the additive `a`-window about `k`. -/
def degreeBad (k a : ℕ) : Finset V :=
  univ.filter fun u => G.degree u + a < k ∨ k + a < G.degree u

/-- A threshold at one thousand times the mean. The fixed multiplier costs
only a constant in the final *vanishing* error, not a fixed hole density. -/
def cutoff (n mass : ℕ) : ℕ := 1000 * mass / n

/-- Endpoint exclusions. -/
def rejected (k a m : ℕ) : Finset V :=
  degreeBad G k a ∪ univ.filter fun u => m < (misses G u).card

theorem outside_rejected {k a m : ℕ} {u : V} (h : u ∉ rejected G k a m) :
    k - a ≤ G.degree u ∧ G.degree u ≤ k+a ∧ (misses G u).card ≤ m := by
  simp [rejected, degreeBad] at h
  omega

private theorem rejected_bound {k a : ℕ} (hn : 0 < Fintype.card V)
    (hb : 1000 * (degreeBad G k a).card ≤ Fintype.card V) :
    500 * (rejected G k a (cutoff (Fintype.card V) (missTotal G))).card ≤ Fintype.card V := by
  let n := Fintype.card V
  let m := cutoff n (missTotal G)
  let H := univ.filter fun u => m < (misses G u).card
  have hrow : H.card * (m+1) ≤ missTotal G := by
    calc
      _ = ∑ _u ∈ H, (m+1) := by simp
      _ ≤ ∑ u ∈ H, (misses G u).card := sum_le_sum fun u hu => (mem_filter.mp hu).2
      _ ≤ _ := sum_le_sum_of_subset (subset_univ H)
  have hH : 1000 * H.card < n := by
    apply Nat.lt_of_mul_lt_mul_right (a := m+1)
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left _ hrow).trans_lt (Nat.lt_mul_div_succ _ hn)
  have hcard := card_union_le (degreeBad G k a) H
  change 500 * ((degreeBad G k a) ∪ H).card ≤ n
  omega

/-- Elementary arithmetic in the path budget; `H` below is the contribution of
large pencil costs, which are charged only on paths with unique join. -/
private theorem budget_of_counts {n k a B R t : ℕ} (hn : 0 < n) (hk : 100 ≤ k)
    (ha : 2*a ≤ k) (hb : 500*B ≤ n) (hr : 1000*R ≤ n*k^2)
    (ht : 1000*R < n*(t+1)) :
    3 * (2 * (B * (2*k)^2) + n * (2*k) + R + (2*k)^2 * R / (t+1)) <
      (n-B) * (k-a)^2 := by
  let H := (2*k)^2 * R / (t+1)
  have hH : 1000*H ≤ 4*(n*k^2) := by
    apply Nat.le_of_mul_le_mul_right (c := t+1) _ (Nat.succ_pos _)
    calc
      1000*H*(t+1) = 1000*(H*(t+1)) := by ring
      _ ≤ 1000*((2*k)^2 * R) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
      _ = (2*k)^2 * (1000*R) := by ring
      _ ≤ (2*k)^2 * (n*(t+1)) := Nat.mul_le_mul_left _ ht.le
      _ = _ := by ring
  have hsum : 1000 * (3 * (2 * (B * (2*k)^2) + n*(2*k) + R + H)) ≤ 123*(n*k^2) := by
    nlinarith only [Nat.mul_le_mul_left (n*k) hk, Nat.mul_le_mul_right (k^2) hb, hr, hH]
  have hbase : n*k^2 ≤ 8*((n-B)*(k-a)^2) := by
    have h1 : n ≤ 2*(n-B) := by omega
    have h2 : k ≤ 2*(k-a) := by omega
    calc
      _ ≤ (2*(n-B))*(2*(k-a))^2 := Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 2)
      _ = _ := by ring
  have hpos : 0 < n*k^2 := by positivity
  change 3 * (2 * (B * (2*k)^2) + n*(2*k) + R + H) < _
  omega

/-- Fully aggregate sampler for a trimmed graph. The thresholds scale linearly
with the input defect masses divided by the number of vertices. -/
theorem sample_of_aggregates (k a : ℕ) (hn : 0 < Fintype.card V) (hk : 100 ≤ k)
    (ha : 2*a ≤ k) (hd : ∀ u, G.degree u ≤ 2*k)
    (hb : 1000 * (degreeBad G k a).card ≤ Fintype.card V)
    (hr : 1000 * repeatMass G ≤ Fintype.card V * k^2) :
    Nonempty (Directions G (rejected G k a (cutoff (Fintype.card V) (missTotal G)))
      (cutoff (Fintype.card V) (repeatMass G))) := by
  apply sample_directions G _ (k-a) (2*k) _ hd (fun u hu => (outside_rejected G hu).1)
  exact budget_of_counts hn hk ha (rejected_bound G hn hb) hr (Nat.lt_mul_div_succ _ hn)

end Erdos713.Moore
