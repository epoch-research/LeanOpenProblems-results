import FormalConjecturesUtil

/-!
# A short walk from a minimum degree bound

On a shortest walk, the neighborhoods of vertices at positions `0, 3, 6, …` are
pairwise disjoint. Counting them bounds the walk length in terms of the number
of vertices and the minimum degree.
-/

namespace Erdos184.Core

open SimpleGraph

variable {V : Type*} [Fintype V]

/-- Every third vertex of a shortest walk accounts for at least `d` vertices. -/
private theorem geodesic_neighborhood_packing {J : SimpleGraph V} [DecidableRel J.Adj]
    {d : ℕ} (hdeg : ∀ v, d ≤ J.degree v) {x y : V} (q : J.Walk x y)
    (hq : q.length = J.dist x y) : (q.length / 3 + 1) * d ≤ Fintype.card V := by
  classical
  let S := Finset.range (q.length / 3 + 1)
  let N (i : ℕ) := J.neighborFinset (q.getVert (3 * i))
  have hpos (i : ℕ) (hi : i ∈ S) : J.dist x (q.getVert (3 * i)) = 3 * i := by
    have hi' : i < q.length / 3 + 1 := Finset.mem_range.mp hi
    have hle : 3 * i ≤ q.length := by omega
    simpa only [Walk.take_length, inf_eq_left.mpr hle] using
      (length_eq_dist_of_subwalk hq (q.isSubwalk_take (3 * i))).symm
  -- A common neighbor would be within one distance layer of two distinct multiples of three.
  have hdisj : (S : Set ℕ).PairwiseDisjoint N := by
    intro i hi j hj hij
    refine Finset.disjoint_left.mpr ?_
    intro w hwi hwj
    have hai : J.Adj (q.getVert (3 * i)) w := (J.mem_neighborFinset _ _).mp hwi
    have haj : J.Adj (q.getVert (3 * j)) w := (J.mem_neighborFinset _ _).mp hwj
    have hdi := hai.diff_dist_adj (u := x)
    have hdj := haj.diff_dist_adj (u := x)
    rw [hpos i hi] at hdi
    rw [hpos j hj] at hdj
    omega
  calc
    (q.length / 3 + 1) * d = ∑ _ ∈ S, d := by simp [S]
    _ ≤ ∑ i ∈ S, (N i).card := Finset.sum_le_sum fun i _ => hdeg (q.getVert (3 * i))
    _ = (S.biUnion N).card := (Finset.card_biUnion hdisj).symm
    _ ≤ Fintype.card V := Finset.card_le_univ _

/-- If the minimum degree is at least `d > 0`, reachable vertices can be joined by a walk
of length strictly less than `3 * (Fintype.card V / d)`, with natural-number division. -/
theorem exists_short_walk_of_minDegree (J : SimpleGraph V) [DecidableRel J.Adj]
    {d : ℕ} (hd : 0 < d) (hdeg : d ≤ J.minDegree) {x y : V} (hxy : J.Reachable x y) :
    ∃ q : J.Walk x y, q.length < 3 * (Fintype.card V / d) := by
  obtain ⟨q, hq⟩ := hxy.exists_walk_length_eq_dist
  have hpack := geodesic_neighborhood_packing (fun v => hdeg.trans (J.minDegree_le_degree v)) q hq
  have hdiv := (Nat.le_div_iff_mul_le hd).2 hpack
  exact ⟨q, by omega⟩

/-- Scaled version of the short-walk bound for a preconnected graph on at most
`d * R` vertices. -/
theorem exists_short_walk_of_card_le_mul (J : SimpleGraph V) [DecidableRel J.Adj]
    (hJ : J.Preconnected) {d R : ℕ} (hd : 0 < d) (hdeg : d ≤ J.minDegree)
    (hcard : Fintype.card V ≤ d * R) (x y : V) :
    ∃ q : J.Walk x y, q.length ≤ 3 * R + 3 := by
  obtain ⟨q, hq⟩ := exists_short_walk_of_minDegree J hd hdeg (hJ x y)
  have hR : Fintype.card V / d ≤ R :=
    (Nat.div_le_div_right hcard).trans_eq (Nat.mul_div_cancel_left R hd)
  exact ⟨q, by omega⟩

end Erdos184.Core
