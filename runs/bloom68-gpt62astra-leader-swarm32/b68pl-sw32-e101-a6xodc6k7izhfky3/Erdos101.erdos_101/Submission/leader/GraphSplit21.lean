import Submission.GeoSplit21

/-! Converting minimum degree into the diameter condition in the two-slab split. -/

namespace Erdos101.GeoSplit

variable {V : Type*} [Fintype V]

/-- A minimum `1/K` fraction of the vertices as neighbors at each vertex bounds
    every connected-component diameter, by disjoint neighborhoods on a geodesic. -/
theorem dist_le_three (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℕ)
    (hdeg : ∀ v, Fintype.card V ≤ K * (Finset.univ.filter (fun w => G.Adj v w)).card)
    {v w : V} (p : G.Reachable v w) : G.dist v w ≤ 3*K := by
  classical
  obtain ⟨q,hq⟩ := p.exists_walk_length_eq_dist
  by_contra! hbad
  let B := Finset.range (K+1)
  let vec := fun i => q.getVert (3*i)
  let N := fun i => Finset.univ.filter (G.Adj (vec i))
  have hv {i} (hi : i ∈ B) : G.dist v (vec i) = 3 * i := by
    have hd := SimpleGraph.length_eq_dist_of_subwalk hq (q.isSubwalk_take (3*i))
    rw [SimpleGraph.Walk.take_length] at hd
    have hile : i ≤ K := by simpa [B] using hi
    have h' : 3*i ≤ q.length := by omega
    simpa only [inf_eq_left.mpr h'] using hd.symm
  have hdj : (B : Set ℕ).PairwiseDisjoint N := by
    intro i hi j hj hij
    refine Finset.disjoint_left.mpr fun x hix hjx => ?_
    have a : G.Adj (vec i) x := (Finset.mem_filter.mp hix).2
    have b : G.Adj (vec j) x := (Finset.mem_filter.mp hjx).2
    have ha := a.diff_dist_adj (u := v)
    have hb := b.diff_dist_adj (u := v)
    rw [hv hi] at ha
    rw [hv hj] at hb
    omega
  have hsum : ∑ i ∈ B, (N i).card ≤ Fintype.card V := by
    rw [← Finset.card_biUnion hdj]
    exact Finset.card_le_univ _
  have htot : (K+1) * Fintype.card V ≤ K * Fintype.card V := calc
    (K+1) * Fintype.card V = ∑ _i ∈ B, Fintype.card V := by simp [B]
    _ ≤ ∑ i ∈ B, K*(N i).card := Finset.sum_le_sum (fun i _ => hdeg (vec i))
    _ = K * ∑ i ∈ B, (N i).card := by rw [Finset.mul_sum]
    _ ≤ K * Fintype.card V := Nat.mul_le_mul_left _ hsum
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  rw [Nat.add_mul, one_mul] at htot
  omega

namespace System

variable {E : Type*} (S : System V E)









end System
end Erdos101.GeoSplit
