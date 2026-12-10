import FormalConjecturesUtil

/-! # Packing closed neighborhoods along a shortest walk

This estimate only needs reachability of the two endpoints. All degrees and
closed neighborhoods are in the graph in which the distance is measured.
-/

open SimpleGraph
open scoped Classical

namespace EG184Work.Tolerant184

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V}

/-- Indices `0,3,6,…` on a geodesic have disjoint closed neighborhoods. -/
theorem geodesic_packing (p : G.Walk x y) (hp : p.length = G.dist x y)
    (d : ℕ) (hd : ∀ v, d ≤ G.degree v) :
    (p.length / 3 + 1) * (d + 1) ≤ Fintype.card V := by
  classical
  let I := Finset.range (p.length / 3 + 1)
  let center (i : ℕ) := p.getVert (3 * i)
  let ball (i : ℕ) := insert (center i) (G.neighborFinset (center i))
  have hradius (i) (hi : i ∈ I) : G.dist x (center i) = 3 * i := by
    have hi' := Finset.mem_range.mp hi
    have hle : 3 * i ≤ p.length := by omega
    simpa only [center, Walk.take_length, min_eq_left hle] using
      (length_eq_dist_of_subwalk hp (p.isSubwalk_take (3 * i))).symm
  have hband (i) (hi : i ∈ I) (w) (hw : w ∈ ball i) :
      G.dist x w ≤ 3*i + 1 ∧ 3*i ≤ G.dist x w + 1 := by
    have h := hradius i hi
    rcases Finset.mem_insert.mp hw with rfl | hw
    · omega
    have h' := ((G.mem_neighborFinset ..).mp hw).diff_dist_adj (u := x)
    omega
  have hdis : (I : Set ℕ).PairwiseDisjoint ball := by
    intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro w hwi hwj
    have h₁ := hband i hi w hwi
    have h₂ := hband j hj w hwj
    omega
  have hsize (i : ℕ) : d + 1 ≤ (ball i).card := by
    simpa only [ball, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self _),
      card_neighborFinset_eq_degree] using Nat.add_le_add_right (hd (center i)) 1
  calc
    _ = ∑ _i ∈ I, (d + 1) := by simp [I]
    _ ≤ ∑ i ∈ I, (ball i).card := Finset.sum_le_sum fun i _ ↦ hsize i
    _ = (I.biUnion ball).card := (Finset.card_biUnion hdis).symm
    _ ≤ _ := Finset.card_le_univ _

/-- Division-free strict distance bound, including when the endpoints coincide. -/
theorem dist_mul_succ_lt (hr : G.Reachable x y) (d : ℕ) (hd : ∀ v, d ≤ G.degree v) :
    G.dist x y * (d + 1) < 3 * Fintype.card V := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  rw [← hp]
  calc
    _ < (3 * (p.length / 3 + 1)) * (d + 1) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    _ = 3 * ((p.length / 3 + 1) * (d + 1)) := Nat.mul_assoc ..
    _ ≤ _ := Nat.mul_le_mul_left 3 (geodesic_packing p hp d hd)

/-- If the surviving degrees are at least the *fraction* `a/3` (not its floor),
then the distance is strictly less than `9*|V|/a` in cross-multiplied form. -/
theorem dist_mul_lt_of_third_degree (hr : G.Reachable x y) {a : ℕ}
    (hd : ∀ v, a ≤ 3 * G.degree v) : G.dist x y * a < 9 * Fintype.card V := by
  let d := (a + 2) / 3
  have hd' (v) : d ≤ G.degree v := by dsimp [d]; have := hd v; omega
  have h := dist_mul_succ_lt hr d hd'
  calc
    _ ≤ G.dist x y * (3 * (d + 1)) := Nat.mul_le_mul_left _ (by dsimp [d]; omega)
    _ = 3 * (G.dist x y * (d + 1)) := by ring
    _ < 3 * (3 * Fintype.card V) := Nat.mul_lt_mul_of_pos_left h (by decide)
    _ = _ := by ring

end EG184Work.Tolerant184
