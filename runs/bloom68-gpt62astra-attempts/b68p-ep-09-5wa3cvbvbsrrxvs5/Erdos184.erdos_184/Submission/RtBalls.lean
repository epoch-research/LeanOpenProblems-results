import Submission.Interfaces

/-! A diameter bound from disjoint closed neighborhoods along a geodesic. -/
namespace EG.Rt
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

/-- One ball for every third position. The lower degree bound is real-valued. -/
theorem pack_balls {H : SimpleGraph V} {a b : V} (p : H.Walk a b)
    (hp : p.length = H.dist a b) {d : ℝ} (hd : 0 ≤ d) (hdeg : ∀ v, d ≤ H.degree v) :
    (p.length : ℝ) * d ≤ 3 * Fintype.card V := by
  classical
  let T := range (p.length / 3 + 1)
  let c := fun k => p.getVert (3*k)
  let B := fun k => insert (c k) (H.neighborFinset (c k))
  have center (k : ℕ) (hk : k ∈ T) : H.dist a (c k) = 3*k := by
    have hk' : k < p.length / 3 + 1 := mem_range.mp hk
    have h := length_eq_dist_of_subwalk hp (p.isSubwalk_take (3*k))
    simpa [c, min_eq_left (by omega : 3*k ≤ p.length)] using h.symm
  have near (k : ℕ) (hk : k ∈ T) (z : V) (hz : z ∈ B k) :
      H.dist a z ≤ 3*k+1 ∧ 3*k ≤ H.dist a z + 1 := by
    rcases mem_insert.mp hz with rfl | hn
    · rw [center k hk]; omega
    · have h := ((H.mem_neighborFinset _ _).mp hn).diff_dist_adj (u := a)
      rw [center k hk] at h
      omega
  have dis : (T : Set ℕ).PairwiseDisjoint B := by
    intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro z hz₁ hz₂
    have := near i hi z hz₁
    have := near j hj z hz₂
    omega
  have sizes (k : ℕ) : d ≤ ((B k).card : ℝ) := (hdeg _).trans (by
    exact_mod_cast card_le_card (subset_insert (c k) (H.neighborFinset (c k))))
  have room : (T.card : ℝ) * d ≤ Fintype.card V := calc
    _ = ∑ _ ∈ T, d := by simp
    _ ≤ ∑ k ∈ T, ((B k).card : ℝ) := sum_le_sum fun k _ => sizes k
    _ = ((T.biUnion B).card : ℝ) := by rw [card_biUnion dis, Nat.cast_sum]
    _ ≤ _ := by exact_mod_cast card_le_univ _
  have ht : p.length ≤ 3*T.card := by simp only [T, card_range]; omega
  have ht' : (p.length : ℝ) ≤ 3*T.card := by exact_mod_cast ht
  linarith only [mul_le_mul_of_nonneg_right ht' hd, room]

end
end EG.Rt
