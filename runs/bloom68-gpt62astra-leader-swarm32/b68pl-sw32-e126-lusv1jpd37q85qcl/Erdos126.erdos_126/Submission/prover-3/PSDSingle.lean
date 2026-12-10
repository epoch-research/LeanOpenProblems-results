import Submission.Basic

/-! # Signed counts at one congruence level -/

namespace Erdos126

/-- With a key on every vertex, compare pairs in the same key to pairs with opposite keys.
For the complete square this difference is one half of a sum of squares of differences of
fiber sizes. -/
theorem single_level_nonneg {α ι : Type*} [DecidableEq ι] (B : Finset α)
    (f : α → ι) (flip : ι → ι) (hflip : Function.Involutive flip) :
    0 ≤ ∑ a ∈ B, ∑ b ∈ B, ((if f a = f b then (1:ℝ) else 0) -
      (if f a = flip (f b) then (1:ℝ) else 0)) := by
  classical
  let E := B.image f ∪ (B.image f).image flip
  have hE : ∀ a ∈ B, f a ∈ E := fun a ha => Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)
  have hcl (i : ι) (hi : i ∈ E) : flip i ∈ E := by
    rcases Finset.mem_union.mp hi with hi | hi
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_union_left _ (by rwa [hflip])
  have hperm (G : ι → ℝ) : ∑ i ∈ E, G (flip i) = ∑ i ∈ E, G i := by
    exact Finset.sum_bij' (fun i _ ↦ flip i) (fun i _ ↦ flip i) hcl hcl
      (fun i _ ↦ hflip i) (fun i _ ↦ hflip i) (fun _ _ ↦ rfl)
  let c (i : ι) : ℝ := (B.filter (fun b => f b = i)).card
  have hsum (G : ι → ℝ) : ∑ a ∈ B, G (f a) = ∑ i ∈ E, c i * G i := by
    simpa [c] using (Finset.sum_fiberwise_of_maps_to' hE G).symm
  have heqs (x y : ι) : x = flip y ↔ y = flip x := by
    rw [← hflip.eq_iff, eq_comm]
  have hrow (a : α) : (∑ b ∈ B, ((if f a = f b then (1:ℝ) else 0) -
      (if f a = flip (f b) then (1:ℝ) else 0))) = c (f a) - c (flip (f a)) := by
    rw [Finset.sum_sub_distrib]
    congr 1
    · simp [Finset.sum_boole, c, eq_comm]
    · simp_rw [heqs (f a)]
      exact Finset.sum_boole _ B
  simp_rw [hrow]
  rw [hsum (fun i => c i - c (flip i))]
  have hsq : 0 ≤ ∑ i ∈ E, (c i-c (flip i))^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hid (i : ι) : (c i - c (flip i))^2 =
      2*(c i * (c i - c (flip i))) + (c (flip i))^2 - (c i)^2 := by ring
  simp_rw [hid, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsq
  rw [hperm (fun i ↦ (c i)^2)] at hsq
  linarith

/-- Discarding the diagonal from one level of the signed count loses at most `B.card`. -/
theorem single_level_deficit {α ι : Type*} [DecidableEq ι] (B : Finset α)
    (f : α → ι) (flip : ι → ι) (hflip : Function.Involutive flip) :
    -(B.card : ℝ) ≤ ∑ z ∈ B.offDiag, ((if f z.1 = f z.2 then (1:ℝ) else 0) -
      (if f z.1 = flip (f z.2) then (1:ℝ) else 0)) := by
  classical
  let K (z : α × α) : ℝ := (if f z.1 = f z.2 then 1 else 0) -
      (if f z.1 = flip (f z.2) then 1 else 0)
  have hsum : 0 ≤ ∑ z ∈ B ×ˢ B, K z := by
    rw [Finset.sum_product]; exact single_level_nonneg B f flip hflip
  have hdiag : (∑ z ∈ B.diag, K z) ≤ B.card := calc
    _ ≤ ∑ _z ∈ B.diag, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      dsimp [K]; split_ifs <;> norm_num
    _ = _ := by simp
  rw [← Finset.diag_union_offDiag B, Finset.sum_union (Finset.disjoint_diag_offDiag B)] at hsum
  change -(B.card : ℝ) ≤ ∑ z ∈ B.offDiag, K z
  linarith

end Erdos126
