import Submission.E101.Additive.SamplerRestriction

/-! # Single-sum restriction on actual assigned rows

Run the sampler restriction at `t=1`, with the *same* sum list both
times. This uses `DenseSums` only for a genuine restricted sum graph. The
pinned reflected translate bounds the right **self**-difference too. Only
a nonzero scalar on a single bank is removed from a cardinality bound.
There is no estimate here for the unweighted *mixed* difference.
-/
namespace E101.Bridge.Direction
open Finset Function Terminal.Sampler
open scoped Classical Pointwise
noncomputable section
variable {ι V : Type*} [AddCommGroup V] [Module ℝ V]

private theorem scaled_diff_le (S U : Finset V) {t : ℝ} (ht : t ≠ 0) (sub : ∀ a ∈ S, t • a ∈ U) :
    (S-S).card ≤ (U-U).card := by
  apply card_le_card_of_injOn (t • ·) _ (smul_right_injective V ht).injOn
  intro x hx; obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hx
  change t • (a-b) ∈ U-U; rw [smul_sub]; exact sub_mem_sub (sub _ ha) (sub _ hb)

/-- On a dense subset of the same indexed rows the two unscaled input
banks have linear self-differences. The constant is independent of both
scalars and of the dimension of the name space. -/
theorem restrict_one_sum (P : Finset ι) (a b : ι → V) {α β : ℝ} (ha : α ≠ 0) (hb : β ≠ 0)
    {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (mass : n*n ≤ k*P.card)
    (asz : (P.image a).card ≤ n) (bsz : (P.image b).card ≤ n)
    (csz : (P.image fun i => α • a i + β • b i).card ≤ n)
    (pair : (P : Set ι).InjOn fun i => (a i,b i)) :
    ∃ Q ⊆ P, n*n ≤ restrictionCost k*Q.card ∧
      (Q.image a - Q.image a).card ≤ restrictionCost k*n ∧
      (Q.image b - Q.image b).card ≤ restrictionCost k*n := by
  let u i := α • a i
  let v i := β • b i
  let edge i := (u i,v i)
  let sums := P.image fun i => u i + v i
  have inj : (P : Set ι).InjOn edge := fun i hi j hj he => pair hi hj
    (Prod.ext ((smul_right_inj ha).mp (congrArg Prod.fst he)) ((smul_right_inj hb).mp (congrArg Prod.snd he)))
  let T : Table V 1 k n := {
    A := P.image u, B := P.image v, C := sums, D := sums, cells := P.image edge
    sizeA := by change (P.image ((α • ·) ∘ a)).card ≤ n; rw [←image_image]; exact card_image_le.trans asz
    sizeB := by change (P.image ((β • ·) ∘ b)).card ≤ n; rw [←image_image]; exact card_image_le.trans bsz
    sizeC := csz, sizeD := csz
    banks := by intro w hw; obtain ⟨i,hi,rfl⟩ := mem_image.mp hw; exact mk_mem_product (mem_image_of_mem _ hi) (mem_image_of_mem _ hi)
    laws := by intro w hw; obtain ⟨i,hi,rfl⟩ := mem_image.mp hw; rw [one_smul]; exact ⟨mem_image_of_mem _ hi,mem_image_of_mem _ hi⟩
    mass := (card_image_of_injOn inj).symm ▸ mass }
  obtain ⟨U,Z,c,_,uu,_,_,_,ud,pin,edges⟩ := restrict_table T hk hn
  let Q := P.filter fun i => u i ∈ U ∧ v i ∈ Z
  have Usize := (card_le_card uu).trans T.sizeA
  have ud' := ud.trans (Nat.mul_le_mul_left (restrictionCost k) Usize)
  have sub : (U ×ˢ Z).filter (· ∈ T.cells) ⊆ Q.image edge := by
    intro w hw; obtain ⟨h,h'⟩ := mem_filter.mp hw; obtain ⟨i,hi,rfl⟩ := mem_image.mp h'
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hi,mem_product.mp h⟩)
  refine ⟨Q,filter_subset ..,edges.trans (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_image_le)),?_,?_⟩
  · apply le_trans (scaled_diff_le _ U ha ?_) ud'; rintro _ h; obtain ⟨i,hi,rfl⟩ := mem_image.mp h; exact (mem_filter.mp hi).2.1
  · apply le_trans (scaled_diff_le _ Z hb ?_) _
    · rintro _ h; obtain ⟨i,hi,rfl⟩ := mem_image.mp h; exact (mem_filter.mp hi).2.2
    · apply le_trans (card_le_card (s := Z-Z) (t := U-U) ?_) ud'
      intro x hx; obtain ⟨i,hi,j,hj,rfl⟩ := mem_sub.mp hx
      have h := sub_mem_sub (pin j hj).1 (pin i hi).1
      simpa only [sub_sub_sub_cancel_left] using h

end
end E101.Bridge.Direction
