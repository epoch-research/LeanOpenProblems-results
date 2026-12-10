import Submission.Proof.Coherent128Defect

/-! # Restoring the lower endpoints of owner and target banks -/
namespace Erdos970.Research.Coherent128
open Real Filter Finset Owners128 Focus127 Supply126
open scoped Classical Topology
noncomputable section

/-- For a sufficiently large lower endpoint the difference between the two
boundary conventions is at most a single small reciprocal. -/
theorem closed_loss {z : Square} {f : ℚ} {X l u ε : ℝ} (xu : 0≤X^u) (ep : 0<ε) (far : ε⁻¹≤X^l) :
    recip (bad z f (interval (X^l) (X^u))) ≤ recip (bad z f (band X l u))+ε := by
  let B := bad z f (interval (X^l) (X^u)); let T := bad z f (band X l u)
  have tb : T ⊆ B := by
    intro p h; obtain ⟨hh,no⟩ := mem_bad.mp h; obtain ⟨pr,lo,hi⟩ := mem_band.mp hh
    exact mem_bad.mpr ⟨(mem_interval xu).mpr ⟨pr,lo.le,hi⟩,no⟩
  have atom {p : ℕ} (h : p ∈ B \ T) : (p:ℝ)=X^l := by
    obtain ⟨hb,nt⟩ := mem_sdiff.mp h; obtain ⟨hi,no⟩ := mem_bad.mp hb
    obtain ⟨pr,lo,up⟩ := (mem_interval xu).mp hi
    exact le_antisymm (le_of_not_gt fun gt => nt (mem_bad.mpr ⟨mem_band.mpr ⟨pr,gt,up⟩,no⟩)) lo
  have left : recip (B \ T) ≤ ε := by
    rcases (B \ T).eq_empty_or_nonempty with eq | ⟨p,hp⟩
    · simp [eq,recip,ep.le]
    · have sub : B \ T ⊆ {p} := fun q hq => mem_singleton.mpr (Nat.cast_inj.mp ((atom hq).trans (atom hp).symm))
      apply (recip_mono sub).trans; simpa only [recip,sum_singleton] using inv_le_of_inv_le₀ ep ((atom hp) ▸ far)
  linarith only [left,reciprocal_split tb]

end
end Erdos970.Research.Coherent128
