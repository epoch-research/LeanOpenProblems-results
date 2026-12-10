import Submission.PlaneSign
import Submission.FoldVisits
import Submission.PairedReach

/-! The folded-star reach bound with no unary sign-budget hypothesis. -/
namespace Erdos104.PairedReach
noncomputable section

theorem signBounds : SignBounds where
  plane := by
    intro J iJ q I iI x _ hi
    exact PlaneSign.plane x q hi
  curve := by
    intro J iJ q f hf I iI x hz hi
    exact PlaneSign.curve x q f hf hz hi

private theorem patterns_eq_profiles {ι : Type*} (S : Finset ι) (b c : ι → Pt)
    (A B : FoldRoster.Bank) : FoldVisits.patterns S b c A B = profiles S b c A.Q B.Q := by
  ext v
  simp only [FoldVisits.patterns, profiles, Finset.mem_image]
  rfl

theorem actual {ι : Type*} (E : Finset ι) (b c : ι → Pt) (a g : Pt)
    (hf : ∀ e ∈ E, FoldGeometry.Fold a g (b e) (c e))
    (hb : ∀ e ∈ E, a ≠ b e ∧ g ≠ b e) (hc : ∀ e ∈ E, a ≠ c e ∧ g ≠ c e) :
    FoldVisits.Signs E b c visitBound where
  plane S hS A B := by
    rw [patterns_eq_profiles]
    exact plane signBounds S b c a g A.Q B.Q (fun e he => hf e (hS he))
      (fun e he => (hb e (hS he)).1) (fun e he => (hb e (hS he)).2)
  left S hS f hirr hz A B := by
    rw [patterns_eq_profiles]
    exact left signBounds S b c a g A.Q B.Q (fun e he => hf e (hS he))
      (fun e he => (hb e (hS he)).1) (fun e he => (hb e (hS he)).2) f hirr hz
  right S hS f hirr hz A B := by
    rw [patterns_eq_profiles]
    exact right signBounds S b c a g A.Q B.Q (fun e he => hf e (hS he))
      (fun e he => (hc e (hS he)).1) (fun e he => (hc e (hS he)).2) f hirr hz

end
end Erdos104.PairedReach