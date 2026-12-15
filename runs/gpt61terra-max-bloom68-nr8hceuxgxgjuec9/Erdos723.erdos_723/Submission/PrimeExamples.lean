import Submission.PrimePlane

/-! Concrete and infinite-family corollaries of the first-valuation obstruction. -/
open Configuration
namespace JointLattice.Examples
variable {P L : Type} [Membership P L] [Fintype P] [Fintype L]

/-- The general theorem excludes order 14 using p=7. -/
theorem no_order_fourteen (pp : ProjectivePlane P L) : pp.order ≠ 14 := by
  intro heq
  let : ProjectivePlane P L := pp
  apply no_plane_valuation_one (P := P) (L := L) 7 (by decide) (by decide)
  · rw [heq]; exact Or.inr (by decide)
  · rw [heq]; decide
  · rw [heq]; decide

/-- The odd order 21 is also excluded; n ≡ 1 mod 4. -/
theorem no_order_twenty_one (pp : ProjectivePlane P L) : pp.order ≠ 21 := by
  intro heq
  let : ProjectivePlane P L := pp
  apply no_plane_valuation_one (P := P) (L := L) 7 (by decide) (by decide)
  · rw [heq]; exact Or.inl (by decide)
  · rw [heq]; decide
  · rw [heq]; decide

/-- A second prime, not covered by the old p=3 result. -/
theorem no_order_twenty_two (pp : ProjectivePlane P L) : pp.order ≠ 22 := by
  intro heq
  let : ProjectivePlane P L := pp
  apply no_plane_valuation_one (P := P) (L := L) 11 (by decide) (by decide)
  · rw [heq]; exact Or.inr (by decide)
  · rw [heq]; decide
  · rw [heq]; decide

/-- This whole family has p=7 to exact exponent one and order 2 mod 4. -/
theorem no_order_seven_family (pp : ProjectivePlane P L) (k : ℕ) :
    pp.order ≠ 196*k + 14 := by
  intro heq
  let : ProjectivePlane P L := pp
  apply no_plane_valuation_one (P := P) (L := L) 7 (by decide) (by decide)
  · right; rw [heq]; omega
  · rw [heq]; omega
  · rw [heq]; norm_num; omega

def FinitePlaneExists (n : ℕ) : Prop :=
  ∃ (P L : Type) (mem : Membership P L) (_ : Fintype P) (_ : Fintype L)
    (pp : @ProjectivePlane P L mem), @ProjectivePlane.order P L mem pp = n

theorem no_finite_plane_seven_family (k : ℕ) : ¬ FinitePlaneExists (196*k+14) := by
  rintro ⟨P,L,mem,fp,fl,pp,heq⟩
  let : Membership P L := mem
  let : Fintype P := fp
  let : Fintype L := fl
  exact no_order_seven_family pp k heq

theorem infinitely_many_seven_family :
    Set.Infinite {n : ℕ | n % 4 = 2 ∧ 7 ∣ n ∧ ¬ 7^2 ∣ n ∧ ¬ FinitePlaneExists n} := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 196*k+14) ?_ ?_
  · intro a b h
    dsimp only at h
    omega
  · intro k
    refine ⟨?_, ?_, ?_, no_finite_plane_seven_family k⟩
    · omega
    · omega
    · norm_num; omega

end JointLattice.Examples
