import Submission.Erdos672FourCubicCompositeResidues

/-!
# A survivor of the combined factor, residue, and size conditions

The displayed values do **not** claim to satisfy the simultaneous square
system. They show that the listed necessary conditions, even together with the
previous fixed-character sieve and quotient congruence, are consistent.
-/
namespace Erdos672FourCubicSieveSurvivor
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Concrete coprime nontrivial factorizations, numerical bounds, the
previous quotient/character restrictions, and the new full-factor roots. -/
theorem combined_necessary_conditions_survive :
    (7439:ℕ)=43*173 ∧ Nat.Coprime 43 173 ∧
    (392705:ℕ)=5*78541 ∧ Nat.Coprime 5 78541 ∧
    Nat.Coprime 7439 392705 ∧ ¬2∣(7439:ℕ) ∧ ¬3∣(392705:ℕ) ∧
    7439≤(7439:ℕ) ∧ 17712≤(392705:ℕ) ∧
    50*7439<21*(392705:ℕ) ∧ 392705<3*(7439:ℕ)^2 ∧
    (7439:ZMod 3)=2 ∧ (392705:ZMod 3)=2 ∧
    (7439:ZMod 15561)^3=(392705:ZMod 15561)^3 ∧
    (7439:ZMod 7)^3= -1 ∧ (392705:ZMod 7)^3= -1 ∧
    (7439:ZMod 13)^6=1 ∧ (392705:ZMod 13)^6=1 ∧
    (7439:ZMod 19)^9= -1 ∧ (392705:ZMod 19)^9= -1 ∧
    ((7439:ZMod 31)^15=0 ∨ (7439:ZMod 31)^15= -1) ∧
    ((7439:ZMod 43)^21=0 ∨ (7439:ZMod 43)^21= -1) ∧
    (7439:ZMod 61)^30=1 ∧
    ((392705:ZMod 67)^33=0 ∨ (392705:ZMod 67)^33= -1) ∧
    (392705:ZMod 79)^39= -1 ∧ (392705:ZMod 97)^48=1 ∧
    ((7439:ZMod 109)^54=0 ∨ (7439:ZMod 109)^54=1) ∧
    ((7439:ZMod 229)^114=0 ∨ (7439:ZMod 229)^114=1) ∧
    (161:ZMod 7439)^3=2 ∧ (2:ZMod 5)^3=3 ∧
    (11702:ZMod 78541)^3=6 := by
  repeat' apply And.intro
  all_goals decide

theorem combined_divisor_root_conditions_survive :
    (∀ r : ℕ, r∣7439 → ∃ x : ZMod r, x^3=2) ∧
    (∀ r : ℕ, r∣5 → ∃ x : ZMod r, x^3=3) ∧
    (∀ r : ℕ, r∣78541 → ∃ x : ZMod r, x^3=6) := by
  refine ⟨?_,?_,?_⟩
  · exact Erdos672FourCubicReciprocity.root_at_divisor 7439 2 3
      ⟨161,by decide⟩
  · exact Erdos672FourCubicReciprocity.root_at_divisor 5 3 3
      ⟨2,by decide⟩
  · exact Erdos672FourCubicReciprocity.root_at_divisor 78541 6 3
      ⟨11702,by decide⟩

#print axioms combined_necessary_conditions_survive
#print axioms combined_divisor_root_conditions_survive
end Erdos672FourCubicSieveSurvivor
