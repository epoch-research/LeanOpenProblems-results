import Submission.Erdos406SparseFourAux

/-!
# Unbounded obstructions from the four-unit sparse certificates

Every application of a finite table is justified either by modular periodicity
or by a separate symbolic stabilization lemma. Thus digit positions and
valuations in these statements are genuinely unbounded.
-/

set_option maxRecDepth 16384
set_option maxHeartbeats 0

namespace Erdos406SparseFourObstructions

open Erdos406Partial Erdos406PrefixCount Erdos406Progressions
open Erdos406SparseExponents Erdos406SparseCertificates Erdos406Normalized
open Erdos406SparseObstructions Erdos406SparseThree Erdos406SparseFourAux

/-- A positive-valuation exponent cannot have unit part `1+3q` if the
ternary digit sum of `q` is at most three. -/
theorem no_positive_sparse_three (v q : ℕ) (hv : 1 ≤ v)
    (hq : (Nat.digits 3 q).sum ≤ 3) :
    ¬ Cantor (4^(3^v*(1+3*q))) := by
  intro hc
  by_cases hvsmall : v ≤ 22
  · obtain ⟨i,hi,j,hj,k,hk,hrep⟩ := sparse_three_atoms 26 q hq
    obtain ⟨a,ha,b,hb,c,hc',hab,hbc,hsum⟩ :=
      sort_three_atoms 27 i j k (by omega) (by omega) (by omega)
    rw [hsum] at hrep
    have hpass := passing_of_cantor v 0 q (atom a+atom b+atom c) 27 (by omega)
      (by simpa using hrep) (by simpa using hc)
    have hfail := lowFour_table v a b c ⟨hv,hvsmall⟩ hc' hab hbc
    exact Bool.noConfusion (hpass.symm.trans hfail)
  · have hvlarge : 23 ≤ v := by omega
    obtain ⟨i,hi,j,hj,k,hk,hrep⟩ := sparse_three_atoms 23 q hq
    obtain ⟨a,ha,b,hb,c,hc',hab,hbc,hsum⟩ :=
      sort_three_atoms 24 i j k (by omega) (by omega) (by omega)
    rw [hsum] at hrep
    have hunit := one_add_three_congr (R := 24) (by omega) (by simpa using hrep)
    have heq := hunit.mul_left 73457824903
    have hgood := cantor_mod_pow (4^(3^v*(1+3*q)) / 3^(v+1)) 24
      (cantor_div_pow _ _ hc)
    rw [highFour_normalized v (1+3*q) hvlarge] at hgood
    rw [heq] at hgood
    have htrue := (good_iff _).mpr hgood
    have hfalse := highFour_table a b c hc' hab hbc
    exact Bool.noConfusion (htrue.symm.trans hfalse)

/-- At exponent offset one, every valuation at least two is excluded when
the remaining sparse part has digit sum at most two. -/
theorem no_shift_sparse_two (v q : ℕ) (hv : 2 ≤ v)
    (hq : (Nat.digits 3 q).sum ≤ 2) :
    ¬ Cantor (4^(1+3^v*(1+3*q))) := by
  intro hc
  by_cases hvsmall : v ≤ 9
  · obtain ⟨i,hi,j,hj,hrep⟩ := sparse_two_atoms 17 q hq
    obtain ⟨a,ha,b,hb,hab,hsum⟩ := sort_two_atoms 18 i j (by omega) (by omega)
    rw [hsum] at hrep
    have hpass := passing_of_cantor v 1 q (atom a+atom b) 18 (by omega)
      (by simpa using hrep) hc
    have hfail := lowShiftFour_table v a b ⟨hv,hvsmall⟩ hb hab
    exact Bool.noConfusion (hpass.symm.trans hfail)
  · have hvlarge : 10 ≤ v := by omega
    obtain ⟨i,hi,j,hj,hrep⟩ := sparse_two_atoms 10 q hq
    obtain ⟨a,ha,b,hb,hab,hsum⟩ := sort_two_atoms 11 i j (by omega) (by omega)
    rw [hsum] at hrep
    have hunit := one_add_three_congr (R := 11) (by omega) (by simpa using hrep)
    have heq := hunit.mul_left (4*101266)
    have hgood := cantor_mod_pow (4^(1+3^v*(1+3*q)) / 3^(v+1)) 11
      (cantor_div_pow _ _ hc)
    rw [highShiftFour_normalized v (1+3*q) hvlarge] at hgood
    rw [heq] at hgood
    have htrue := (good_iff _).mpr hgood
    have hfalse := highShiftFour_table a b hb hab
    exact Bool.noConfusion (htrue.symm.trans hfalse)

/-- At exponent offset four, every valuation at least two is excluded when
the remaining sparse part has digit sum at most one. -/
theorem no_offset_four_sparse_one (v q : ℕ) (hv : 2 ≤ v)
    (hq : (Nat.digits 3 q).sum ≤ 1) :
    ¬ Cantor (4^(4+3^v*(1+3*q))) := by
  intro hc
  by_cases hvsmall : v ≤ 6
  · obtain ⟨i,hi,hrep⟩ := sparse_one_atom 9 q hq
    have hpass := passing_of_cantor v 4 q (atom i) 10 (by omega)
      (by simpa using hrep) hc
    have hfail := lowOffsetFour_table v i ⟨hv,hvsmall⟩ (by omega)
    exact Bool.noConfusion (hpass.symm.trans hfail)
  · have hvlarge : 7 ≤ v := by omega
    obtain ⟨i,hi,hrep⟩ := sparse_one_atom 7 q hq
    have hunit := one_add_three_congr (R := 8) (by omega) (by simpa using hrep)
    have heq := hunit.mul_left (256*2851)
    have hgood := cantor_mod_pow (4^(4+3^v*(1+3*q)) / 3^(v+1)) 8
      (cantor_div_pow _ _ hc)
    rw [highOffsetFour_normalized v (1+3*q) hvlarge] at hgood
    rw [heq] at hgood
    have htrue := (good_iff _).mpr hgood
    have hfalse := highOffsetFour_table i (by omega)
    exact Bool.noConfusion (htrue.symm.trans hfalse)

#print axioms no_positive_sparse_three
#print axioms no_shift_sparse_two
#print axioms no_offset_four_sparse_one

end Erdos406SparseFourObstructions
