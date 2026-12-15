import Submission.Erdos406SparseThree
import Submission.Erdos406SparseFourCert1
import Submission.Erdos406SparseFourCert2
import Submission.Erdos406SparseFourCert3
import Submission.Erdos406SparseFourCert4
import Submission.Erdos406SparseFourCert5
import Submission.Erdos406SparseFourCert6
import Submission.Erdos406SparseFourCertTail

/-!
# Sparse ternary sums and checked tables

Three-summand normal forms and explicitly sorted residue representatives let
finite modular certificates cover arbitrarily high positions of sparse digits.
-/

set_option maxRecDepth 16384
set_option maxHeartbeats 0

namespace Erdos406SparseFourAux

open Erdos406Partial Erdos406PrefixCount Erdos406Progressions
open Erdos406SparseExponents Erdos406SparseCertificates Erdos406Normalized
open Erdos406SparseObstructions Erdos406SparseThree
open Erdos406SparseFourDefs Erdos406SparseFourCertificates

/-- A ternary digit sum at most three is a sum of at most three powers of 3. -/
theorem ternary_sum_le_three (n : ℕ) (hpop : (Nat.digits 3 n).sum ≤ 3) :
    n = 0 ∨ (∃ k, n=3^k) ∨ (∃ a b, n=3^a+3^b) ∨
      (∃ a b c, n=3^a+3^b+3^c) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Or.inl rfl
    · have hdigits : Nat.digits 3 n = (n%3) :: Nat.digits 3 (n/3) :=
        Nat.digits_def' (by decide) hn
      have hsum : n%3 + (Nat.digits 3 (n/3)).sum ≤ 3 := by
        simpa [hdigits] using hpop
      have hmod : n%3 < 3 := Nat.mod_lt _ (by decide)
      have hdecomp : n = n%3 + 3*(n/3) := (Nat.mod_add_div n 3).symm
      interval_cases hrem : n%3
      · have hlt : n/3 < n := Nat.div_lt_self hn (by decide)
        have htail : (Nat.digits 3 (n/3)).sum ≤ 3 := by omega
        rcases ih (n/3) hlt htail with hz | ⟨k,hk⟩ | ⟨a,b,hab⟩ | ⟨a,b,c,habc⟩
        · omega
        · right; left
          refine ⟨k+1, ?_⟩
          rw [hdecomp, hk, pow_succ]
          ring
        · right; right; left
          refine ⟨a+1,b+1, ?_⟩
          rw [hdecomp, hab, pow_succ, pow_succ]
          ring
        · right; right; right
          refine ⟨a+1,b+1,c+1, ?_⟩
          rw [hdecomp, habc, pow_succ, pow_succ, pow_succ]
          ring
      · have htail : (Nat.digits 3 (n/3)).sum ≤ 2 := by omega
        rcases ternary_sum_le_two (n/3) htail with hz | ⟨k,hk⟩ | ⟨a,b,hab⟩
        · right; left
          refine ⟨0, ?_⟩
          simp only [pow_zero]
          omega
        · right; right; left
          refine ⟨0,k+1, ?_⟩
          rw [hk] at hdecomp
          rw [hdecomp, pow_zero, pow_succ]
          ring
        · right; right; right
          refine ⟨0,a+1,b+1, ?_⟩
          rw [hab] at hdecomp
          rw [hdecomp, pow_zero, pow_succ, pow_succ]
          ring
      · have htail : (Nat.digits 3 (n/3)).sum ≤ 1 := by omega
        rcases ternary_sum_le_one (n/3) htail with hz | ⟨k,hk⟩
        · right; right; left
          refine ⟨0,0, ?_⟩
          simp only [pow_zero]
          omega
        · right; right; right
          refine ⟨0,0,k+1, ?_⟩
          rw [hk] at hdecomp
          rw [hdecomp, pow_zero, pow_succ]
          ring

lemma sparse_three_atoms (R q : ℕ) (hq : (Nat.digits 3 q).sum ≤ 3) :
    ∃ i < R+1, ∃ j < R+1, ∃ k < R+1,
      q ≡ atom i + atom j + atom k [MOD 3^R] := by
  rcases ternary_sum_le_three q hq with rfl | ⟨a,rfl⟩ | ⟨a,b,rfl⟩ | ⟨a,b,c,rfl⟩
  · refine ⟨0, by omega, 0, by omega, 0, by omega, ?_⟩
    simp [atom, Nat.ModEq.refl]
  · refine ⟨atomIndex R a, atomIndex_lt R a, 0, by omega, 0, by omega, ?_⟩
    simpa [atom] using power_modEq_atom R a
  · refine ⟨atomIndex R a, atomIndex_lt R a, atomIndex R b, atomIndex_lt R b,
      0, by omega, ?_⟩
    simpa [atom] using (power_modEq_atom R a).add (power_modEq_atom R b)
  · exact ⟨atomIndex R a, atomIndex_lt R a, atomIndex R b, atomIndex_lt R b,
      atomIndex R c, atomIndex_lt R c,
      ((power_modEq_atom R a).add (power_modEq_atom R b)).add (power_modEq_atom R c)⟩

lemma sort_two_atoms (R i j : ℕ) (hi : i < R) (hj : j < R) :
    ∃ a < R, ∃ b < R, a ≤ b ∧ atom i+atom j = atom a+atom b := by
  rcases le_total i j with hij | hji
  · exact ⟨i,hi,j,hj,hij,rfl⟩
  · exact ⟨j,hj,i,hi,hji,by ac_rfl⟩

lemma sort_three_atoms (R i j k : ℕ) (hi : i < R) (hj : j < R) (hk : k < R) :
    ∃ a < R, ∃ b < R, ∃ c < R, a ≤ b ∧ b ≤ c ∧
      atom i+atom j+atom k = atom a+atom b+atom c := by
  rcases le_total i j with hij | hji
  · rcases le_total j k with hjk | hkj
    · exact ⟨i,hi,j,hj,k,hk,hij,hjk,rfl⟩
    · rcases le_total i k with hik | hki
      · exact ⟨i,hi,k,hk,j,hj,hik,hkj,by ac_rfl⟩
      · exact ⟨k,hk,i,hi,j,hj,hki,hij,by ac_rfl⟩
  · rcases le_total i k with hik | hki
    · exact ⟨j,hj,i,hi,k,hk,hji,hik,by ac_rfl⟩
    · rcases le_total j k with hjk | hkj
      · exact ⟨j,hj,k,hk,i,hi,hjk,hki,by ac_rfl⟩
      · exact ⟨k,hk,j,hj,i,hi,hkj,hji,by ac_rfl⟩

lemma lowFour_table (v i j k : ℕ) (hv : 1 ≤ v ∧ v ≤ 22)
    (hk : k < 27) (hij : i ≤ j) (hjk : j ≤ k) :
    passing v 0 (atom i+atom j+atom k) 27 = false := by
  have htable : lowFour v = true := by
    obtain ⟨hlo,hhi⟩ := hv
    interval_cases v
    · exact lowFour_1
    · exact lowFour_2
    · exact lowFour_3
    · exact lowFour_4
    · exact lowFour_5
    · exact lowFour_6
    · exact lowFour_7
    · exact lowFour_8
    · exact lowFour_9
    · exact lowFour_10
    · exact lowFour_11
    · exact lowFour_12
    · exact lowFour_13
    · exact lowFour_14
    · exact lowFour_15
    · exact lowFour_16
    · exact lowFour_17
    · exact lowFour_18
    · exact lowFour_19
    · exact lowFour_20
    · exact lowFour_21
    · exact lowFour_22
  have hkrow := (List.all_eq_true.mp htable) k (List.mem_range.mpr hk)
  have hjrow := (List.all_eq_true.mp hkrow) j (List.mem_range.mpr (by omega))
  have hicell := (List.all_eq_true.mp hjrow) i (List.mem_range.mpr (by omega))
  simpa only [Bool.not_eq_true'] using hicell

lemma highFour_table (i j k : ℕ) (hk : k < 24) (hij : i ≤ j) (hjk : j ≤ k) :
    good ((73457824903*(1+3*(atom i+atom j+atom k))) % 3^24) = false := by
  have hkrow := (List.all_eq_true.mp highFour_checked) k (List.mem_range.mpr hk)
  have hjrow := (List.all_eq_true.mp hkrow) j (List.mem_range.mpr (by omega))
  have hicell := (List.all_eq_true.mp hjrow) i (List.mem_range.mpr (by omega))
  simpa only [Bool.not_eq_true'] using hicell

lemma lowShiftFour_table (v i j : ℕ) (hv : 2 ≤ v ∧ v ≤ 9)
    (hj : j < 18) (hij : i ≤ j) : passing v 1 (atom i+atom j) 18 = false := by
  have htable : lowShiftFour v = true := by
    obtain ⟨hlo,hhi⟩ := hv
    interval_cases v
    · exact lowShiftFour_2
    · exact lowShiftFour_3
    · exact lowShiftFour_4
    · exact lowShiftFour_5
    · exact lowShiftFour_6
    · exact lowShiftFour_7
    · exact lowShiftFour_8
    · exact lowShiftFour_9
  have hjrow := (List.all_eq_true.mp htable) j (List.mem_range.mpr hj)
  have hicell := (List.all_eq_true.mp hjrow) i (List.mem_range.mpr (by omega))
  simpa only [Bool.not_eq_true'] using hicell

lemma highShiftFour_table (i j : ℕ) (hj : j < 11) (hij : i ≤ j) :
    good ((4*101266*(1+3*(atom i+atom j))) % 3^11) = false := by
  have hjrow := (List.all_eq_true.mp highShiftFour_checked) j (List.mem_range.mpr hj)
  have hicell := (List.all_eq_true.mp hjrow) i (List.mem_range.mpr (by omega))
  simpa only [Bool.not_eq_true'] using hicell

lemma lowOffsetFour_table (v i : ℕ) (hv : 2 ≤ v ∧ v ≤ 6) (hi : i < 10) :
    passing v 4 (atom i) 10 = false := by
  have htable : lowOffsetFour v = true := by
    obtain ⟨hlo,hhi⟩ := hv
    interval_cases v
    · exact lowOffsetFour_2
    · exact lowOffsetFour_3
    · exact lowOffsetFour_4
    · exact lowOffsetFour_5
    · exact lowOffsetFour_6
  have hicell := (List.all_eq_true.mp htable) i (List.mem_range.mpr hi)
  simpa only [Bool.not_eq_true'] using hicell

lemma highOffsetFour_table (i : ℕ) (hi : i < 8) :
    good ((256*2851*(1+3*atom i)) % 3^8) = false := by
  have hicell := (List.all_eq_true.mp highOffsetFour_checked) i (List.mem_range.mpr hi)
  simpa only [Bool.not_eq_true'] using hicell

lemma Q23_checked : Q 23 % 3^24 = 73457824903 := by
  rw [Q_mod_powMod]
  exact normalized_modulus_24

lemma Q10_checked : Q 10 % 3^11 = 101266 := by
  rw [Q_mod_powMod]
  exact normalized_modulus_11

/-- Stabilized high-valuation quotient at the depth used by the larger table. -/
lemma highFour_normalized (v u : ℕ) (hv : 23 ≤ v) :
    (4^(3^v*u) / 3^(v+1)) % 3^24 = (73457824903*u) % 3^24 := by
  have h := normalized_quotient v u 0 24 (by omega) (by simpa using three_pow_gt_one v)
  have hstable := Q_stable 24 23 v (by omega) hv
  have hconst : Q 23 ≡ 73457824903 [MOD 3^24] := by
    change Q 23 % 3^24 = 73457824903 % 3^24
    rw [Q23_checked]
    decide
  have hm := (hstable.trans hconst).mul_right u
  simp only [pow_zero, one_mul, zero_add] at h
  exact h.trans hm

lemma highShiftFour_normalized (v u : ℕ) (hv : 10 ≤ v) :
    (4^(1+3^v*u) / 3^(v+1)) % 3^11 = (4*101266*u) % 3^11 := by
  have h := normalized_quotient v u 1 11 (by omega) (four_lt_three_pow v (by omega))
  have hstable := Q_stable 11 10 v (by omega) hv
  have hconst : Q 10 ≡ 101266 [MOD 3^11] := by
    change Q 10 % 3^11 = 101266 % 3^11
    rw [Q10_checked]
    decide
  have hm := ((hstable.trans hconst).mul_right u).mul_left 4
  simp only [pow_one] at h
  calc
    _ = (4*(Q v*u)) % 3^11 := h
    _ = (4*(101266*u)) % 3^11 := hm
    _ = _ := by rw [mul_assoc]

lemma highOffsetFour_normalized (v u : ℕ) (hv : 7 ≤ v) :
    (4^(4+3^v*u) / 3^(v+1)) % 3^8 = (256*2851*u) % 3^8 := by
  have hsmall : 4^4 < 3^(v+1) := by
    have h := Nat.pow_le_pow_right (n := 3) (by decide) (show 6 ≤ v+1 by omega)
    norm_num at h ⊢
    omega
  have h := normalized_quotient v u 4 8 (by omega) hsmall
  have hstable := Q_stable 8 7 v (by omega) hv
  have hconst : Q 7 ≡ 2851 [MOD 3^8] := by
    change Q 7 % 3^8 = 2851 % 3^8
    rw [Q7_checked]
    decide
  have hm := ((hstable.trans hconst).mul_right u).mul_left 256
  norm_num only at h
  calc
    _ = (256*(Q v*u)) % 3^8 := h
    _ = (256*(2851*u)) % 3^8 := hm
    _ = _ := by rw [mul_assoc]

#print axioms ternary_sum_le_three
#print axioms highFour_normalized
#print axioms highShiftFour_normalized
#print axioms highOffsetFour_normalized

end Erdos406SparseFourAux
