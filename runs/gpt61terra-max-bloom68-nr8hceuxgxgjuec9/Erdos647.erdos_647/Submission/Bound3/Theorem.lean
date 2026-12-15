import Submission.Bound3.Groups.G000
import Submission.Bound3.Groups.G001
import Submission.Bound3.Groups.G002
import Submission.Bound3.Groups.G003
import Submission.Bound3.Groups.G004
import Submission.Bound3.Groups.G005
import Submission.Bound3.Groups.G006
import Submission.Bound3.Groups.G007
import Submission.Bound3.Groups.G008
import Submission.Bound3.Groups.G009
import Submission.Bound3.Groups.G010
import Submission.Bound3.Groups.G011
import Submission.Bound3.Groups.G012
import Submission.Bound3.Groups.G013
import Submission.Bound3.Groups.G014
import Submission.Bound3.Groups.G015
import Submission.Bound3.Groups.G016
import Submission.Bound3.Groups.G017
import Submission.Bound3.Groups.G018
import Submission.Bound3.Groups.G019
import Submission.Bound3.Groups.G020
import Submission.Bound3.Groups.G021
import Submission.Bound3.Groups.G022
import Submission.Bound3.Groups.G023
import Submission.Bound3.Groups.G024
import Submission.Bound3.Groups.G025
import Submission.Bound3.Groups.G026

/-!
# Bounded exclusion for the exact Erdős 647 supremum

This theorem does not settle the existence question. The untrusted sparse
factor/divisor data are checked by the kernel, not assumed.
-/
open scoped ArithmeticFunction.sigma
open ArithmeticFunction
namespace Bound3
set_option maxRecDepth 65536
set_option maxHeartbeats 0

/-- Every full witness is at least 10023418805400. -/
theorem exact_witness_lower_bound (n : ℕ) (hn : 24 < n)
    (h : (⨆ m : Fin n, (m : ℕ) + σ 0 m) ≤ n + 2) : 10023418805400 ≤ n := by
  have hprev := Erdos647Bound.exact_witness_lower_bound n hn h
  have hdiv := Erdos647More.witness_360360_dvd n hn h
  obtain ⟨k, hk⟩ := hdiv
  have heq : n = Erdos647Bound.M * k := by simpa [Erdos647Bound.M] using hk
  have hklo : 27751 ≤ k := by
    rw [heq] at hprev
    dsimp [Erdos647Bound.M] at hprev
    omega
  by_contra hlt
  have hkhi : k < 27815015 := by
    rw [heq] at hlt
    dsimp [Erdos647Bound.M] at hlt
    omega
  have hn' : 24 < Erdos647Bound.M * k := by rw [← heq]; exact hn
  have h' : (⨆ m : Fin (Erdos647Bound.M * k), (m : ℕ) + σ 0 m) ≤
      Erdos647Bound.M * k + 2 := by rw [← heq]; exact h
  have hp : SixPrimes k := witness_six k hn' h'
  have hg : Erdos647Bound.Good24 (Erdos647Bound.M * k) := by
    rw [← heq]
    exact Erdos647Bound.good24_of_sup n (by omega) h
  by_cases h013 : k < 13659239
  ·
    by_cases h006 : k < 6319207
    ·
      by_cases h003 : k < 3173479
      ·
        by_cases h001 : k < 1076327
        ·
          exact Group000.excluded k (by omega) (by omega) hp hg
        ·
          by_cases h002 : k < 2124903
          ·
            exact Group001.excluded k (by omega) (by omega) hp hg
          ·
            exact Group002.excluded k (by omega) (by omega) hp hg
      ·
        by_cases h004 : k < 4222055
        ·
          exact Group003.excluded k (by omega) (by omega) hp hg
        ·
          by_cases h005 : k < 5270631
          ·
            exact Group004.excluded k (by omega) (by omega) hp hg
          ·
            exact Group005.excluded k (by omega) (by omega) hp hg
    ·
      by_cases h009 : k < 9464935
      ·
        by_cases h007 : k < 7367783
        ·
          exact Group006.excluded k (by omega) (by omega) hp hg
        ·
          by_cases h008 : k < 8416359
          ·
            exact Group007.excluded k (by omega) (by omega) hp hg
          ·
            exact Group008.excluded k (by omega) (by omega) hp hg
      ·
        by_cases h011 : k < 11562087
        ·
          by_cases h010 : k < 10513511
          ·
            exact Group009.excluded k (by omega) (by omega) hp hg
          ·
            exact Group010.excluded k (by omega) (by omega) hp hg
        ·
          by_cases h012 : k < 12610663
          ·
            exact Group011.excluded k (by omega) (by omega) hp hg
          ·
            exact Group012.excluded k (by omega) (by omega) hp hg
  ·
    by_cases h020 : k < 20999271
    ·
      by_cases h016 : k < 16804967
      ·
        by_cases h014 : k < 14707815
        ·
          exact Group013.excluded k (by omega) (by omega) hp hg
        ·
          by_cases h015 : k < 15756391
          ·
            exact Group014.excluded k (by omega) (by omega) hp hg
          ·
            exact Group015.excluded k (by omega) (by omega) hp hg
      ·
        by_cases h018 : k < 18902119
        ·
          by_cases h017 : k < 17853543
          ·
            exact Group016.excluded k (by omega) (by omega) hp hg
          ·
            exact Group017.excluded k (by omega) (by omega) hp hg
        ·
          by_cases h019 : k < 19950695
          ·
            exact Group018.excluded k (by omega) (by omega) hp hg
          ·
            exact Group019.excluded k (by omega) (by omega) hp hg
    ·
      by_cases h023 : k < 24144999
      ·
        by_cases h021 : k < 22047847
        ·
          exact Group020.excluded k (by omega) (by omega) hp hg
        ·
          by_cases h022 : k < 23096423
          ·
            exact Group021.excluded k (by omega) (by omega) hp hg
          ·
            exact Group022.excluded k (by omega) (by omega) hp hg
      ·
        by_cases h025 : k < 26242151
        ·
          by_cases h024 : k < 25193575
          ·
            exact Group023.excluded k (by omega) (by omega) hp hg
          ·
            exact Group024.excluded k (by omega) (by omega) hp hg
        ·
          by_cases h026 : k < 27290727
          ·
            exact Group025.excluded k (by omega) (by omega) hp hg
          ·
            exact Group026.excluded k (by omega) (by omega) hp hg

/-- In particular, no witness lies between 24 and 10^13. -/
theorem no_solution_below_ten_trillion (n : ℕ) (hn : 24 < n) (hsmall : n < 10 ^ 13) :
    ¬ ((⨆ m : Fin n, (m : ℕ) + σ 0 m) ≤ n + 2) := by
  intro h
  have hb := exact_witness_lower_bound n hn h
  norm_num at hsmall
  omega

#print axioms period_bit
#print axioms rule_allowed
#print axioms wheel_bit
#print axioms cert_bad
#print axioms entries_sound
#print axioms exact_witness_lower_bound
#print axioms no_solution_below_ten_trillion

end Bound3
