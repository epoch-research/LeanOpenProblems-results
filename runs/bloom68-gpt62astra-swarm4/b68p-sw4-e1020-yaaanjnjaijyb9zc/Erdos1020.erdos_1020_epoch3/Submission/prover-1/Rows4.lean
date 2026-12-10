import Submission.Rows4Geometry
import Submission.Rows4Sharp
import Submission.Rows4Cert.B000
import Submission.Rows4Cert.B001
import Submission.Rows4Cert.B002
import Submission.Rows4Cert.B003
import Submission.Rows4Cert.B004
import Submission.Rows4Cert.B005
import Submission.Rows4Cert.B006
import Submission.Rows4Cert.B007
import Submission.Rows4Cert.B008
import Submission.Rows4Cert.B009
import Submission.Rows4Cert.B010
import Submission.Rows4Cert.B011
import Submission.Rows4Cert.B012
import Submission.Rows4Cert.B013
import Submission.Rows4Cert.B014
import Submission.Rows4Cert.B015
import Submission.Rows4Cert.B016
import Submission.Rows4Cert.B017
import Submission.Rows4Cert.B018
import Submission.Rows4Cert.B019
import Submission.Rows4Cert.B020
import Submission.Rows4Cert.B021
import Submission.Rows4Cert.B022
import Submission.Rows4Cert.B023
import Submission.Rows4Cert.B024
import Submission.Rows4Cert.B025
import Submission.Rows4Cert.B026
import Submission.Rows4Cert.B027
import Submission.Rows4Cert.B028
import Submission.Rows4Cert.B029
import Submission.Rows4Cert.B030
import Submission.Rows4Cert.B031
import Submission.Rows4Cert.B032
import Submission.Rows4Cert.B033
import Submission.Rows4Cert.B034
import Submission.Rows4Cert.B035
import Submission.Rows4Cert.B036
import Submission.Rows4Cert.B037
import Submission.Rows4Cert.B038
import Submission.Rows4Cert.B039
import Submission.Rows4Cert.B040
import Submission.Rows4Cert.B041
import Submission.Rows4Cert.B042
import Submission.Rows4Cert.B043
import Submission.Rows4Cert.B044
import Submission.Rows4Cert.B045
import Submission.Rows4Cert.B046
import Submission.Rows4Cert.B047
import Submission.Rows4Cert.B048

/-! # Sharp robust transversal row inequality on the 1112 board -/
namespace Erdos1020.Rows4
open PB Cert

/-- All 512 optional rows initially allowed; only the four baseline edges and five specified arms are compulsory. -/
theorem transversal1112 (x : Model) (hg : Good x) : 67*a3 x ≤ 108*h4 x := by
  apply bound_of_mass; by_contra! bad
  have h0 : Initial db 0 x := fun _ h => (Nat.not_lt_zero _ h).elim
  have h1 := stepB000 hg bad h0
  have h2 := stepB001 hg bad h1
  have h3 := stepB002 hg bad h2
  have h4 := stepB003 hg bad h3
  have h5 := stepB004 hg bad h4
  have h6 := stepB005 hg bad h5
  have h7 := stepB006 hg bad h6
  have h8 := stepB007 hg bad h7
  have h9 := stepB008 hg bad h8
  have h10 := stepB009 hg bad h9
  have h11 := stepB010 hg bad h10
  have h12 := stepB011 hg bad h11
  have h13 := stepB012 hg bad h12
  have h14 := stepB013 hg bad h13
  have h15 := stepB014 hg bad h14
  have h16 := stepB015 hg bad h15
  have h17 := stepB016 hg bad h16
  have h18 := stepB017 hg bad h17
  have h19 := stepB018 hg bad h18
  have h20 := stepB019 hg bad h19
  have h21 := stepB020 hg bad h20
  have h22 := stepB021 hg bad h21
  have h23 := stepB022 hg bad h22
  have h24 := stepB023 hg bad h23
  have h25 := stepB024 hg bad h24
  have h26 := stepB025 hg bad h25
  have h27 := stepB026 hg bad h26
  have h28 := stepB027 hg bad h27
  have h29 := stepB028 hg bad h28
  have h30 := stepB029 hg bad h29
  have h31 := stepB030 hg bad h30
  have h32 := stepB031 hg bad h31
  have h33 := stepB032 hg bad h32
  have h34 := stepB033 hg bad h33
  have h35 := stepB034 hg bad h34
  have h36 := stepB035 hg bad h35
  have h37 := stepB036 hg bad h36
  have h38 := stepB037 hg bad h37
  have h39 := stepB038 hg bad h38
  have h40 := stepB039 hg bad h39
  have h41 := stepB040 hg bad h40
  have h42 := stepB041 hg bad h41
  have h43 := stepB042 hg bad h42
  have h44 := stepB043 hg bad h43
  have h45 := stepB044 hg bad h44
  have h46 := stepB045 hg bad h45
  have h47 := stepB046 hg bad h46
  have h48 := stepB047 hg bad h47
  have h49 := stepB048 hg bad h48
  have contra := h49 12309 (by decide)
  have last : db 12309 = 0 := by decide +kernel
  simp [last, Satisfies, lits, fields] at contra

/-- The labeled local transversal inequality. Both counts refer to actual subsets
of `Fin 19`: triples meeting three blocks, and missing quartets meeting four.
`MatchingFree5` is the usual five-distinct-edges condition. No uniformity or
saturation beyond the explicit local hypotheses is needed. -/
theorem frame1112 (A R : Finset Edge) (ha : WithinShifted A) (hr : WithinShifted R)
    (hu : UpperShadow A R) (blocks : ∀ j, block j ∈ R) (first : ∀ j, arm j 0 ∈ R)
    (extra : arm 3 1 ∈ R) (free : MatchingFree5 (A ∪ R)) :
    67 * (A ∩ widthLayer 3).card ≤ 108 * (widthLayer 4 \ R).card := by
  have good : Good (readRow A R) := ⟨down_of_shift_shadow A R ha hr hu,
    noFive_board_of_matchingFree (board_subset A R blocks first extra) free⟩
  simpa only [a3_read,h4_read,shorts_eq,fulls_eq,Finset.inter_comm] using transversal1112 _ good

#print axioms transversal1112
#print axioms frame1112
end Erdos1020.Rows4
