import Submission.Flag7Degree

set_option Elab.async false

/-!
# Verified fast recognition of the five motifs

All graph cases are complete by the inductive catalogs; the finite checks in
this file only recognize motifs among the seven 4-vertex and thirty-eight
6-vertex representatives. Relabeling invariance is proved in `Flag7Degree`.
-/
namespace FiniteFlagAlgebra.Flag7Degree
open FiniteFlagAlgebra.Flag7 FiniteFlagAlgebra.Flag7Catalog
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem rep4_00 :
    (cycleTest (asConfiguration reps4 0) → InducedIso cycle4 (asConfiguration reps4 0)) ∧
    (matchingTest (asConfiguration reps4 0) → InducedIso matching4 (asConfiguration reps4 0)) := by decide +kernel

theorem rep4_01 :
    (cycleTest (asConfiguration reps4 1) → InducedIso cycle4 (asConfiguration reps4 1)) ∧
    (matchingTest (asConfiguration reps4 1) → InducedIso matching4 (asConfiguration reps4 1)) := by decide +kernel

theorem rep4_02 :
    (cycleTest (asConfiguration reps4 2) → InducedIso cycle4 (asConfiguration reps4 2)) ∧
    (matchingTest (asConfiguration reps4 2) → InducedIso matching4 (asConfiguration reps4 2)) := by decide +kernel

theorem rep4_03 :
    (cycleTest (asConfiguration reps4 3) → InducedIso cycle4 (asConfiguration reps4 3)) ∧
    (matchingTest (asConfiguration reps4 3) → InducedIso matching4 (asConfiguration reps4 3)) := by decide +kernel

theorem rep4_04 :
    (cycleTest (asConfiguration reps4 4) → InducedIso cycle4 (asConfiguration reps4 4)) ∧
    (matchingTest (asConfiguration reps4 4) → InducedIso matching4 (asConfiguration reps4 4)) := by decide +kernel

theorem rep4_05 :
    (cycleTest (asConfiguration reps4 5) → InducedIso cycle4 (asConfiguration reps4 5)) ∧
    (matchingTest (asConfiguration reps4 5) → InducedIso matching4 (asConfiguration reps4 5)) := by decide +kernel

theorem rep4_06 :
    (cycleTest (asConfiguration reps4 6) → InducedIso cycle4 (asConfiguration reps4 6)) ∧
    (matchingTest (asConfiguration reps4 6) → InducedIso matching4 (asConfiguration reps4 6)) := by decide +kernel

theorem cycleTest_representatives : ∀ i : Fin 7,
    cycleTest (asConfiguration reps4 i) → InducedIso cycle4 (asConfiguration reps4 i) := by
  intro i
  fin_cases i
  · exact rep4_00.1
  · exact rep4_01.1
  · exact rep4_02.1
  · exact rep4_03.1
  · exact rep4_04.1
  · exact rep4_05.1
  · exact rep4_06.1

theorem matchingTest_representatives : ∀ i : Fin 7,
    matchingTest (asConfiguration reps4 i) → InducedIso matching4 (asConfiguration reps4 i) := by
  intro i
  fin_cases i
  · exact rep4_00.2
  · exact rep4_01.2
  · exact rep4_02.2
  · exact rep4_03.2
  · exact rep4_04.2
  · exact rep4_05.2
  · exact rep4_06.2

theorem rep6_00 :
    (dominoTest (asConfiguration reps6 0) → InducedIso domino (asConfiguration reps6 0)) ∧
    (pendantTest (asConfiguration reps6 0) → InducedIso pendantCycle (asConfiguration reps6 0)) ∧
    (cycle5Test (asConfiguration reps6 0) → InducedIso cycle5Isolated (asConfiguration reps6 0)) := by decide +kernel

theorem rep6_01 :
    (dominoTest (asConfiguration reps6 1) → InducedIso domino (asConfiguration reps6 1)) ∧
    (pendantTest (asConfiguration reps6 1) → InducedIso pendantCycle (asConfiguration reps6 1)) ∧
    (cycle5Test (asConfiguration reps6 1) → InducedIso cycle5Isolated (asConfiguration reps6 1)) := by decide +kernel

theorem rep6_02 :
    (dominoTest (asConfiguration reps6 2) → InducedIso domino (asConfiguration reps6 2)) ∧
    (pendantTest (asConfiguration reps6 2) → InducedIso pendantCycle (asConfiguration reps6 2)) ∧
    (cycle5Test (asConfiguration reps6 2) → InducedIso cycle5Isolated (asConfiguration reps6 2)) := by decide +kernel

theorem rep6_03 :
    (dominoTest (asConfiguration reps6 3) → InducedIso domino (asConfiguration reps6 3)) ∧
    (pendantTest (asConfiguration reps6 3) → InducedIso pendantCycle (asConfiguration reps6 3)) ∧
    (cycle5Test (asConfiguration reps6 3) → InducedIso cycle5Isolated (asConfiguration reps6 3)) := by decide +kernel

theorem rep6_04 :
    (dominoTest (asConfiguration reps6 4) → InducedIso domino (asConfiguration reps6 4)) ∧
    (pendantTest (asConfiguration reps6 4) → InducedIso pendantCycle (asConfiguration reps6 4)) ∧
    (cycle5Test (asConfiguration reps6 4) → InducedIso cycle5Isolated (asConfiguration reps6 4)) := by decide +kernel

theorem rep6_05 :
    (dominoTest (asConfiguration reps6 5) → InducedIso domino (asConfiguration reps6 5)) ∧
    (pendantTest (asConfiguration reps6 5) → InducedIso pendantCycle (asConfiguration reps6 5)) ∧
    (cycle5Test (asConfiguration reps6 5) → InducedIso cycle5Isolated (asConfiguration reps6 5)) := by decide +kernel

theorem rep6_06 :
    (dominoTest (asConfiguration reps6 6) → InducedIso domino (asConfiguration reps6 6)) ∧
    (pendantTest (asConfiguration reps6 6) → InducedIso pendantCycle (asConfiguration reps6 6)) ∧
    (cycle5Test (asConfiguration reps6 6) → InducedIso cycle5Isolated (asConfiguration reps6 6)) := by decide +kernel

theorem rep6_07 :
    (dominoTest (asConfiguration reps6 7) → InducedIso domino (asConfiguration reps6 7)) ∧
    (pendantTest (asConfiguration reps6 7) → InducedIso pendantCycle (asConfiguration reps6 7)) ∧
    (cycle5Test (asConfiguration reps6 7) → InducedIso cycle5Isolated (asConfiguration reps6 7)) := by decide +kernel

theorem rep6_08 :
    (dominoTest (asConfiguration reps6 8) → InducedIso domino (asConfiguration reps6 8)) ∧
    (pendantTest (asConfiguration reps6 8) → InducedIso pendantCycle (asConfiguration reps6 8)) ∧
    (cycle5Test (asConfiguration reps6 8) → InducedIso cycle5Isolated (asConfiguration reps6 8)) := by decide +kernel

theorem rep6_09 :
    (dominoTest (asConfiguration reps6 9) → InducedIso domino (asConfiguration reps6 9)) ∧
    (pendantTest (asConfiguration reps6 9) → InducedIso pendantCycle (asConfiguration reps6 9)) ∧
    (cycle5Test (asConfiguration reps6 9) → InducedIso cycle5Isolated (asConfiguration reps6 9)) := by decide +kernel

theorem rep6_10 :
    (dominoTest (asConfiguration reps6 10) → InducedIso domino (asConfiguration reps6 10)) ∧
    (pendantTest (asConfiguration reps6 10) → InducedIso pendantCycle (asConfiguration reps6 10)) ∧
    (cycle5Test (asConfiguration reps6 10) → InducedIso cycle5Isolated (asConfiguration reps6 10)) := by decide +kernel

theorem rep6_11 :
    (dominoTest (asConfiguration reps6 11) → InducedIso domino (asConfiguration reps6 11)) ∧
    (pendantTest (asConfiguration reps6 11) → InducedIso pendantCycle (asConfiguration reps6 11)) ∧
    (cycle5Test (asConfiguration reps6 11) → InducedIso cycle5Isolated (asConfiguration reps6 11)) := by decide +kernel

theorem rep6_12 :
    (dominoTest (asConfiguration reps6 12) → InducedIso domino (asConfiguration reps6 12)) ∧
    (pendantTest (asConfiguration reps6 12) → InducedIso pendantCycle (asConfiguration reps6 12)) ∧
    (cycle5Test (asConfiguration reps6 12) → InducedIso cycle5Isolated (asConfiguration reps6 12)) := by decide +kernel

theorem rep6_13 :
    (dominoTest (asConfiguration reps6 13) → InducedIso domino (asConfiguration reps6 13)) ∧
    (pendantTest (asConfiguration reps6 13) → InducedIso pendantCycle (asConfiguration reps6 13)) ∧
    (cycle5Test (asConfiguration reps6 13) → InducedIso cycle5Isolated (asConfiguration reps6 13)) := by decide +kernel

theorem rep6_14 :
    (dominoTest (asConfiguration reps6 14) → InducedIso domino (asConfiguration reps6 14)) ∧
    (pendantTest (asConfiguration reps6 14) → InducedIso pendantCycle (asConfiguration reps6 14)) ∧
    (cycle5Test (asConfiguration reps6 14) → InducedIso cycle5Isolated (asConfiguration reps6 14)) := by decide +kernel

theorem rep6_15 :
    (dominoTest (asConfiguration reps6 15) → InducedIso domino (asConfiguration reps6 15)) ∧
    (pendantTest (asConfiguration reps6 15) → InducedIso pendantCycle (asConfiguration reps6 15)) ∧
    (cycle5Test (asConfiguration reps6 15) → InducedIso cycle5Isolated (asConfiguration reps6 15)) := by decide +kernel

theorem rep6_16 :
    (dominoTest (asConfiguration reps6 16) → InducedIso domino (asConfiguration reps6 16)) ∧
    (pendantTest (asConfiguration reps6 16) → InducedIso pendantCycle (asConfiguration reps6 16)) ∧
    (cycle5Test (asConfiguration reps6 16) → InducedIso cycle5Isolated (asConfiguration reps6 16)) := by decide +kernel

theorem rep6_17 :
    (dominoTest (asConfiguration reps6 17) → InducedIso domino (asConfiguration reps6 17)) ∧
    (pendantTest (asConfiguration reps6 17) → InducedIso pendantCycle (asConfiguration reps6 17)) ∧
    (cycle5Test (asConfiguration reps6 17) → InducedIso cycle5Isolated (asConfiguration reps6 17)) := by decide +kernel

theorem rep6_18 :
    (dominoTest (asConfiguration reps6 18) → InducedIso domino (asConfiguration reps6 18)) ∧
    (pendantTest (asConfiguration reps6 18) → InducedIso pendantCycle (asConfiguration reps6 18)) ∧
    (cycle5Test (asConfiguration reps6 18) → InducedIso cycle5Isolated (asConfiguration reps6 18)) := by decide +kernel

theorem rep6_19 :
    (dominoTest (asConfiguration reps6 19) → InducedIso domino (asConfiguration reps6 19)) ∧
    (pendantTest (asConfiguration reps6 19) → InducedIso pendantCycle (asConfiguration reps6 19)) ∧
    (cycle5Test (asConfiguration reps6 19) → InducedIso cycle5Isolated (asConfiguration reps6 19)) := by decide +kernel

theorem rep6_20 :
    (dominoTest (asConfiguration reps6 20) → InducedIso domino (asConfiguration reps6 20)) ∧
    (pendantTest (asConfiguration reps6 20) → InducedIso pendantCycle (asConfiguration reps6 20)) ∧
    (cycle5Test (asConfiguration reps6 20) → InducedIso cycle5Isolated (asConfiguration reps6 20)) := by decide +kernel

theorem rep6_21 :
    (dominoTest (asConfiguration reps6 21) → InducedIso domino (asConfiguration reps6 21)) ∧
    (pendantTest (asConfiguration reps6 21) → InducedIso pendantCycle (asConfiguration reps6 21)) ∧
    (cycle5Test (asConfiguration reps6 21) → InducedIso cycle5Isolated (asConfiguration reps6 21)) := by decide +kernel

theorem rep6_22 :
    (dominoTest (asConfiguration reps6 22) → InducedIso domino (asConfiguration reps6 22)) ∧
    (pendantTest (asConfiguration reps6 22) → InducedIso pendantCycle (asConfiguration reps6 22)) ∧
    (cycle5Test (asConfiguration reps6 22) → InducedIso cycle5Isolated (asConfiguration reps6 22)) := by decide +kernel

theorem rep6_23 :
    (dominoTest (asConfiguration reps6 23) → InducedIso domino (asConfiguration reps6 23)) ∧
    (pendantTest (asConfiguration reps6 23) → InducedIso pendantCycle (asConfiguration reps6 23)) ∧
    (cycle5Test (asConfiguration reps6 23) → InducedIso cycle5Isolated (asConfiguration reps6 23)) := by decide +kernel

theorem rep6_24 :
    (dominoTest (asConfiguration reps6 24) → InducedIso domino (asConfiguration reps6 24)) ∧
    (pendantTest (asConfiguration reps6 24) → InducedIso pendantCycle (asConfiguration reps6 24)) ∧
    (cycle5Test (asConfiguration reps6 24) → InducedIso cycle5Isolated (asConfiguration reps6 24)) := by decide +kernel

theorem rep6_25 :
    (dominoTest (asConfiguration reps6 25) → InducedIso domino (asConfiguration reps6 25)) ∧
    (pendantTest (asConfiguration reps6 25) → InducedIso pendantCycle (asConfiguration reps6 25)) ∧
    (cycle5Test (asConfiguration reps6 25) → InducedIso cycle5Isolated (asConfiguration reps6 25)) := by decide +kernel

theorem rep6_26 :
    (dominoTest (asConfiguration reps6 26) → InducedIso domino (asConfiguration reps6 26)) ∧
    (pendantTest (asConfiguration reps6 26) → InducedIso pendantCycle (asConfiguration reps6 26)) ∧
    (cycle5Test (asConfiguration reps6 26) → InducedIso cycle5Isolated (asConfiguration reps6 26)) := by decide +kernel

theorem rep6_27 :
    (dominoTest (asConfiguration reps6 27) → InducedIso domino (asConfiguration reps6 27)) ∧
    (pendantTest (asConfiguration reps6 27) → InducedIso pendantCycle (asConfiguration reps6 27)) ∧
    (cycle5Test (asConfiguration reps6 27) → InducedIso cycle5Isolated (asConfiguration reps6 27)) := by decide +kernel

theorem rep6_28 :
    (dominoTest (asConfiguration reps6 28) → InducedIso domino (asConfiguration reps6 28)) ∧
    (pendantTest (asConfiguration reps6 28) → InducedIso pendantCycle (asConfiguration reps6 28)) ∧
    (cycle5Test (asConfiguration reps6 28) → InducedIso cycle5Isolated (asConfiguration reps6 28)) := by decide +kernel

theorem rep6_29 :
    (dominoTest (asConfiguration reps6 29) → InducedIso domino (asConfiguration reps6 29)) ∧
    (pendantTest (asConfiguration reps6 29) → InducedIso pendantCycle (asConfiguration reps6 29)) ∧
    (cycle5Test (asConfiguration reps6 29) → InducedIso cycle5Isolated (asConfiguration reps6 29)) := by decide +kernel

theorem rep6_30 :
    (dominoTest (asConfiguration reps6 30) → InducedIso domino (asConfiguration reps6 30)) ∧
    (pendantTest (asConfiguration reps6 30) → InducedIso pendantCycle (asConfiguration reps6 30)) ∧
    (cycle5Test (asConfiguration reps6 30) → InducedIso cycle5Isolated (asConfiguration reps6 30)) := by decide +kernel

theorem rep6_31 :
    (dominoTest (asConfiguration reps6 31) → InducedIso domino (asConfiguration reps6 31)) ∧
    (pendantTest (asConfiguration reps6 31) → InducedIso pendantCycle (asConfiguration reps6 31)) ∧
    (cycle5Test (asConfiguration reps6 31) → InducedIso cycle5Isolated (asConfiguration reps6 31)) := by decide +kernel

theorem rep6_32 :
    (dominoTest (asConfiguration reps6 32) → InducedIso domino (asConfiguration reps6 32)) ∧
    (pendantTest (asConfiguration reps6 32) → InducedIso pendantCycle (asConfiguration reps6 32)) ∧
    (cycle5Test (asConfiguration reps6 32) → InducedIso cycle5Isolated (asConfiguration reps6 32)) := by decide +kernel

theorem rep6_33 :
    (dominoTest (asConfiguration reps6 33) → InducedIso domino (asConfiguration reps6 33)) ∧
    (pendantTest (asConfiguration reps6 33) → InducedIso pendantCycle (asConfiguration reps6 33)) ∧
    (cycle5Test (asConfiguration reps6 33) → InducedIso cycle5Isolated (asConfiguration reps6 33)) := by decide +kernel

theorem rep6_34 :
    (dominoTest (asConfiguration reps6 34) → InducedIso domino (asConfiguration reps6 34)) ∧
    (pendantTest (asConfiguration reps6 34) → InducedIso pendantCycle (asConfiguration reps6 34)) ∧
    (cycle5Test (asConfiguration reps6 34) → InducedIso cycle5Isolated (asConfiguration reps6 34)) := by decide +kernel

theorem rep6_35 :
    (dominoTest (asConfiguration reps6 35) → InducedIso domino (asConfiguration reps6 35)) ∧
    (pendantTest (asConfiguration reps6 35) → InducedIso pendantCycle (asConfiguration reps6 35)) ∧
    (cycle5Test (asConfiguration reps6 35) → InducedIso cycle5Isolated (asConfiguration reps6 35)) := by decide +kernel

theorem rep6_36 :
    (dominoTest (asConfiguration reps6 36) → InducedIso domino (asConfiguration reps6 36)) ∧
    (pendantTest (asConfiguration reps6 36) → InducedIso pendantCycle (asConfiguration reps6 36)) ∧
    (cycle5Test (asConfiguration reps6 36) → InducedIso cycle5Isolated (asConfiguration reps6 36)) := by decide +kernel

theorem rep6_37 :
    (dominoTest (asConfiguration reps6 37) → InducedIso domino (asConfiguration reps6 37)) ∧
    (pendantTest (asConfiguration reps6 37) → InducedIso pendantCycle (asConfiguration reps6 37)) ∧
    (cycle5Test (asConfiguration reps6 37) → InducedIso cycle5Isolated (asConfiguration reps6 37)) := by decide +kernel

theorem dominoTest_representatives : ∀ i : Fin 38,
    dominoTest (asConfiguration reps6 i) → InducedIso domino (asConfiguration reps6 i) := by
  intro i
  fin_cases i
  · exact rep6_00.1
  · exact rep6_01.1
  · exact rep6_02.1
  · exact rep6_03.1
  · exact rep6_04.1
  · exact rep6_05.1
  · exact rep6_06.1
  · exact rep6_07.1
  · exact rep6_08.1
  · exact rep6_09.1
  · exact rep6_10.1
  · exact rep6_11.1
  · exact rep6_12.1
  · exact rep6_13.1
  · exact rep6_14.1
  · exact rep6_15.1
  · exact rep6_16.1
  · exact rep6_17.1
  · exact rep6_18.1
  · exact rep6_19.1
  · exact rep6_20.1
  · exact rep6_21.1
  · exact rep6_22.1
  · exact rep6_23.1
  · exact rep6_24.1
  · exact rep6_25.1
  · exact rep6_26.1
  · exact rep6_27.1
  · exact rep6_28.1
  · exact rep6_29.1
  · exact rep6_30.1
  · exact rep6_31.1
  · exact rep6_32.1
  · exact rep6_33.1
  · exact rep6_34.1
  · exact rep6_35.1
  · exact rep6_36.1
  · exact rep6_37.1

theorem pendantTest_representatives : ∀ i : Fin 38,
    pendantTest (asConfiguration reps6 i) → InducedIso pendantCycle (asConfiguration reps6 i) := by
  intro i
  fin_cases i
  · exact rep6_00.2.1
  · exact rep6_01.2.1
  · exact rep6_02.2.1
  · exact rep6_03.2.1
  · exact rep6_04.2.1
  · exact rep6_05.2.1
  · exact rep6_06.2.1
  · exact rep6_07.2.1
  · exact rep6_08.2.1
  · exact rep6_09.2.1
  · exact rep6_10.2.1
  · exact rep6_11.2.1
  · exact rep6_12.2.1
  · exact rep6_13.2.1
  · exact rep6_14.2.1
  · exact rep6_15.2.1
  · exact rep6_16.2.1
  · exact rep6_17.2.1
  · exact rep6_18.2.1
  · exact rep6_19.2.1
  · exact rep6_20.2.1
  · exact rep6_21.2.1
  · exact rep6_22.2.1
  · exact rep6_23.2.1
  · exact rep6_24.2.1
  · exact rep6_25.2.1
  · exact rep6_26.2.1
  · exact rep6_27.2.1
  · exact rep6_28.2.1
  · exact rep6_29.2.1
  · exact rep6_30.2.1
  · exact rep6_31.2.1
  · exact rep6_32.2.1
  · exact rep6_33.2.1
  · exact rep6_34.2.1
  · exact rep6_35.2.1
  · exact rep6_36.2.1
  · exact rep6_37.2.1

theorem cycle5Test_representatives : ∀ i : Fin 38,
    cycle5Test (asConfiguration reps6 i) → InducedIso cycle5Isolated (asConfiguration reps6 i) := by
  intro i
  fin_cases i
  · exact rep6_00.2.2
  · exact rep6_01.2.2
  · exact rep6_02.2.2
  · exact rep6_03.2.2
  · exact rep6_04.2.2
  · exact rep6_05.2.2
  · exact rep6_06.2.2
  · exact rep6_07.2.2
  · exact rep6_08.2.2
  · exact rep6_09.2.2
  · exact rep6_10.2.2
  · exact rep6_11.2.2
  · exact rep6_12.2.2
  · exact rep6_13.2.2
  · exact rep6_14.2.2
  · exact rep6_15.2.2
  · exact rep6_16.2.2
  · exact rep6_17.2.2
  · exact rep6_18.2.2
  · exact rep6_19.2.2
  · exact rep6_20.2.2
  · exact rep6_21.2.2
  · exact rep6_22.2.2
  · exact rep6_23.2.2
  · exact rep6_24.2.2
  · exact rep6_25.2.2
  · exact rep6_26.2.2
  · exact rep6_27.2.2
  · exact rep6_28.2.2
  · exact rep6_29.2.2
  · exact rep6_30.2.2
  · exact rep6_31.2.2
  · exact rep6_32.2.2
  · exact rep6_33.2.2
  · exact rep6_34.2.2
  · exact rep6_35.2.2
  · exact rep6_36.2.2
  · exact rep6_37.2.2

theorem cycleTest_pattern : cycleTest cycle4 := by decide +kernel

/-- The fast degree test recognizes precisely this induced graph on every
simple triangle-free labeled table. -/
theorem cycleTest_iff (D : Configuration (Fin 4) Unit) (hs : D.Simple) (ht : D.TriangleFree) :
    InducedIso cycle4 D ↔ cycleTest D :=
  characterize_from_catalog reps4 covers4 cycle4 cycleTest cycleTest_pull cycleTest_pattern
    cycleTest_representatives D hs ht

theorem matchingTest_pattern : matchingTest matching4 := by decide +kernel

/-- The fast degree test recognizes precisely this induced graph on every
simple triangle-free labeled table. -/
theorem matchingTest_iff (D : Configuration (Fin 4) Unit) (hs : D.Simple) (ht : D.TriangleFree) :
    InducedIso matching4 D ↔ matchingTest D :=
  characterize_from_catalog reps4 covers4 matching4 matchingTest matchingTest_pull matchingTest_pattern
    matchingTest_representatives D hs ht

theorem dominoTest_pattern : dominoTest domino := by decide +kernel

/-- The fast degree test recognizes precisely this induced graph on every
simple triangle-free labeled table. -/
theorem dominoTest_iff (D : Configuration (Fin 6) Unit) (hs : D.Simple) (ht : D.TriangleFree) :
    InducedIso domino D ↔ dominoTest D :=
  characterize_from_catalog reps6 covers6 domino dominoTest dominoTest_pull dominoTest_pattern
    dominoTest_representatives D hs ht

theorem pendantTest_pattern : pendantTest pendantCycle := by decide +kernel

/-- The fast degree test recognizes precisely this induced graph on every
simple triangle-free labeled table. -/
theorem pendantTest_iff (D : Configuration (Fin 6) Unit) (hs : D.Simple) (ht : D.TriangleFree) :
    InducedIso pendantCycle D ↔ pendantTest D :=
  characterize_from_catalog reps6 covers6 pendantCycle pendantTest pendantTest_pull pendantTest_pattern
    pendantTest_representatives D hs ht

theorem cycle5Test_pattern : cycle5Test cycle5Isolated := by decide +kernel

/-- The fast degree test recognizes precisely this induced graph on every
simple triangle-free labeled table. -/
theorem cycle5Test_iff (D : Configuration (Fin 6) Unit) (hs : D.Simple) (ht : D.TriangleFree) :
    InducedIso cycle5Isolated D ↔ cycle5Test D :=
  characterize_from_catalog reps6 covers6 cycle5Isolated cycle5Test cycle5Test_pull cycle5Test_pattern
    cycle5Test_representatives D hs ht

end FiniteFlagAlgebra.Flag7Degree
