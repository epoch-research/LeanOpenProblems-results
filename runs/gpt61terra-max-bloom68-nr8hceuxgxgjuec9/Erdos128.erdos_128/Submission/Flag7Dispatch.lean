import Submission.Flag7PermList

set_option Elab.async false

/-!
# Sparse integer dispatch by labeled root type

For a fixed ordering only one root type of each root size can contribute.
These identities replace 17 matrix lookups by at most two lookups while
retaining exact equality with the original rational flag algebra blocks.
-/
namespace FiniteFlagAlgebra.Flag7Dispatch
open Finset FiniteFlagAlgebra.Flag7 FiniteFlagAlgebra.Flag7Flags
open FiniteFlagAlgebra.Flag7Sparse FiniteFlagAlgebra.Flag7EffectiveBlocks
open FiniteFlagAlgebra.Flag7PermList
open scoped BigOperators
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def root3 (D : Configuration (Fin 7) Unit) : ℕ :=
  rootMask (D.pull (firstFlagIndex (canonicalPositions 3 2 0)))

def root5 (D : Configuration (Fin 7) Unit) : ℕ :=
  rootMask (D.pull (firstFlagIndex (canonicalPositions 5 1 0)))

theorem term00_zero (D : Configuration (Fin 7) Unit) (h : root3 D ≠ 0) :
    term00 D = 0 := by
  change rootMask (D.pull (firstFlagIndex (canonicalPositions 3 2 0))) ≠ _ at h
  simp [term00, entry00, doubleIndex, h, optionEntry]

theorem term01_zero (D : Configuration (Fin 7) Unit) (h : root3 D ≠ 2) :
    term01 D = 0 := by
  change rootMask (D.pull (firstFlagIndex (canonicalPositions 3 2 0))) ≠ _ at h
  simp [term01, entry01, doubleIndex, h, optionEntry]

theorem term02_zero (D : Configuration (Fin 7) Unit) (h : root3 D ≠ 6) :
    term02 D = 0 := by
  change rootMask (D.pull (firstFlagIndex (canonicalPositions 3 2 0))) ≠ _ at h
  simp [term02, entry02, doubleIndex, h, optionEntry]

theorem term03_zero (D : Configuration (Fin 7) Unit) (h : root5 D ≠ 0) :
    term03 D = 0 := by
  change rootMask (D.pull (firstFlagIndex (canonicalPositions 5 1 0))) ≠ _ at h
  simp [term03, entry03, singleIndex, h, optionEntry]

theorem term04_zero (D : Configuration (Fin 7) Unit) (h : root5 D ≠ 8) :
    term04 D = 0 := by
  change rootMask (D.pull (firstFlagIndex (canonicalPositions 5 1 0))) ≠ _ at h
  simp [term04, entry04, singleIndex, h, optionEntry]

theorem term05_zero (D : Configuration (Fin 7) Unit) (h : root5 D ≠ 72) :
    term05 D = 0 := by
  change rootMask (D.pull (firstFlagIndex (canonicalPositions 5 1 0))) ≠ _ at h
  simp [term05, entry05, singleIndex, h, optionEntry]

theorem term06_zero (D : Configuration (Fin 7) Unit) (h : root5 D ≠ 328) :
    term06 D = 0 := by
  change rootMask (D.pull (firstFlagIndex (canonicalPositions 5 1 0))) ≠ _ at h
  simp [term06, entry06, singleIndex, h, optionEntry]

theorem term07_zero (D : Configuration (Fin 7) Unit) (h : root5 D ≠ 840) :
    term07 D = 0 := by
  change rootMask (D.pull (firstFlagIndex (canonicalPositions 5 1 0))) ≠ _ at h
  simp [term07, entry07, singleIndex, h, optionEntry]

theorem term08_zero (D : Configuration (Fin 7) Unit) (h : root5 D ≠ 68) :
    term08 D = 0 := by
  change rootMask (D.pull (firstFlagIndex (canonicalPositions 5 1 0))) ≠ _ at h
  simp [term08, entry08, singleIndex, h, optionEntry]

theorem term09_zero (D : Configuration (Fin 7) Unit) (h : root5 D ≠ 76) :
    term09 D = 0 := by
  change rootMask (D.pull (firstFlagIndex (canonicalPositions 5 1 0))) ≠ _ at h
  simp [term09, entry09, singleIndex, h, optionEntry]

theorem term10_zero (D : Configuration (Fin 7) Unit) (h : root5 D ≠ 324) :
    term10 D = 0 := by
  change rootMask (D.pull (firstFlagIndex (canonicalPositions 5 1 0))) ≠ _ at h
  simp [term10, entry10, singleIndex, h, optionEntry]

theorem term11_zero (D : Configuration (Fin 7) Unit) (h : root5 D ≠ 332) :
    term11 D = 0 := by
  change rootMask (D.pull (firstFlagIndex (canonicalPositions 5 1 0))) ≠ _ at h
  simp [term11, entry11, singleIndex, h, optionEntry]

theorem term12_zero (D : Configuration (Fin 7) Unit) (h : root5 D ≠ 108) :
    term12 D = 0 := by
  change rootMask (D.pull (firstFlagIndex (canonicalPositions 5 1 0))) ≠ _ at h
  simp [term12, entry12, singleIndex, h, optionEntry]

theorem term13_zero (D : Configuration (Fin 7) Unit) (h : root5 D ≠ 364) :
    term13 D = 0 := by
  change rootMask (D.pull (firstFlagIndex (canonicalPositions 5 1 0))) ≠ _ at h
  simp [term13, entry13, singleIndex, h, optionEntry]

theorem term14_zero (D : Configuration (Fin 7) Unit) (h : root5 D ≠ 492) :
    term14 D = 0 := by
  change rootMask (D.pull (firstFlagIndex (canonicalPositions 5 1 0))) ≠ _ at h
  simp [term14, entry14, singleIndex, h, optionEntry]

theorem term15_zero (D : Configuration (Fin 7) Unit) (h : root5 D ≠ 106) :
    term15 D = 0 := by
  change rootMask (D.pull (firstFlagIndex (canonicalPositions 5 1 0))) ≠ _ at h
  simp [term15, entry15, singleIndex, h, optionEntry]

theorem term16_zero (D : Configuration (Fin 7) Unit) (h : root5 D ≠ 358) :
    term16 D = 0 := by
  change rootMask (D.pull (firstFlagIndex (canonicalPositions 5 1 0))) ≠ _ at h
  simp [term16, entry16, singleIndex, h, optionEntry]

/-- At most one root-3 block is active. -/
def lookup3 (D : Configuration (Fin 7) Unit) : ℤ :=
  if root3 D = 0 then term00 D else
  if root3 D = 2 then term01 D else
  if root3 D = 6 then term02 D else
  0

theorem group3_dispatch (D : Configuration (Fin 7) Unit) :
    (term00 D + term01 D + term02 D) = lookup3 D := by
  by_cases h00 : root3 D = 0
  ·
    have z01 : term01 D = 0 := term01_zero D (by omega)
    have z02 : term02 D = 0 := term02_zero D (by omega)
    simp [lookup3, h00, z01, z02]
  ·
    by_cases h01 : root3 D = 2
    ·
      have z00 : term00 D = 0 := term00_zero D (by omega)
      have z02 : term02 D = 0 := term02_zero D (by omega)
      simp [lookup3, h00, h01, z00, z02]
    ·
      by_cases h02 : root3 D = 6
      ·
        have z00 : term00 D = 0 := term00_zero D (by omega)
        have z01 : term01 D = 0 := term01_zero D (by omega)
        simp [lookup3, h00, h01, h02, z00, z01]
      ·
        have z00 : term00 D = 0 := term00_zero D h00
        have z01 : term01 D = 0 := term01_zero D h01
        have z02 : term02 D = 0 := term02_zero D h02
        simp [lookup3, h00, h01, h02, z00, z01, z02]

/-- At most one root-5 block is active. -/
def lookup5 (D : Configuration (Fin 7) Unit) : ℤ :=
  if root5 D = 0 then term03 D else
  if root5 D = 8 then term04 D else
  if root5 D = 72 then term05 D else
  if root5 D = 328 then term06 D else
  if root5 D = 840 then term07 D else
  if root5 D = 68 then term08 D else
  if root5 D = 76 then term09 D else
  if root5 D = 324 then term10 D else
  if root5 D = 332 then term11 D else
  if root5 D = 108 then term12 D else
  if root5 D = 364 then term13 D else
  if root5 D = 492 then term14 D else
  if root5 D = 106 then term15 D else
  if root5 D = 358 then term16 D else
  0

theorem group5_dispatch (D : Configuration (Fin 7) Unit) :
    (term03 D + term04 D + term05 D + term06 D + term07 D + term08 D + term09 D + term10 D + term11 D + term12 D + term13 D + term14 D + term15 D + term16 D) = lookup5 D := by
  by_cases h03 : root5 D = 0
  ·
    have z04 : term04 D = 0 := term04_zero D (by omega)
    have z05 : term05 D = 0 := term05_zero D (by omega)
    have z06 : term06 D = 0 := term06_zero D (by omega)
    have z07 : term07 D = 0 := term07_zero D (by omega)
    have z08 : term08 D = 0 := term08_zero D (by omega)
    have z09 : term09 D = 0 := term09_zero D (by omega)
    have z10 : term10 D = 0 := term10_zero D (by omega)
    have z11 : term11 D = 0 := term11_zero D (by omega)
    have z12 : term12 D = 0 := term12_zero D (by omega)
    have z13 : term13 D = 0 := term13_zero D (by omega)
    have z14 : term14 D = 0 := term14_zero D (by omega)
    have z15 : term15 D = 0 := term15_zero D (by omega)
    have z16 : term16 D = 0 := term16_zero D (by omega)
    simp [lookup5, h03, z04, z05, z06, z07, z08, z09, z10, z11, z12, z13, z14, z15, z16]
  ·
    by_cases h04 : root5 D = 8
    ·
      have z03 : term03 D = 0 := term03_zero D (by omega)
      have z05 : term05 D = 0 := term05_zero D (by omega)
      have z06 : term06 D = 0 := term06_zero D (by omega)
      have z07 : term07 D = 0 := term07_zero D (by omega)
      have z08 : term08 D = 0 := term08_zero D (by omega)
      have z09 : term09 D = 0 := term09_zero D (by omega)
      have z10 : term10 D = 0 := term10_zero D (by omega)
      have z11 : term11 D = 0 := term11_zero D (by omega)
      have z12 : term12 D = 0 := term12_zero D (by omega)
      have z13 : term13 D = 0 := term13_zero D (by omega)
      have z14 : term14 D = 0 := term14_zero D (by omega)
      have z15 : term15 D = 0 := term15_zero D (by omega)
      have z16 : term16 D = 0 := term16_zero D (by omega)
      simp [lookup5, h03, h04, z03, z05, z06, z07, z08, z09, z10, z11, z12, z13, z14, z15, z16]
    ·
      by_cases h05 : root5 D = 72
      ·
        have z03 : term03 D = 0 := term03_zero D (by omega)
        have z04 : term04 D = 0 := term04_zero D (by omega)
        have z06 : term06 D = 0 := term06_zero D (by omega)
        have z07 : term07 D = 0 := term07_zero D (by omega)
        have z08 : term08 D = 0 := term08_zero D (by omega)
        have z09 : term09 D = 0 := term09_zero D (by omega)
        have z10 : term10 D = 0 := term10_zero D (by omega)
        have z11 : term11 D = 0 := term11_zero D (by omega)
        have z12 : term12 D = 0 := term12_zero D (by omega)
        have z13 : term13 D = 0 := term13_zero D (by omega)
        have z14 : term14 D = 0 := term14_zero D (by omega)
        have z15 : term15 D = 0 := term15_zero D (by omega)
        have z16 : term16 D = 0 := term16_zero D (by omega)
        simp [lookup5, h03, h04, h05, z03, z04, z06, z07, z08, z09, z10, z11, z12, z13, z14, z15, z16]
      ·
        by_cases h06 : root5 D = 328
        ·
          have z03 : term03 D = 0 := term03_zero D (by omega)
          have z04 : term04 D = 0 := term04_zero D (by omega)
          have z05 : term05 D = 0 := term05_zero D (by omega)
          have z07 : term07 D = 0 := term07_zero D (by omega)
          have z08 : term08 D = 0 := term08_zero D (by omega)
          have z09 : term09 D = 0 := term09_zero D (by omega)
          have z10 : term10 D = 0 := term10_zero D (by omega)
          have z11 : term11 D = 0 := term11_zero D (by omega)
          have z12 : term12 D = 0 := term12_zero D (by omega)
          have z13 : term13 D = 0 := term13_zero D (by omega)
          have z14 : term14 D = 0 := term14_zero D (by omega)
          have z15 : term15 D = 0 := term15_zero D (by omega)
          have z16 : term16 D = 0 := term16_zero D (by omega)
          simp [lookup5, h03, h04, h05, h06, z03, z04, z05, z07, z08, z09, z10, z11, z12, z13, z14, z15, z16]
        ·
          by_cases h07 : root5 D = 840
          ·
            have z03 : term03 D = 0 := term03_zero D (by omega)
            have z04 : term04 D = 0 := term04_zero D (by omega)
            have z05 : term05 D = 0 := term05_zero D (by omega)
            have z06 : term06 D = 0 := term06_zero D (by omega)
            have z08 : term08 D = 0 := term08_zero D (by omega)
            have z09 : term09 D = 0 := term09_zero D (by omega)
            have z10 : term10 D = 0 := term10_zero D (by omega)
            have z11 : term11 D = 0 := term11_zero D (by omega)
            have z12 : term12 D = 0 := term12_zero D (by omega)
            have z13 : term13 D = 0 := term13_zero D (by omega)
            have z14 : term14 D = 0 := term14_zero D (by omega)
            have z15 : term15 D = 0 := term15_zero D (by omega)
            have z16 : term16 D = 0 := term16_zero D (by omega)
            simp [lookup5, h03, h04, h05, h06, h07, z03, z04, z05, z06, z08, z09, z10, z11, z12, z13, z14, z15, z16]
          ·
            by_cases h08 : root5 D = 68
            ·
              have z03 : term03 D = 0 := term03_zero D (by omega)
              have z04 : term04 D = 0 := term04_zero D (by omega)
              have z05 : term05 D = 0 := term05_zero D (by omega)
              have z06 : term06 D = 0 := term06_zero D (by omega)
              have z07 : term07 D = 0 := term07_zero D (by omega)
              have z09 : term09 D = 0 := term09_zero D (by omega)
              have z10 : term10 D = 0 := term10_zero D (by omega)
              have z11 : term11 D = 0 := term11_zero D (by omega)
              have z12 : term12 D = 0 := term12_zero D (by omega)
              have z13 : term13 D = 0 := term13_zero D (by omega)
              have z14 : term14 D = 0 := term14_zero D (by omega)
              have z15 : term15 D = 0 := term15_zero D (by omega)
              have z16 : term16 D = 0 := term16_zero D (by omega)
              simp [lookup5, h03, h04, h05, h06, h07, h08, z03, z04, z05, z06, z07, z09, z10, z11, z12, z13, z14, z15, z16]
            ·
              by_cases h09 : root5 D = 76
              ·
                have z03 : term03 D = 0 := term03_zero D (by omega)
                have z04 : term04 D = 0 := term04_zero D (by omega)
                have z05 : term05 D = 0 := term05_zero D (by omega)
                have z06 : term06 D = 0 := term06_zero D (by omega)
                have z07 : term07 D = 0 := term07_zero D (by omega)
                have z08 : term08 D = 0 := term08_zero D (by omega)
                have z10 : term10 D = 0 := term10_zero D (by omega)
                have z11 : term11 D = 0 := term11_zero D (by omega)
                have z12 : term12 D = 0 := term12_zero D (by omega)
                have z13 : term13 D = 0 := term13_zero D (by omega)
                have z14 : term14 D = 0 := term14_zero D (by omega)
                have z15 : term15 D = 0 := term15_zero D (by omega)
                have z16 : term16 D = 0 := term16_zero D (by omega)
                simp [lookup5, h03, h04, h05, h06, h07, h08, h09, z03, z04, z05, z06, z07, z08, z10, z11, z12, z13, z14, z15, z16]
              ·
                by_cases h10 : root5 D = 324
                ·
                  have z03 : term03 D = 0 := term03_zero D (by omega)
                  have z04 : term04 D = 0 := term04_zero D (by omega)
                  have z05 : term05 D = 0 := term05_zero D (by omega)
                  have z06 : term06 D = 0 := term06_zero D (by omega)
                  have z07 : term07 D = 0 := term07_zero D (by omega)
                  have z08 : term08 D = 0 := term08_zero D (by omega)
                  have z09 : term09 D = 0 := term09_zero D (by omega)
                  have z11 : term11 D = 0 := term11_zero D (by omega)
                  have z12 : term12 D = 0 := term12_zero D (by omega)
                  have z13 : term13 D = 0 := term13_zero D (by omega)
                  have z14 : term14 D = 0 := term14_zero D (by omega)
                  have z15 : term15 D = 0 := term15_zero D (by omega)
                  have z16 : term16 D = 0 := term16_zero D (by omega)
                  simp [lookup5, h03, h04, h05, h06, h07, h08, h09, h10, z03, z04, z05, z06, z07, z08, z09, z11, z12, z13, z14, z15, z16]
                ·
                  by_cases h11 : root5 D = 332
                  ·
                    have z03 : term03 D = 0 := term03_zero D (by omega)
                    have z04 : term04 D = 0 := term04_zero D (by omega)
                    have z05 : term05 D = 0 := term05_zero D (by omega)
                    have z06 : term06 D = 0 := term06_zero D (by omega)
                    have z07 : term07 D = 0 := term07_zero D (by omega)
                    have z08 : term08 D = 0 := term08_zero D (by omega)
                    have z09 : term09 D = 0 := term09_zero D (by omega)
                    have z10 : term10 D = 0 := term10_zero D (by omega)
                    have z12 : term12 D = 0 := term12_zero D (by omega)
                    have z13 : term13 D = 0 := term13_zero D (by omega)
                    have z14 : term14 D = 0 := term14_zero D (by omega)
                    have z15 : term15 D = 0 := term15_zero D (by omega)
                    have z16 : term16 D = 0 := term16_zero D (by omega)
                    simp [lookup5, h03, h04, h05, h06, h07, h08, h09, h10, h11, z03, z04, z05, z06, z07, z08, z09, z10, z12, z13, z14, z15, z16]
                  ·
                    by_cases h12 : root5 D = 108
                    ·
                      have z03 : term03 D = 0 := term03_zero D (by omega)
                      have z04 : term04 D = 0 := term04_zero D (by omega)
                      have z05 : term05 D = 0 := term05_zero D (by omega)
                      have z06 : term06 D = 0 := term06_zero D (by omega)
                      have z07 : term07 D = 0 := term07_zero D (by omega)
                      have z08 : term08 D = 0 := term08_zero D (by omega)
                      have z09 : term09 D = 0 := term09_zero D (by omega)
                      have z10 : term10 D = 0 := term10_zero D (by omega)
                      have z11 : term11 D = 0 := term11_zero D (by omega)
                      have z13 : term13 D = 0 := term13_zero D (by omega)
                      have z14 : term14 D = 0 := term14_zero D (by omega)
                      have z15 : term15 D = 0 := term15_zero D (by omega)
                      have z16 : term16 D = 0 := term16_zero D (by omega)
                      simp [lookup5, h03, h04, h05, h06, h07, h08, h09, h10, h11, h12, z03, z04, z05, z06, z07, z08, z09, z10, z11, z13, z14, z15, z16]
                    ·
                      by_cases h13 : root5 D = 364
                      ·
                        have z03 : term03 D = 0 := term03_zero D (by omega)
                        have z04 : term04 D = 0 := term04_zero D (by omega)
                        have z05 : term05 D = 0 := term05_zero D (by omega)
                        have z06 : term06 D = 0 := term06_zero D (by omega)
                        have z07 : term07 D = 0 := term07_zero D (by omega)
                        have z08 : term08 D = 0 := term08_zero D (by omega)
                        have z09 : term09 D = 0 := term09_zero D (by omega)
                        have z10 : term10 D = 0 := term10_zero D (by omega)
                        have z11 : term11 D = 0 := term11_zero D (by omega)
                        have z12 : term12 D = 0 := term12_zero D (by omega)
                        have z14 : term14 D = 0 := term14_zero D (by omega)
                        have z15 : term15 D = 0 := term15_zero D (by omega)
                        have z16 : term16 D = 0 := term16_zero D (by omega)
                        simp [lookup5, h03, h04, h05, h06, h07, h08, h09, h10, h11, h12, h13, z03, z04, z05, z06, z07, z08, z09, z10, z11, z12, z14, z15, z16]
                      ·
                        by_cases h14 : root5 D = 492
                        ·
                          have z03 : term03 D = 0 := term03_zero D (by omega)
                          have z04 : term04 D = 0 := term04_zero D (by omega)
                          have z05 : term05 D = 0 := term05_zero D (by omega)
                          have z06 : term06 D = 0 := term06_zero D (by omega)
                          have z07 : term07 D = 0 := term07_zero D (by omega)
                          have z08 : term08 D = 0 := term08_zero D (by omega)
                          have z09 : term09 D = 0 := term09_zero D (by omega)
                          have z10 : term10 D = 0 := term10_zero D (by omega)
                          have z11 : term11 D = 0 := term11_zero D (by omega)
                          have z12 : term12 D = 0 := term12_zero D (by omega)
                          have z13 : term13 D = 0 := term13_zero D (by omega)
                          have z15 : term15 D = 0 := term15_zero D (by omega)
                          have z16 : term16 D = 0 := term16_zero D (by omega)
                          simp [lookup5, h03, h04, h05, h06, h07, h08, h09, h10, h11, h12, h13, h14, z03, z04, z05, z06, z07, z08, z09, z10, z11, z12, z13, z15, z16]
                        ·
                          by_cases h15 : root5 D = 106
                          ·
                            have z03 : term03 D = 0 := term03_zero D (by omega)
                            have z04 : term04 D = 0 := term04_zero D (by omega)
                            have z05 : term05 D = 0 := term05_zero D (by omega)
                            have z06 : term06 D = 0 := term06_zero D (by omega)
                            have z07 : term07 D = 0 := term07_zero D (by omega)
                            have z08 : term08 D = 0 := term08_zero D (by omega)
                            have z09 : term09 D = 0 := term09_zero D (by omega)
                            have z10 : term10 D = 0 := term10_zero D (by omega)
                            have z11 : term11 D = 0 := term11_zero D (by omega)
                            have z12 : term12 D = 0 := term12_zero D (by omega)
                            have z13 : term13 D = 0 := term13_zero D (by omega)
                            have z14 : term14 D = 0 := term14_zero D (by omega)
                            have z16 : term16 D = 0 := term16_zero D (by omega)
                            simp [lookup5, h03, h04, h05, h06, h07, h08, h09, h10, h11, h12, h13, h14, h15, z03, z04, z05, z06, z07, z08, z09, z10, z11, z12, z13, z14, z16]
                          ·
                            by_cases h16 : root5 D = 358
                            ·
                              have z03 : term03 D = 0 := term03_zero D (by omega)
                              have z04 : term04 D = 0 := term04_zero D (by omega)
                              have z05 : term05 D = 0 := term05_zero D (by omega)
                              have z06 : term06 D = 0 := term06_zero D (by omega)
                              have z07 : term07 D = 0 := term07_zero D (by omega)
                              have z08 : term08 D = 0 := term08_zero D (by omega)
                              have z09 : term09 D = 0 := term09_zero D (by omega)
                              have z10 : term10 D = 0 := term10_zero D (by omega)
                              have z11 : term11 D = 0 := term11_zero D (by omega)
                              have z12 : term12 D = 0 := term12_zero D (by omega)
                              have z13 : term13 D = 0 := term13_zero D (by omega)
                              have z14 : term14 D = 0 := term14_zero D (by omega)
                              have z15 : term15 D = 0 := term15_zero D (by omega)
                              simp [lookup5, h03, h04, h05, h06, h07, h08, h09, h10, h11, h12, h13, h14, h15, h16, z03, z04, z05, z06, z07, z08, z09, z10, z11, z12, z13, z14, z15]
                            ·
                              have z03 : term03 D = 0 := term03_zero D h03
                              have z04 : term04 D = 0 := term04_zero D h04
                              have z05 : term05 D = 0 := term05_zero D h05
                              have z06 : term06 D = 0 := term06_zero D h06
                              have z07 : term07 D = 0 := term07_zero D h07
                              have z08 : term08 D = 0 := term08_zero D h08
                              have z09 : term09 D = 0 := term09_zero D h09
                              have z10 : term10 D = 0 := term10_zero D h10
                              have z11 : term11 D = 0 := term11_zero D h11
                              have z12 : term12 D = 0 := term12_zero D h12
                              have z13 : term13 D = 0 := term13_zero D h13
                              have z14 : term14 D = 0 := term14_zero D h14
                              have z15 : term15 D = 0 := term15_zero D h15
                              have z16 : term16 D = 0 := term16_zero D h16
                              simp [lookup5, h03, h04, h05, h06, h07, h08, h09, h10, h11, h12, h13, h14, h15, h16, z03, z04, z05, z06, z07, z08, z09, z10, z11, z12, z13, z14, z15, z16]

/-- One active integer entry per root shape. -/
def rawLookup (D : Configuration (Fin 7) Unit) : ℤ := lookup3 D + lookup5 D

/-- The dispatch is exactly the sum of all 17 original integer terms. -/
theorem totalNumerator_eq_lookup (D : Configuration (Fin 7) Unit) :
    totalNumerator D = rawLookup D := by
  have h3 := group3_dispatch D
  have h5 := group5_dispatch D
  simp only [totalNumerator, terms, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero]
  unfold rawLookup
  linarith

/-- Exact integer numerator obtained by summing over the transparent list of
all orderings. -/
def orderedNumerator (D : Configuration (Fin 7) Unit) : ℤ :=
  (orders.map (fun L => rawLookup (D.pull (orderPos L)))).sum

/-- The 17-block coefficient is the integer numerator divided by the positive
common matrix denominator and the 7! orderings. -/
theorem total_sos_ordered (D : Configuration (Fin 7) Unit) :
    (∑ b, (blocks b).coefficient D) =
      ((orderedNumerator D : ℤ) : ℚ) / ((5040 : ℚ) * commonDenominator) := by
  rw [total_integer]
  unfold symmetrize
  have hperm : (Fintype.card (Equiv.Perm (Fin 7)) : ℚ) = 5040 := by
    rw [Fintype.card_perm]
    norm_num
  rw [hperm]
  simp only [← Finset.sum_div, ← Int.cast_sum, totalNumerator_eq_lookup]
  rw [sum_orders (fun f => rawLookup (D.pull f))]
  unfold orderedNumerator
  ring

end FiniteFlagAlgebra.Flag7Dispatch
