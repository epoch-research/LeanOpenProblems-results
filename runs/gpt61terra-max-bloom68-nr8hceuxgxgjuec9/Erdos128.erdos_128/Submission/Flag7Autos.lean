import Submission.Flag7GroupSymmetry

set_option Elab.async false

/-!
# Explicitly checked vertex-orbit witnesses

The proposed transpositions are merely data. Each adjacency-preservation
check and the image of the orbit representative are verified by the kernel;
there is no assumption about an external automorphism computation.
-/
namespace FiniteFlagAlgebra.Flag7Autos
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7GroupSymmetry
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def a000_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1)]

theorem a000_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 0).edge
      (Flag7Catalog.representative 0).edge a000_0_1 = true ∧ a000_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a000_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 0) 1 =
      groupNumerator (Flag7Catalog.representative 0) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 0) a000_0_1
    (automorphism_of_check _ _ a000_0_1_check.1) 0
  rw [a000_0_1_check.2] at h
  exact h.symm

def a000_0_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 2), (1, 2)]

theorem a000_0_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 0).edge
      (Flag7Catalog.representative 0).edge a000_0_2 = true ∧ a000_0_2 0 = 2 := by
  decide +kernel

/-- The first-position groups 0 and 2 have the same exact sum. -/
theorem a000_0_2_orbit :
    groupNumerator (Flag7Catalog.representative 0) 2 =
      groupNumerator (Flag7Catalog.representative 0) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 0) a000_0_2
    (automorphism_of_check _ _ a000_0_2_check.1) 0
  rw [a000_0_2_check.2] at h
  exact h.symm

def a000_0_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 3), (1, 3), (2, 3)]

theorem a000_0_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 0).edge
      (Flag7Catalog.representative 0).edge a000_0_3 = true ∧ a000_0_3 0 = 3 := by
  decide +kernel

/-- The first-position groups 0 and 3 have the same exact sum. -/
theorem a000_0_3_orbit :
    groupNumerator (Flag7Catalog.representative 0) 3 =
      groupNumerator (Flag7Catalog.representative 0) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 0) a000_0_3
    (automorphism_of_check _ _ a000_0_3_check.1) 0
  rw [a000_0_3_check.2] at h
  exact h.symm

def a000_0_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 4), (1, 4), (2, 4), (3, 4)]

theorem a000_0_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 0).edge
      (Flag7Catalog.representative 0).edge a000_0_4 = true ∧ a000_0_4 0 = 4 := by
  decide +kernel

/-- The first-position groups 0 and 4 have the same exact sum. -/
theorem a000_0_4_orbit :
    groupNumerator (Flag7Catalog.representative 0) 4 =
      groupNumerator (Flag7Catalog.representative 0) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 0) a000_0_4
    (automorphism_of_check _ _ a000_0_4_check.1) 0
  rw [a000_0_4_check.2] at h
  exact h.symm

def a000_0_5 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 5), (1, 5), (2, 5), (3, 5), (4, 5)]

theorem a000_0_5_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 0).edge
      (Flag7Catalog.representative 0).edge a000_0_5 = true ∧ a000_0_5 0 = 5 := by
  decide +kernel

/-- The first-position groups 0 and 5 have the same exact sum. -/
theorem a000_0_5_orbit :
    groupNumerator (Flag7Catalog.representative 0) 5 =
      groupNumerator (Flag7Catalog.representative 0) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 0) a000_0_5
    (automorphism_of_check _ _ a000_0_5_check.1) 0
  rw [a000_0_5_check.2] at h
  exact h.symm

def a000_0_6 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6)]

theorem a000_0_6_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 0).edge
      (Flag7Catalog.representative 0).edge a000_0_6 = true ∧ a000_0_6 0 = 6 := by
  decide +kernel

/-- The first-position groups 0 and 6 have the same exact sum. -/
theorem a000_0_6_orbit :
    groupNumerator (Flag7Catalog.representative 0) 6 =
      groupNumerator (Flag7Catalog.representative 0) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 0) a000_0_6
    (automorphism_of_check _ _ a000_0_6_check.1) 0
  rw [a000_0_6_check.2] at h
  exact h.symm

def a001_0_6 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 6)]

theorem a001_0_6_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 1).edge
      (Flag7Catalog.representative 1).edge a001_0_6 = true ∧ a001_0_6 0 = 6 := by
  decide +kernel

/-- The first-position groups 0 and 6 have the same exact sum. -/
theorem a001_0_6_orbit :
    groupNumerator (Flag7Catalog.representative 1) 6 =
      groupNumerator (Flag7Catalog.representative 1) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 1) a001_0_6
    (automorphism_of_check _ _ a001_0_6_check.1) 0
  rw [a001_0_6_check.2] at h
  exact h.symm

def a001_1_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 2)]

theorem a001_1_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 1).edge
      (Flag7Catalog.representative 1).edge a001_1_2 = true ∧ a001_1_2 1 = 2 := by
  decide +kernel

/-- The first-position groups 1 and 2 have the same exact sum. -/
theorem a001_1_2_orbit :
    groupNumerator (Flag7Catalog.representative 1) 2 =
      groupNumerator (Flag7Catalog.representative 1) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 1) a001_1_2
    (automorphism_of_check _ _ a001_1_2_check.1) 1
  rw [a001_1_2_check.2] at h
  exact h.symm

def a001_1_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 3), (2, 3)]

theorem a001_1_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 1).edge
      (Flag7Catalog.representative 1).edge a001_1_3 = true ∧ a001_1_3 1 = 3 := by
  decide +kernel

/-- The first-position groups 1 and 3 have the same exact sum. -/
theorem a001_1_3_orbit :
    groupNumerator (Flag7Catalog.representative 1) 3 =
      groupNumerator (Flag7Catalog.representative 1) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 1) a001_1_3
    (automorphism_of_check _ _ a001_1_3_check.1) 1
  rw [a001_1_3_check.2] at h
  exact h.symm

def a001_1_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 4), (2, 4), (3, 4)]

theorem a001_1_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 1).edge
      (Flag7Catalog.representative 1).edge a001_1_4 = true ∧ a001_1_4 1 = 4 := by
  decide +kernel

/-- The first-position groups 1 and 4 have the same exact sum. -/
theorem a001_1_4_orbit :
    groupNumerator (Flag7Catalog.representative 1) 4 =
      groupNumerator (Flag7Catalog.representative 1) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 1) a001_1_4
    (automorphism_of_check _ _ a001_1_4_check.1) 1
  rw [a001_1_4_check.2] at h
  exact h.symm

def a001_1_5 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 5), (2, 5), (3, 5), (4, 5)]

theorem a001_1_5_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 1).edge
      (Flag7Catalog.representative 1).edge a001_1_5 = true ∧ a001_1_5 1 = 5 := by
  decide +kernel

/-- The first-position groups 1 and 5 have the same exact sum. -/
theorem a001_1_5_orbit :
    groupNumerator (Flag7Catalog.representative 1) 5 =
      groupNumerator (Flag7Catalog.representative 1) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 1) a001_1_5
    (automorphism_of_check _ _ a001_1_5_check.1) 1
  rw [a001_1_5_check.2] at h
  exact h.symm

def a002_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1)]

theorem a002_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 2).edge
      (Flag7Catalog.representative 2).edge a002_0_1 = true ∧ a002_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a002_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 2) 1 =
      groupNumerator (Flag7Catalog.representative 2) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 2) a002_0_1
    (automorphism_of_check _ _ a002_0_1_check.1) 0
  rw [a002_0_1_check.2] at h
  exact h.symm

def a002_2_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(2, 3)]

theorem a002_2_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 2).edge
      (Flag7Catalog.representative 2).edge a002_2_3 = true ∧ a002_2_3 2 = 3 := by
  decide +kernel

/-- The first-position groups 2 and 3 have the same exact sum. -/
theorem a002_2_3_orbit :
    groupNumerator (Flag7Catalog.representative 2) 3 =
      groupNumerator (Flag7Catalog.representative 2) 2 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 2) a002_2_3
    (automorphism_of_check _ _ a002_2_3_check.1) 2
  rw [a002_2_3_check.2] at h
  exact h.symm

def a002_2_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(2, 4), (3, 4)]

theorem a002_2_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 2).edge
      (Flag7Catalog.representative 2).edge a002_2_4 = true ∧ a002_2_4 2 = 4 := by
  decide +kernel

/-- The first-position groups 2 and 4 have the same exact sum. -/
theorem a002_2_4_orbit :
    groupNumerator (Flag7Catalog.representative 2) 4 =
      groupNumerator (Flag7Catalog.representative 2) 2 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 2) a002_2_4
    (automorphism_of_check _ _ a002_2_4_check.1) 2
  rw [a002_2_4_check.2] at h
  exact h.symm

def a002_2_5 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(2, 5), (3, 5), (4, 5)]

theorem a002_2_5_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 2).edge
      (Flag7Catalog.representative 2).edge a002_2_5 = true ∧ a002_2_5 2 = 5 := by
  decide +kernel

/-- The first-position groups 2 and 5 have the same exact sum. -/
theorem a002_2_5_orbit :
    groupNumerator (Flag7Catalog.representative 2) 5 =
      groupNumerator (Flag7Catalog.representative 2) 2 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 2) a002_2_5
    (automorphism_of_check _ _ a002_2_5_check.1) 2
  rw [a002_2_5_check.2] at h
  exact h.symm

def a003_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1)]

theorem a003_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 3).edge
      (Flag7Catalog.representative 3).edge a003_0_1 = true ∧ a003_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a003_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 3) 1 =
      groupNumerator (Flag7Catalog.representative 3) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 3) a003_0_1
    (automorphism_of_check _ _ a003_0_1_check.1) 0
  rw [a003_0_1_check.2] at h
  exact h.symm

def a003_0_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 2), (1, 2)]

theorem a003_0_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 3).edge
      (Flag7Catalog.representative 3).edge a003_0_2 = true ∧ a003_0_2 0 = 2 := by
  decide +kernel

/-- The first-position groups 0 and 2 have the same exact sum. -/
theorem a003_0_2_orbit :
    groupNumerator (Flag7Catalog.representative 3) 2 =
      groupNumerator (Flag7Catalog.representative 3) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 3) a003_0_2
    (automorphism_of_check _ _ a003_0_2_check.1) 0
  rw [a003_0_2_check.2] at h
  exact h.symm

def a003_3_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(3, 4)]

theorem a003_3_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 3).edge
      (Flag7Catalog.representative 3).edge a003_3_4 = true ∧ a003_3_4 3 = 4 := by
  decide +kernel

/-- The first-position groups 3 and 4 have the same exact sum. -/
theorem a003_3_4_orbit :
    groupNumerator (Flag7Catalog.representative 3) 4 =
      groupNumerator (Flag7Catalog.representative 3) 3 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 3) a003_3_4
    (automorphism_of_check _ _ a003_3_4_check.1) 3
  rw [a003_3_4_check.2] at h
  exact h.symm

def a003_3_5 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(3, 5), (4, 5)]

theorem a003_3_5_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 3).edge
      (Flag7Catalog.representative 3).edge a003_3_5 = true ∧ a003_3_5 3 = 5 := by
  decide +kernel

/-- The first-position groups 3 and 5 have the same exact sum. -/
theorem a003_3_5_orbit :
    groupNumerator (Flag7Catalog.representative 3) 5 =
      groupNumerator (Flag7Catalog.representative 3) 3 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 3) a003_3_5
    (automorphism_of_check _ _ a003_3_5_check.1) 3
  rw [a003_3_5_check.2] at h
  exact h.symm

def a004_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1)]

theorem a004_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 4).edge
      (Flag7Catalog.representative 4).edge a004_0_1 = true ∧ a004_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a004_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 4) 1 =
      groupNumerator (Flag7Catalog.representative 4) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 4) a004_0_1
    (automorphism_of_check _ _ a004_0_1_check.1) 0
  rw [a004_0_1_check.2] at h
  exact h.symm

def a004_0_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 2), (1, 2)]

theorem a004_0_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 4).edge
      (Flag7Catalog.representative 4).edge a004_0_2 = true ∧ a004_0_2 0 = 2 := by
  decide +kernel

/-- The first-position groups 0 and 2 have the same exact sum. -/
theorem a004_0_2_orbit :
    groupNumerator (Flag7Catalog.representative 4) 2 =
      groupNumerator (Flag7Catalog.representative 4) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 4) a004_0_2
    (automorphism_of_check _ _ a004_0_2_check.1) 0
  rw [a004_0_2_check.2] at h
  exact h.symm

def a004_0_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 3), (1, 3), (2, 3)]

theorem a004_0_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 4).edge
      (Flag7Catalog.representative 4).edge a004_0_3 = true ∧ a004_0_3 0 = 3 := by
  decide +kernel

/-- The first-position groups 0 and 3 have the same exact sum. -/
theorem a004_0_3_orbit :
    groupNumerator (Flag7Catalog.representative 4) 3 =
      groupNumerator (Flag7Catalog.representative 4) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 4) a004_0_3
    (automorphism_of_check _ _ a004_0_3_check.1) 0
  rw [a004_0_3_check.2] at h
  exact h.symm

def a004_4_5 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(4, 5)]

theorem a004_4_5_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 4).edge
      (Flag7Catalog.representative 4).edge a004_4_5 = true ∧ a004_4_5 4 = 5 := by
  decide +kernel

/-- The first-position groups 4 and 5 have the same exact sum. -/
theorem a004_4_5_orbit :
    groupNumerator (Flag7Catalog.representative 4) 5 =
      groupNumerator (Flag7Catalog.representative 4) 4 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 4) a004_4_5
    (automorphism_of_check _ _ a004_4_5_check.1) 4
  rw [a004_4_5_check.2] at h
  exact h.symm

def a005_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1)]

theorem a005_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 5).edge
      (Flag7Catalog.representative 5).edge a005_0_1 = true ∧ a005_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a005_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 5) 1 =
      groupNumerator (Flag7Catalog.representative 5) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 5) a005_0_1
    (automorphism_of_check _ _ a005_0_1_check.1) 0
  rw [a005_0_1_check.2] at h
  exact h.symm

def a005_0_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 2), (1, 2)]

theorem a005_0_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 5).edge
      (Flag7Catalog.representative 5).edge a005_0_2 = true ∧ a005_0_2 0 = 2 := by
  decide +kernel

/-- The first-position groups 0 and 2 have the same exact sum. -/
theorem a005_0_2_orbit :
    groupNumerator (Flag7Catalog.representative 5) 2 =
      groupNumerator (Flag7Catalog.representative 5) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 5) a005_0_2
    (automorphism_of_check _ _ a005_0_2_check.1) 0
  rw [a005_0_2_check.2] at h
  exact h.symm

def a005_0_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 3), (1, 3), (2, 3)]

theorem a005_0_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 5).edge
      (Flag7Catalog.representative 5).edge a005_0_3 = true ∧ a005_0_3 0 = 3 := by
  decide +kernel

/-- The first-position groups 0 and 3 have the same exact sum. -/
theorem a005_0_3_orbit :
    groupNumerator (Flag7Catalog.representative 5) 3 =
      groupNumerator (Flag7Catalog.representative 5) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 5) a005_0_3
    (automorphism_of_check _ _ a005_0_3_check.1) 0
  rw [a005_0_3_check.2] at h
  exact h.symm

def a005_0_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 4), (1, 4), (2, 4), (3, 4)]

theorem a005_0_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 5).edge
      (Flag7Catalog.representative 5).edge a005_0_4 = true ∧ a005_0_4 0 = 4 := by
  decide +kernel

/-- The first-position groups 0 and 4 have the same exact sum. -/
theorem a005_0_4_orbit :
    groupNumerator (Flag7Catalog.representative 5) 4 =
      groupNumerator (Flag7Catalog.representative 5) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 5) a005_0_4
    (automorphism_of_check _ _ a005_0_4_check.1) 0
  rw [a005_0_4_check.2] at h
  exact h.symm

def a006_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1)]

theorem a006_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 6).edge
      (Flag7Catalog.representative 6).edge a006_0_1 = true ∧ a006_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a006_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 6) 1 =
      groupNumerator (Flag7Catalog.representative 6) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 6) a006_0_1
    (automorphism_of_check _ _ a006_0_1_check.1) 0
  rw [a006_0_1_check.2] at h
  exact h.symm

def a006_0_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 2), (1, 2)]

theorem a006_0_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 6).edge
      (Flag7Catalog.representative 6).edge a006_0_2 = true ∧ a006_0_2 0 = 2 := by
  decide +kernel

/-- The first-position groups 0 and 2 have the same exact sum. -/
theorem a006_0_2_orbit :
    groupNumerator (Flag7Catalog.representative 6) 2 =
      groupNumerator (Flag7Catalog.representative 6) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 6) a006_0_2
    (automorphism_of_check _ _ a006_0_2_check.1) 0
  rw [a006_0_2_check.2] at h
  exact h.symm

def a006_0_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 3), (1, 3), (2, 3)]

theorem a006_0_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 6).edge
      (Flag7Catalog.representative 6).edge a006_0_3 = true ∧ a006_0_3 0 = 3 := by
  decide +kernel

/-- The first-position groups 0 and 3 have the same exact sum. -/
theorem a006_0_3_orbit :
    groupNumerator (Flag7Catalog.representative 6) 3 =
      groupNumerator (Flag7Catalog.representative 6) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 6) a006_0_3
    (automorphism_of_check _ _ a006_0_3_check.1) 0
  rw [a006_0_3_check.2] at h
  exact h.symm

def a006_0_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 4), (1, 4), (2, 4), (3, 4)]

theorem a006_0_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 6).edge
      (Flag7Catalog.representative 6).edge a006_0_4 = true ∧ a006_0_4 0 = 4 := by
  decide +kernel

/-- The first-position groups 0 and 4 have the same exact sum. -/
theorem a006_0_4_orbit :
    groupNumerator (Flag7Catalog.representative 6) 4 =
      groupNumerator (Flag7Catalog.representative 6) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 6) a006_0_4
    (automorphism_of_check _ _ a006_0_4_check.1) 0
  rw [a006_0_4_check.2] at h
  exact h.symm

def a006_0_5 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 5), (1, 5), (2, 5), (3, 5), (4, 5)]

theorem a006_0_5_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 6).edge
      (Flag7Catalog.representative 6).edge a006_0_5 = true ∧ a006_0_5 0 = 5 := by
  decide +kernel

/-- The first-position groups 0 and 5 have the same exact sum. -/
theorem a006_0_5_orbit :
    groupNumerator (Flag7Catalog.representative 6) 5 =
      groupNumerator (Flag7Catalog.representative 6) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 6) a006_0_5
    (automorphism_of_check _ _ a006_0_5_check.1) 0
  rw [a006_0_5_check.2] at h
  exact h.symm

def a007_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1), (5, 6)]

theorem a007_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 7).edge
      (Flag7Catalog.representative 7).edge a007_0_1 = true ∧ a007_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a007_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 7) 1 =
      groupNumerator (Flag7Catalog.representative 7) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 7) a007_0_1
    (automorphism_of_check _ _ a007_0_1_check.1) 0
  rw [a007_0_1_check.2] at h
  exact h.symm

def a007_0_5 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 5)]

theorem a007_0_5_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 7).edge
      (Flag7Catalog.representative 7).edge a007_0_5 = true ∧ a007_0_5 0 = 5 := by
  decide +kernel

/-- The first-position groups 0 and 5 have the same exact sum. -/
theorem a007_0_5_orbit :
    groupNumerator (Flag7Catalog.representative 7) 5 =
      groupNumerator (Flag7Catalog.representative 7) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 7) a007_0_5
    (automorphism_of_check _ _ a007_0_5_check.1) 0
  rw [a007_0_5_check.2] at h
  exact h.symm

def a007_0_6 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 6), (1, 6), (5, 6)]

theorem a007_0_6_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 7).edge
      (Flag7Catalog.representative 7).edge a007_0_6 = true ∧ a007_0_6 0 = 6 := by
  decide +kernel

/-- The first-position groups 0 and 6 have the same exact sum. -/
theorem a007_0_6_orbit :
    groupNumerator (Flag7Catalog.representative 7) 6 =
      groupNumerator (Flag7Catalog.representative 7) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 7) a007_0_6
    (automorphism_of_check _ _ a007_0_6_check.1) 0
  rw [a007_0_6_check.2] at h
  exact h.symm

def a007_2_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(2, 3)]

theorem a007_2_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 7).edge
      (Flag7Catalog.representative 7).edge a007_2_3 = true ∧ a007_2_3 2 = 3 := by
  decide +kernel

/-- The first-position groups 2 and 3 have the same exact sum. -/
theorem a007_2_3_orbit :
    groupNumerator (Flag7Catalog.representative 7) 3 =
      groupNumerator (Flag7Catalog.representative 7) 2 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 7) a007_2_3
    (automorphism_of_check _ _ a007_2_3_check.1) 2
  rw [a007_2_3_check.2] at h
  exact h.symm

def a007_2_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(2, 4), (3, 4)]

theorem a007_2_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 7).edge
      (Flag7Catalog.representative 7).edge a007_2_4 = true ∧ a007_2_4 2 = 4 := by
  decide +kernel

/-- The first-position groups 2 and 4 have the same exact sum. -/
theorem a007_2_4_orbit :
    groupNumerator (Flag7Catalog.representative 7) 4 =
      groupNumerator (Flag7Catalog.representative 7) 2 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 7) a007_2_4
    (automorphism_of_check _ _ a007_2_4_check.1) 2
  rw [a007_2_4_check.2] at h
  exact h.symm

def a008_0_6 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 6), (1, 5)]

theorem a008_0_6_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 8).edge
      (Flag7Catalog.representative 8).edge a008_0_6 = true ∧ a008_0_6 0 = 6 := by
  decide +kernel

/-- The first-position groups 0 and 6 have the same exact sum. -/
theorem a008_0_6_orbit :
    groupNumerator (Flag7Catalog.representative 8) 6 =
      groupNumerator (Flag7Catalog.representative 8) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 8) a008_0_6
    (automorphism_of_check _ _ a008_0_6_check.1) 0
  rw [a008_0_6_check.2] at h
  exact h.symm

def a008_1_5 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 6), (1, 5)]

theorem a008_1_5_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 8).edge
      (Flag7Catalog.representative 8).edge a008_1_5 = true ∧ a008_1_5 1 = 5 := by
  decide +kernel

/-- The first-position groups 1 and 5 have the same exact sum. -/
theorem a008_1_5_orbit :
    groupNumerator (Flag7Catalog.representative 8) 5 =
      groupNumerator (Flag7Catalog.representative 8) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 8) a008_1_5
    (automorphism_of_check _ _ a008_1_5_check.1) 1
  rw [a008_1_5_check.2] at h
  exact h.symm

def a008_2_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(2, 3)]

theorem a008_2_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 8).edge
      (Flag7Catalog.representative 8).edge a008_2_3 = true ∧ a008_2_3 2 = 3 := by
  decide +kernel

/-- The first-position groups 2 and 3 have the same exact sum. -/
theorem a008_2_3_orbit :
    groupNumerator (Flag7Catalog.representative 8) 3 =
      groupNumerator (Flag7Catalog.representative 8) 2 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 8) a008_2_3
    (automorphism_of_check _ _ a008_2_3_check.1) 2
  rw [a008_2_3_check.2] at h
  exact h.symm

def a008_2_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(2, 4), (3, 4)]

theorem a008_2_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 8).edge
      (Flag7Catalog.representative 8).edge a008_2_4 = true ∧ a008_2_4 2 = 4 := by
  decide +kernel

/-- The first-position groups 2 and 4 have the same exact sum. -/
theorem a008_2_4_orbit :
    groupNumerator (Flag7Catalog.representative 8) 4 =
      groupNumerator (Flag7Catalog.representative 8) 2 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 8) a008_2_4
    (automorphism_of_check _ _ a008_2_4_check.1) 2
  rw [a008_2_4_check.2] at h
  exact h.symm

def a009_0_5 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 5)]

theorem a009_0_5_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 9).edge
      (Flag7Catalog.representative 9).edge a009_0_5 = true ∧ a009_0_5 0 = 5 := by
  decide +kernel

/-- The first-position groups 0 and 5 have the same exact sum. -/
theorem a009_0_5_orbit :
    groupNumerator (Flag7Catalog.representative 9) 5 =
      groupNumerator (Flag7Catalog.representative 9) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 9) a009_0_5
    (automorphism_of_check _ _ a009_0_5_check.1) 0
  rw [a009_0_5_check.2] at h
  exact h.symm

def a009_1_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 2)]

theorem a009_1_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 9).edge
      (Flag7Catalog.representative 9).edge a009_1_2 = true ∧ a009_1_2 1 = 2 := by
  decide +kernel

/-- The first-position groups 1 and 2 have the same exact sum. -/
theorem a009_1_2_orbit :
    groupNumerator (Flag7Catalog.representative 9) 2 =
      groupNumerator (Flag7Catalog.representative 9) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 9) a009_1_2
    (automorphism_of_check _ _ a009_1_2_check.1) 1
  rw [a009_1_2_check.2] at h
  exact h.symm

def a009_3_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(3, 4)]

theorem a009_3_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 9).edge
      (Flag7Catalog.representative 9).edge a009_3_4 = true ∧ a009_3_4 3 = 4 := by
  decide +kernel

/-- The first-position groups 3 and 4 have the same exact sum. -/
theorem a009_3_4_orbit :
    groupNumerator (Flag7Catalog.representative 9) 4 =
      groupNumerator (Flag7Catalog.representative 9) 3 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 9) a009_3_4
    (automorphism_of_check _ _ a009_3_4_check.1) 3
  rw [a009_3_4_check.2] at h
  exact h.symm

def a010_1_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 2)]

theorem a010_1_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 10).edge
      (Flag7Catalog.representative 10).edge a010_1_2 = true ∧ a010_1_2 1 = 2 := by
  decide +kernel

/-- The first-position groups 1 and 2 have the same exact sum. -/
theorem a010_1_2_orbit :
    groupNumerator (Flag7Catalog.representative 10) 2 =
      groupNumerator (Flag7Catalog.representative 10) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 10) a010_1_2
    (automorphism_of_check _ _ a010_1_2_check.1) 1
  rw [a010_1_2_check.2] at h
  exact h.symm

def a010_3_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(3, 4)]

theorem a010_3_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 10).edge
      (Flag7Catalog.representative 10).edge a010_3_4 = true ∧ a010_3_4 3 = 4 := by
  decide +kernel

/-- The first-position groups 3 and 4 have the same exact sum. -/
theorem a010_3_4_orbit :
    groupNumerator (Flag7Catalog.representative 10) 4 =
      groupNumerator (Flag7Catalog.representative 10) 3 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 10) a010_3_4
    (automorphism_of_check _ _ a010_3_4_check.1) 3
  rw [a010_3_4_check.2] at h
  exact h.symm

def a011_0_5 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 5)]

theorem a011_0_5_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 11).edge
      (Flag7Catalog.representative 11).edge a011_0_5 = true ∧ a011_0_5 0 = 5 := by
  decide +kernel

/-- The first-position groups 0 and 5 have the same exact sum. -/
theorem a011_0_5_orbit :
    groupNumerator (Flag7Catalog.representative 11) 5 =
      groupNumerator (Flag7Catalog.representative 11) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 11) a011_0_5
    (automorphism_of_check _ _ a011_0_5_check.1) 0
  rw [a011_0_5_check.2] at h
  exact h.symm

def a011_1_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 2)]

theorem a011_1_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 11).edge
      (Flag7Catalog.representative 11).edge a011_1_2 = true ∧ a011_1_2 1 = 2 := by
  decide +kernel

/-- The first-position groups 1 and 2 have the same exact sum. -/
theorem a011_1_2_orbit :
    groupNumerator (Flag7Catalog.representative 11) 2 =
      groupNumerator (Flag7Catalog.representative 11) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 11) a011_1_2
    (automorphism_of_check _ _ a011_1_2_check.1) 1
  rw [a011_1_2_check.2] at h
  exact h.symm

def a011_1_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 3), (2, 3)]

theorem a011_1_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 11).edge
      (Flag7Catalog.representative 11).edge a011_1_3 = true ∧ a011_1_3 1 = 3 := by
  decide +kernel

/-- The first-position groups 1 and 3 have the same exact sum. -/
theorem a011_1_3_orbit :
    groupNumerator (Flag7Catalog.representative 11) 3 =
      groupNumerator (Flag7Catalog.representative 11) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 11) a011_1_3
    (automorphism_of_check _ _ a011_1_3_check.1) 1
  rw [a011_1_3_check.2] at h
  exact h.symm

def a012_1_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 2)]

theorem a012_1_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 12).edge
      (Flag7Catalog.representative 12).edge a012_1_2 = true ∧ a012_1_2 1 = 2 := by
  decide +kernel

/-- The first-position groups 1 and 2 have the same exact sum. -/
theorem a012_1_2_orbit :
    groupNumerator (Flag7Catalog.representative 12) 2 =
      groupNumerator (Flag7Catalog.representative 12) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 12) a012_1_2
    (automorphism_of_check _ _ a012_1_2_check.1) 1
  rw [a012_1_2_check.2] at h
  exact h.symm

def a012_1_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 3), (2, 3)]

theorem a012_1_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 12).edge
      (Flag7Catalog.representative 12).edge a012_1_3 = true ∧ a012_1_3 1 = 3 := by
  decide +kernel

/-- The first-position groups 1 and 3 have the same exact sum. -/
theorem a012_1_3_orbit :
    groupNumerator (Flag7Catalog.representative 12) 3 =
      groupNumerator (Flag7Catalog.representative 12) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 12) a012_1_3
    (automorphism_of_check _ _ a012_1_3_check.1) 1
  rw [a012_1_3_check.2] at h
  exact h.symm

def a013_0_5 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 5)]

theorem a013_0_5_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 13).edge
      (Flag7Catalog.representative 13).edge a013_0_5 = true ∧ a013_0_5 0 = 5 := by
  decide +kernel

/-- The first-position groups 0 and 5 have the same exact sum. -/
theorem a013_0_5_orbit :
    groupNumerator (Flag7Catalog.representative 13) 5 =
      groupNumerator (Flag7Catalog.representative 13) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 13) a013_0_5
    (automorphism_of_check _ _ a013_0_5_check.1) 0
  rw [a013_0_5_check.2] at h
  exact h.symm

def a013_1_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 2)]

theorem a013_1_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 13).edge
      (Flag7Catalog.representative 13).edge a013_1_2 = true ∧ a013_1_2 1 = 2 := by
  decide +kernel

/-- The first-position groups 1 and 2 have the same exact sum. -/
theorem a013_1_2_orbit :
    groupNumerator (Flag7Catalog.representative 13) 2 =
      groupNumerator (Flag7Catalog.representative 13) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 13) a013_1_2
    (automorphism_of_check _ _ a013_1_2_check.1) 1
  rw [a013_1_2_check.2] at h
  exact h.symm

def a013_1_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 3), (2, 3)]

theorem a013_1_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 13).edge
      (Flag7Catalog.representative 13).edge a013_1_3 = true ∧ a013_1_3 1 = 3 := by
  decide +kernel

/-- The first-position groups 1 and 3 have the same exact sum. -/
theorem a013_1_3_orbit :
    groupNumerator (Flag7Catalog.representative 13) 3 =
      groupNumerator (Flag7Catalog.representative 13) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 13) a013_1_3
    (automorphism_of_check _ _ a013_1_3_check.1) 1
  rw [a013_1_3_check.2] at h
  exact h.symm

def a013_1_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 4), (2, 4), (3, 4)]

theorem a013_1_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 13).edge
      (Flag7Catalog.representative 13).edge a013_1_4 = true ∧ a013_1_4 1 = 4 := by
  decide +kernel

/-- The first-position groups 1 and 4 have the same exact sum. -/
theorem a013_1_4_orbit :
    groupNumerator (Flag7Catalog.representative 13) 4 =
      groupNumerator (Flag7Catalog.representative 13) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 13) a013_1_4
    (automorphism_of_check _ _ a013_1_4_check.1) 1
  rw [a013_1_4_check.2] at h
  exact h.symm

def a014_1_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 2)]

theorem a014_1_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 14).edge
      (Flag7Catalog.representative 14).edge a014_1_2 = true ∧ a014_1_2 1 = 2 := by
  decide +kernel

/-- The first-position groups 1 and 2 have the same exact sum. -/
theorem a014_1_2_orbit :
    groupNumerator (Flag7Catalog.representative 14) 2 =
      groupNumerator (Flag7Catalog.representative 14) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 14) a014_1_2
    (automorphism_of_check _ _ a014_1_2_check.1) 1
  rw [a014_1_2_check.2] at h
  exact h.symm

def a014_1_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 3), (2, 3)]

theorem a014_1_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 14).edge
      (Flag7Catalog.representative 14).edge a014_1_3 = true ∧ a014_1_3 1 = 3 := by
  decide +kernel

/-- The first-position groups 1 and 3 have the same exact sum. -/
theorem a014_1_3_orbit :
    groupNumerator (Flag7Catalog.representative 14) 3 =
      groupNumerator (Flag7Catalog.representative 14) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 14) a014_1_3
    (automorphism_of_check _ _ a014_1_3_check.1) 1
  rw [a014_1_3_check.2] at h
  exact h.symm

def a014_1_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 4), (2, 4), (3, 4)]

theorem a014_1_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 14).edge
      (Flag7Catalog.representative 14).edge a014_1_4 = true ∧ a014_1_4 1 = 4 := by
  decide +kernel

/-- The first-position groups 1 and 4 have the same exact sum. -/
theorem a014_1_4_orbit :
    groupNumerator (Flag7Catalog.representative 14) 4 =
      groupNumerator (Flag7Catalog.representative 14) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 14) a014_1_4
    (automorphism_of_check _ _ a014_1_4_check.1) 1
  rw [a014_1_4_check.2] at h
  exact h.symm

def a015_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1)]

theorem a015_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 15).edge
      (Flag7Catalog.representative 15).edge a015_0_1 = true ∧ a015_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a015_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 15) 1 =
      groupNumerator (Flag7Catalog.representative 15) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 15) a015_0_1
    (automorphism_of_check _ _ a015_0_1_check.1) 0
  rw [a015_0_1_check.2] at h
  exact h.symm

def a015_0_5 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 5), (1, 6)]

theorem a015_0_5_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 15).edge
      (Flag7Catalog.representative 15).edge a015_0_5 = true ∧ a015_0_5 0 = 5 := by
  decide +kernel

/-- The first-position groups 0 and 5 have the same exact sum. -/
theorem a015_0_5_orbit :
    groupNumerator (Flag7Catalog.representative 15) 5 =
      groupNumerator (Flag7Catalog.representative 15) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 15) a015_0_5
    (automorphism_of_check _ _ a015_0_5_check.1) 0
  rw [a015_0_5_check.2] at h
  exact h.symm

def a015_0_6 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 6), (1, 5), (5, 6)]

theorem a015_0_6_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 15).edge
      (Flag7Catalog.representative 15).edge a015_0_6 = true ∧ a015_0_6 0 = 6 := by
  decide +kernel

/-- The first-position groups 0 and 6 have the same exact sum. -/
theorem a015_0_6_orbit :
    groupNumerator (Flag7Catalog.representative 15) 6 =
      groupNumerator (Flag7Catalog.representative 15) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 15) a015_0_6
    (automorphism_of_check _ _ a015_0_6_check.1) 0
  rw [a015_0_6_check.2] at h
  exact h.symm

def a015_2_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(2, 3)]

theorem a015_2_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 15).edge
      (Flag7Catalog.representative 15).edge a015_2_3 = true ∧ a015_2_3 2 = 3 := by
  decide +kernel

/-- The first-position groups 2 and 3 have the same exact sum. -/
theorem a015_2_3_orbit :
    groupNumerator (Flag7Catalog.representative 15) 3 =
      groupNumerator (Flag7Catalog.representative 15) 2 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 15) a015_2_3
    (automorphism_of_check _ _ a015_2_3_check.1) 2
  rw [a015_2_3_check.2] at h
  exact h.symm

def a015_2_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(2, 4), (3, 4)]

theorem a015_2_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 15).edge
      (Flag7Catalog.representative 15).edge a015_2_4 = true ∧ a015_2_4 2 = 4 := by
  decide +kernel

/-- The first-position groups 2 and 4 have the same exact sum. -/
theorem a015_2_4_orbit :
    groupNumerator (Flag7Catalog.representative 15) 4 =
      groupNumerator (Flag7Catalog.representative 15) 2 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 15) a015_2_4
    (automorphism_of_check _ _ a015_2_4_check.1) 2
  rw [a015_2_4_check.2] at h
  exact h.symm

def a016_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1)]

theorem a016_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 16).edge
      (Flag7Catalog.representative 16).edge a016_0_1 = true ∧ a016_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a016_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 16) 1 =
      groupNumerator (Flag7Catalog.representative 16) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 16) a016_0_1
    (automorphism_of_check _ _ a016_0_1_check.1) 0
  rw [a016_0_1_check.2] at h
  exact h.symm

def a016_3_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(3, 4)]

theorem a016_3_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 16).edge
      (Flag7Catalog.representative 16).edge a016_3_4 = true ∧ a016_3_4 3 = 4 := by
  decide +kernel

/-- The first-position groups 3 and 4 have the same exact sum. -/
theorem a016_3_4_orbit :
    groupNumerator (Flag7Catalog.representative 16) 4 =
      groupNumerator (Flag7Catalog.representative 16) 3 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 16) a016_3_4
    (automorphism_of_check _ _ a016_3_4_check.1) 3
  rw [a016_3_4_check.2] at h
  exact h.symm

def a017_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1)]

theorem a017_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 17).edge
      (Flag7Catalog.representative 17).edge a017_0_1 = true ∧ a017_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a017_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 17) 1 =
      groupNumerator (Flag7Catalog.representative 17) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 17) a017_0_1
    (automorphism_of_check _ _ a017_0_1_check.1) 0
  rw [a017_0_1_check.2] at h
  exact h.symm

def a017_0_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 2), (1, 3), (5, 6)]

theorem a017_0_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 17).edge
      (Flag7Catalog.representative 17).edge a017_0_2 = true ∧ a017_0_2 0 = 2 := by
  decide +kernel

/-- The first-position groups 0 and 2 have the same exact sum. -/
theorem a017_0_2_orbit :
    groupNumerator (Flag7Catalog.representative 17) 2 =
      groupNumerator (Flag7Catalog.representative 17) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 17) a017_0_2
    (automorphism_of_check _ _ a017_0_2_check.1) 0
  rw [a017_0_2_check.2] at h
  exact h.symm

def a017_0_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 3), (1, 2), (2, 3), (5, 6)]

theorem a017_0_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 17).edge
      (Flag7Catalog.representative 17).edge a017_0_3 = true ∧ a017_0_3 0 = 3 := by
  decide +kernel

/-- The first-position groups 0 and 3 have the same exact sum. -/
theorem a017_0_3_orbit :
    groupNumerator (Flag7Catalog.representative 17) 3 =
      groupNumerator (Flag7Catalog.representative 17) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 17) a017_0_3
    (automorphism_of_check _ _ a017_0_3_check.1) 0
  rw [a017_0_3_check.2] at h
  exact h.symm

def a017_5_6 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 2), (1, 3), (5, 6)]

theorem a017_5_6_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 17).edge
      (Flag7Catalog.representative 17).edge a017_5_6 = true ∧ a017_5_6 5 = 6 := by
  decide +kernel

/-- The first-position groups 5 and 6 have the same exact sum. -/
theorem a017_5_6_orbit :
    groupNumerator (Flag7Catalog.representative 17) 6 =
      groupNumerator (Flag7Catalog.representative 17) 5 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 17) a017_5_6
    (automorphism_of_check _ _ a017_5_6_check.1) 5
  rw [a017_5_6_check.2] at h
  exact h.symm

def a018_2_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(2, 3)]

theorem a018_2_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 18).edge
      (Flag7Catalog.representative 18).edge a018_2_3 = true ∧ a018_2_3 2 = 3 := by
  decide +kernel

/-- The first-position groups 2 and 3 have the same exact sum. -/
theorem a018_2_3_orbit :
    groupNumerator (Flag7Catalog.representative 18) 3 =
      groupNumerator (Flag7Catalog.representative 18) 2 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 18) a018_2_3
    (automorphism_of_check _ _ a018_2_3_check.1) 2
  rw [a018_2_3_check.2] at h
  exact h.symm

def a019_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1)]

theorem a019_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 19).edge
      (Flag7Catalog.representative 19).edge a019_0_1 = true ∧ a019_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a019_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 19) 1 =
      groupNumerator (Flag7Catalog.representative 19) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 19) a019_0_1
    (automorphism_of_check _ _ a019_0_1_check.1) 0
  rw [a019_0_1_check.2] at h
  exact h.symm

def a019_2_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(2, 3)]

theorem a019_2_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 19).edge
      (Flag7Catalog.representative 19).edge a019_2_3 = true ∧ a019_2_3 2 = 3 := by
  decide +kernel

/-- The first-position groups 2 and 3 have the same exact sum. -/
theorem a019_2_3_orbit :
    groupNumerator (Flag7Catalog.representative 19) 3 =
      groupNumerator (Flag7Catalog.representative 19) 2 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 19) a019_2_3
    (automorphism_of_check _ _ a019_2_3_check.1) 2
  rw [a019_2_3_check.2] at h
  exact h.symm

def a020_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1)]

theorem a020_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 20).edge
      (Flag7Catalog.representative 20).edge a020_0_1 = true ∧ a020_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a020_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 20) 1 =
      groupNumerator (Flag7Catalog.representative 20) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 20) a020_0_1
    (automorphism_of_check _ _ a020_0_1_check.1) 0
  rw [a020_0_1_check.2] at h
  exact h.symm

def a020_2_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(2, 3)]

theorem a020_2_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 20).edge
      (Flag7Catalog.representative 20).edge a020_2_3 = true ∧ a020_2_3 2 = 3 := by
  decide +kernel

/-- The first-position groups 2 and 3 have the same exact sum. -/
theorem a020_2_3_orbit :
    groupNumerator (Flag7Catalog.representative 20) 3 =
      groupNumerator (Flag7Catalog.representative 20) 2 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 20) a020_2_3
    (automorphism_of_check _ _ a020_2_3_check.1) 2
  rw [a020_2_3_check.2] at h
  exact h.symm

def a020_2_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(2, 4), (3, 4)]

theorem a020_2_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 20).edge
      (Flag7Catalog.representative 20).edge a020_2_4 = true ∧ a020_2_4 2 = 4 := by
  decide +kernel

/-- The first-position groups 2 and 4 have the same exact sum. -/
theorem a020_2_4_orbit :
    groupNumerator (Flag7Catalog.representative 20) 4 =
      groupNumerator (Flag7Catalog.representative 20) 2 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 20) a020_2_4
    (automorphism_of_check _ _ a020_2_4_check.1) 2
  rw [a020_2_4_check.2] at h
  exact h.symm

def a021_2_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(2, 3)]

theorem a021_2_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 21).edge
      (Flag7Catalog.representative 21).edge a021_2_3 = true ∧ a021_2_3 2 = 3 := by
  decide +kernel

/-- The first-position groups 2 and 3 have the same exact sum. -/
theorem a021_2_3_orbit :
    groupNumerator (Flag7Catalog.representative 21) 3 =
      groupNumerator (Flag7Catalog.representative 21) 2 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 21) a021_2_3
    (automorphism_of_check _ _ a021_2_3_check.1) 2
  rw [a021_2_3_check.2] at h
  exact h.symm

def a021_2_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(2, 4), (3, 4)]

theorem a021_2_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 21).edge
      (Flag7Catalog.representative 21).edge a021_2_4 = true ∧ a021_2_4 2 = 4 := by
  decide +kernel

/-- The first-position groups 2 and 4 have the same exact sum. -/
theorem a021_2_4_orbit :
    groupNumerator (Flag7Catalog.representative 21) 4 =
      groupNumerator (Flag7Catalog.representative 21) 2 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 21) a021_2_4
    (automorphism_of_check _ _ a021_2_4_check.1) 2
  rw [a021_2_4_check.2] at h
  exact h.symm

def a022_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1)]

theorem a022_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 22).edge
      (Flag7Catalog.representative 22).edge a022_0_1 = true ∧ a022_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a022_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 22) 1 =
      groupNumerator (Flag7Catalog.representative 22) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 22) a022_0_1
    (automorphism_of_check _ _ a022_0_1_check.1) 0
  rw [a022_0_1_check.2] at h
  exact h.symm

def a022_2_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(2, 3)]

theorem a022_2_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 22).edge
      (Flag7Catalog.representative 22).edge a022_2_3 = true ∧ a022_2_3 2 = 3 := by
  decide +kernel

/-- The first-position groups 2 and 3 have the same exact sum. -/
theorem a022_2_3_orbit :
    groupNumerator (Flag7Catalog.representative 22) 3 =
      groupNumerator (Flag7Catalog.representative 22) 2 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 22) a022_2_3
    (automorphism_of_check _ _ a022_2_3_check.1) 2
  rw [a022_2_3_check.2] at h
  exact h.symm

def a022_2_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(2, 4), (3, 4)]

theorem a022_2_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 22).edge
      (Flag7Catalog.representative 22).edge a022_2_4 = true ∧ a022_2_4 2 = 4 := by
  decide +kernel

/-- The first-position groups 2 and 4 have the same exact sum. -/
theorem a022_2_4_orbit :
    groupNumerator (Flag7Catalog.representative 22) 4 =
      groupNumerator (Flag7Catalog.representative 22) 2 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 22) a022_2_4
    (automorphism_of_check _ _ a022_2_4_check.1) 2
  rw [a022_2_4_check.2] at h
  exact h.symm

def a023_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1)]

theorem a023_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 23).edge
      (Flag7Catalog.representative 23).edge a023_0_1 = true ∧ a023_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a023_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 23) 1 =
      groupNumerator (Flag7Catalog.representative 23) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 23) a023_0_1
    (automorphism_of_check _ _ a023_0_1_check.1) 0
  rw [a023_0_1_check.2] at h
  exact h.symm

def a023_0_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 2), (1, 3), (5, 6)]

theorem a023_0_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 23).edge
      (Flag7Catalog.representative 23).edge a023_0_2 = true ∧ a023_0_2 0 = 2 := by
  decide +kernel

/-- The first-position groups 0 and 2 have the same exact sum. -/
theorem a023_0_2_orbit :
    groupNumerator (Flag7Catalog.representative 23) 2 =
      groupNumerator (Flag7Catalog.representative 23) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 23) a023_0_2
    (automorphism_of_check _ _ a023_0_2_check.1) 0
  rw [a023_0_2_check.2] at h
  exact h.symm

def a023_0_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 3), (1, 2), (2, 3), (5, 6)]

theorem a023_0_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 23).edge
      (Flag7Catalog.representative 23).edge a023_0_3 = true ∧ a023_0_3 0 = 3 := by
  decide +kernel

/-- The first-position groups 0 and 3 have the same exact sum. -/
theorem a023_0_3_orbit :
    groupNumerator (Flag7Catalog.representative 23) 3 =
      groupNumerator (Flag7Catalog.representative 23) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 23) a023_0_3
    (automorphism_of_check _ _ a023_0_3_check.1) 0
  rw [a023_0_3_check.2] at h
  exact h.symm

def a023_5_6 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 2), (1, 3), (5, 6)]

theorem a023_5_6_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 23).edge
      (Flag7Catalog.representative 23).edge a023_5_6 = true ∧ a023_5_6 5 = 6 := by
  decide +kernel

/-- The first-position groups 5 and 6 have the same exact sum. -/
theorem a023_5_6_orbit :
    groupNumerator (Flag7Catalog.representative 23) 6 =
      groupNumerator (Flag7Catalog.representative 23) 5 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 23) a023_5_6
    (automorphism_of_check _ _ a023_5_6_check.1) 5
  rw [a023_5_6_check.2] at h
  exact h.symm

def a024_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1)]

theorem a024_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 24).edge
      (Flag7Catalog.representative 24).edge a024_0_1 = true ∧ a024_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a024_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 24) 1 =
      groupNumerator (Flag7Catalog.representative 24) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 24) a024_0_1
    (automorphism_of_check _ _ a024_0_1_check.1) 0
  rw [a024_0_1_check.2] at h
  exact h.symm

def a024_2_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(2, 3)]

theorem a024_2_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 24).edge
      (Flag7Catalog.representative 24).edge a024_2_3 = true ∧ a024_2_3 2 = 3 := by
  decide +kernel

/-- The first-position groups 2 and 3 have the same exact sum. -/
theorem a024_2_3_orbit :
    groupNumerator (Flag7Catalog.representative 24) 3 =
      groupNumerator (Flag7Catalog.representative 24) 2 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 24) a024_2_3
    (automorphism_of_check _ _ a024_2_3_check.1) 2
  rw [a024_2_3_check.2] at h
  exact h.symm

def a024_2_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(2, 4), (3, 4)]

theorem a024_2_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 24).edge
      (Flag7Catalog.representative 24).edge a024_2_4 = true ∧ a024_2_4 2 = 4 := by
  decide +kernel

/-- The first-position groups 2 and 4 have the same exact sum. -/
theorem a024_2_4_orbit :
    groupNumerator (Flag7Catalog.representative 24) 4 =
      groupNumerator (Flag7Catalog.representative 24) 2 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 24) a024_2_4
    (automorphism_of_check _ _ a024_2_4_check.1) 2
  rw [a024_2_4_check.2] at h
  exact h.symm

def a025_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1)]

theorem a025_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 25).edge
      (Flag7Catalog.representative 25).edge a025_0_1 = true ∧ a025_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a025_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 25) 1 =
      groupNumerator (Flag7Catalog.representative 25) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 25) a025_0_1
    (automorphism_of_check _ _ a025_0_1_check.1) 0
  rw [a025_0_1_check.2] at h
  exact h.symm

def a025_0_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 2), (1, 2)]

theorem a025_0_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 25).edge
      (Flag7Catalog.representative 25).edge a025_0_2 = true ∧ a025_0_2 0 = 2 := by
  decide +kernel

/-- The first-position groups 0 and 2 have the same exact sum. -/
theorem a025_0_2_orbit :
    groupNumerator (Flag7Catalog.representative 25) 2 =
      groupNumerator (Flag7Catalog.representative 25) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 25) a025_0_2
    (automorphism_of_check _ _ a025_0_2_check.1) 0
  rw [a025_0_2_check.2] at h
  exact h.symm

def a025_3_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(3, 4)]

theorem a025_3_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 25).edge
      (Flag7Catalog.representative 25).edge a025_3_4 = true ∧ a025_3_4 3 = 4 := by
  decide +kernel

/-- The first-position groups 3 and 4 have the same exact sum. -/
theorem a025_3_4_orbit :
    groupNumerator (Flag7Catalog.representative 25) 4 =
      groupNumerator (Flag7Catalog.representative 25) 3 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 25) a025_3_4
    (automorphism_of_check _ _ a025_3_4_check.1) 3
  rw [a025_3_4_check.2] at h
  exact h.symm

def a025_5_6 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(5, 6)]

theorem a025_5_6_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 25).edge
      (Flag7Catalog.representative 25).edge a025_5_6 = true ∧ a025_5_6 5 = 6 := by
  decide +kernel

/-- The first-position groups 5 and 6 have the same exact sum. -/
theorem a025_5_6_orbit :
    groupNumerator (Flag7Catalog.representative 25) 6 =
      groupNumerator (Flag7Catalog.representative 25) 5 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 25) a025_5_6
    (automorphism_of_check _ _ a025_5_6_check.1) 5
  rw [a025_5_6_check.2] at h
  exact h.symm

def a026_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1)]

theorem a026_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 26).edge
      (Flag7Catalog.representative 26).edge a026_0_1 = true ∧ a026_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a026_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 26) 1 =
      groupNumerator (Flag7Catalog.representative 26) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 26) a026_0_1
    (automorphism_of_check _ _ a026_0_1_check.1) 0
  rw [a026_0_1_check.2] at h
  exact h.symm

def a026_2_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(2, 3), (5, 6)]

theorem a026_2_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 26).edge
      (Flag7Catalog.representative 26).edge a026_2_3 = true ∧ a026_2_3 2 = 3 := by
  decide +kernel

/-- The first-position groups 2 and 3 have the same exact sum. -/
theorem a026_2_3_orbit :
    groupNumerator (Flag7Catalog.representative 26) 3 =
      groupNumerator (Flag7Catalog.representative 26) 2 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 26) a026_2_3
    (automorphism_of_check _ _ a026_2_3_check.1) 2
  rw [a026_2_3_check.2] at h
  exact h.symm

def a026_5_6 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(2, 3), (5, 6)]

theorem a026_5_6_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 26).edge
      (Flag7Catalog.representative 26).edge a026_5_6 = true ∧ a026_5_6 5 = 6 := by
  decide +kernel

/-- The first-position groups 5 and 6 have the same exact sum. -/
theorem a026_5_6_orbit :
    groupNumerator (Flag7Catalog.representative 26) 6 =
      groupNumerator (Flag7Catalog.representative 26) 5 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 26) a026_5_6
    (automorphism_of_check _ _ a026_5_6_check.1) 5
  rw [a026_5_6_check.2] at h
  exact h.symm

def a027_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1)]

theorem a027_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 27).edge
      (Flag7Catalog.representative 27).edge a027_0_1 = true ∧ a027_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a027_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 27) 1 =
      groupNumerator (Flag7Catalog.representative 27) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 27) a027_0_1
    (automorphism_of_check _ _ a027_0_1_check.1) 0
  rw [a027_0_1_check.2] at h
  exact h.symm

def a027_0_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 2), (1, 2)]

theorem a027_0_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 27).edge
      (Flag7Catalog.representative 27).edge a027_0_2 = true ∧ a027_0_2 0 = 2 := by
  decide +kernel

/-- The first-position groups 0 and 2 have the same exact sum. -/
theorem a027_0_2_orbit :
    groupNumerator (Flag7Catalog.representative 27) 2 =
      groupNumerator (Flag7Catalog.representative 27) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 27) a027_0_2
    (automorphism_of_check _ _ a027_0_2_check.1) 0
  rw [a027_0_2_check.2] at h
  exact h.symm

def a028_1_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 2)]

theorem a028_1_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 28).edge
      (Flag7Catalog.representative 28).edge a028_1_2 = true ∧ a028_1_2 1 = 2 := by
  decide +kernel

/-- The first-position groups 1 and 2 have the same exact sum. -/
theorem a028_1_2_orbit :
    groupNumerator (Flag7Catalog.representative 28) 2 =
      groupNumerator (Flag7Catalog.representative 28) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 28) a028_1_2
    (automorphism_of_check _ _ a028_1_2_check.1) 1
  rw [a028_1_2_check.2] at h
  exact h.symm

def a028_1_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 3), (2, 4), (5, 6)]

theorem a028_1_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 28).edge
      (Flag7Catalog.representative 28).edge a028_1_3 = true ∧ a028_1_3 1 = 3 := by
  decide +kernel

/-- The first-position groups 1 and 3 have the same exact sum. -/
theorem a028_1_3_orbit :
    groupNumerator (Flag7Catalog.representative 28) 3 =
      groupNumerator (Flag7Catalog.representative 28) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 28) a028_1_3
    (automorphism_of_check _ _ a028_1_3_check.1) 1
  rw [a028_1_3_check.2] at h
  exact h.symm

def a028_1_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 4), (2, 3), (3, 4), (5, 6)]

theorem a028_1_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 28).edge
      (Flag7Catalog.representative 28).edge a028_1_4 = true ∧ a028_1_4 1 = 4 := by
  decide +kernel

/-- The first-position groups 1 and 4 have the same exact sum. -/
theorem a028_1_4_orbit :
    groupNumerator (Flag7Catalog.representative 28) 4 =
      groupNumerator (Flag7Catalog.representative 28) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 28) a028_1_4
    (automorphism_of_check _ _ a028_1_4_check.1) 1
  rw [a028_1_4_check.2] at h
  exact h.symm

def a028_5_6 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 3), (2, 4), (5, 6)]

theorem a028_5_6_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 28).edge
      (Flag7Catalog.representative 28).edge a028_5_6 = true ∧ a028_5_6 5 = 6 := by
  decide +kernel

/-- The first-position groups 5 and 6 have the same exact sum. -/
theorem a028_5_6_orbit :
    groupNumerator (Flag7Catalog.representative 28) 6 =
      groupNumerator (Flag7Catalog.representative 28) 5 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 28) a028_5_6
    (automorphism_of_check _ _ a028_5_6_check.1) 5
  rw [a028_5_6_check.2] at h
  exact h.symm

def a029_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1)]

theorem a029_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 29).edge
      (Flag7Catalog.representative 29).edge a029_0_1 = true ∧ a029_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a029_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 29) 1 =
      groupNumerator (Flag7Catalog.representative 29) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 29) a029_0_1
    (automorphism_of_check _ _ a029_0_1_check.1) 0
  rw [a029_0_1_check.2] at h
  exact h.symm

def a029_3_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(3, 4)]

theorem a029_3_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 29).edge
      (Flag7Catalog.representative 29).edge a029_3_4 = true ∧ a029_3_4 3 = 4 := by
  decide +kernel

/-- The first-position groups 3 and 4 have the same exact sum. -/
theorem a029_3_4_orbit :
    groupNumerator (Flag7Catalog.representative 29) 4 =
      groupNumerator (Flag7Catalog.representative 29) 3 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 29) a029_3_4
    (automorphism_of_check _ _ a029_3_4_check.1) 3
  rw [a029_3_4_check.2] at h
  exact h.symm

def a030_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1)]

theorem a030_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 30).edge
      (Flag7Catalog.representative 30).edge a030_0_1 = true ∧ a030_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a030_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 30) 1 =
      groupNumerator (Flag7Catalog.representative 30) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 30) a030_0_1
    (automorphism_of_check _ _ a030_0_1_check.1) 0
  rw [a030_0_1_check.2] at h
  exact h.symm

def a030_0_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 2), (1, 2)]

theorem a030_0_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 30).edge
      (Flag7Catalog.representative 30).edge a030_0_2 = true ∧ a030_0_2 0 = 2 := by
  decide +kernel

/-- The first-position groups 0 and 2 have the same exact sum. -/
theorem a030_0_2_orbit :
    groupNumerator (Flag7Catalog.representative 30) 2 =
      groupNumerator (Flag7Catalog.representative 30) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 30) a030_0_2
    (automorphism_of_check _ _ a030_0_2_check.1) 0
  rw [a030_0_2_check.2] at h
  exact h.symm

def a030_3_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(3, 4)]

theorem a030_3_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 30).edge
      (Flag7Catalog.representative 30).edge a030_3_4 = true ∧ a030_3_4 3 = 4 := by
  decide +kernel

/-- The first-position groups 3 and 4 have the same exact sum. -/
theorem a030_3_4_orbit :
    groupNumerator (Flag7Catalog.representative 30) 4 =
      groupNumerator (Flag7Catalog.representative 30) 3 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 30) a030_3_4
    (automorphism_of_check _ _ a030_3_4_check.1) 3
  rw [a030_3_4_check.2] at h
  exact h.symm

def a031_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1)]

theorem a031_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 31).edge
      (Flag7Catalog.representative 31).edge a031_0_1 = true ∧ a031_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a031_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 31) 1 =
      groupNumerator (Flag7Catalog.representative 31) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 31) a031_0_1
    (automorphism_of_check _ _ a031_0_1_check.1) 0
  rw [a031_0_1_check.2] at h
  exact h.symm

def a031_0_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 2), (1, 2)]

theorem a031_0_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 31).edge
      (Flag7Catalog.representative 31).edge a031_0_2 = true ∧ a031_0_2 0 = 2 := by
  decide +kernel

/-- The first-position groups 0 and 2 have the same exact sum. -/
theorem a031_0_2_orbit :
    groupNumerator (Flag7Catalog.representative 31) 2 =
      groupNumerator (Flag7Catalog.representative 31) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 31) a031_0_2
    (automorphism_of_check _ _ a031_0_2_check.1) 0
  rw [a031_0_2_check.2] at h
  exact h.symm

def a031_0_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 3), (1, 3), (2, 3)]

theorem a031_0_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 31).edge
      (Flag7Catalog.representative 31).edge a031_0_3 = true ∧ a031_0_3 0 = 3 := by
  decide +kernel

/-- The first-position groups 0 and 3 have the same exact sum. -/
theorem a031_0_3_orbit :
    groupNumerator (Flag7Catalog.representative 31) 3 =
      groupNumerator (Flag7Catalog.representative 31) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 31) a031_0_3
    (automorphism_of_check _ _ a031_0_3_check.1) 0
  rw [a031_0_3_check.2] at h
  exact h.symm

def a031_5_6 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(5, 6)]

theorem a031_5_6_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 31).edge
      (Flag7Catalog.representative 31).edge a031_5_6 = true ∧ a031_5_6 5 = 6 := by
  decide +kernel

/-- The first-position groups 5 and 6 have the same exact sum. -/
theorem a031_5_6_orbit :
    groupNumerator (Flag7Catalog.representative 31) 6 =
      groupNumerator (Flag7Catalog.representative 31) 5 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 31) a031_5_6
    (automorphism_of_check _ _ a031_5_6_check.1) 5
  rw [a031_5_6_check.2] at h
  exact h.symm

def a032_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1)]

theorem a032_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 32).edge
      (Flag7Catalog.representative 32).edge a032_0_1 = true ∧ a032_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a032_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 32) 1 =
      groupNumerator (Flag7Catalog.representative 32) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 32) a032_0_1
    (automorphism_of_check _ _ a032_0_1_check.1) 0
  rw [a032_0_1_check.2] at h
  exact h.symm

def a032_0_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 2), (1, 2)]

theorem a032_0_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 32).edge
      (Flag7Catalog.representative 32).edge a032_0_2 = true ∧ a032_0_2 0 = 2 := by
  decide +kernel

/-- The first-position groups 0 and 2 have the same exact sum. -/
theorem a032_0_2_orbit :
    groupNumerator (Flag7Catalog.representative 32) 2 =
      groupNumerator (Flag7Catalog.representative 32) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 32) a032_0_2
    (automorphism_of_check _ _ a032_0_2_check.1) 0
  rw [a032_0_2_check.2] at h
  exact h.symm

def a032_3_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(3, 4), (5, 6)]

theorem a032_3_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 32).edge
      (Flag7Catalog.representative 32).edge a032_3_4 = true ∧ a032_3_4 3 = 4 := by
  decide +kernel

/-- The first-position groups 3 and 4 have the same exact sum. -/
theorem a032_3_4_orbit :
    groupNumerator (Flag7Catalog.representative 32) 4 =
      groupNumerator (Flag7Catalog.representative 32) 3 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 32) a032_3_4
    (automorphism_of_check _ _ a032_3_4_check.1) 3
  rw [a032_3_4_check.2] at h
  exact h.symm

def a032_5_6 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(3, 4), (5, 6)]

theorem a032_5_6_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 32).edge
      (Flag7Catalog.representative 32).edge a032_5_6 = true ∧ a032_5_6 5 = 6 := by
  decide +kernel

/-- The first-position groups 5 and 6 have the same exact sum. -/
theorem a032_5_6_orbit :
    groupNumerator (Flag7Catalog.representative 32) 6 =
      groupNumerator (Flag7Catalog.representative 32) 5 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 32) a032_5_6
    (automorphism_of_check _ _ a032_5_6_check.1) 5
  rw [a032_5_6_check.2] at h
  exact h.symm

def a033_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1)]

theorem a033_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 33).edge
      (Flag7Catalog.representative 33).edge a033_0_1 = true ∧ a033_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a033_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 33) 1 =
      groupNumerator (Flag7Catalog.representative 33) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 33) a033_0_1
    (automorphism_of_check _ _ a033_0_1_check.1) 0
  rw [a033_0_1_check.2] at h
  exact h.symm

def a033_0_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 2), (1, 2)]

theorem a033_0_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 33).edge
      (Flag7Catalog.representative 33).edge a033_0_2 = true ∧ a033_0_2 0 = 2 := by
  decide +kernel

/-- The first-position groups 0 and 2 have the same exact sum. -/
theorem a033_0_2_orbit :
    groupNumerator (Flag7Catalog.representative 33) 2 =
      groupNumerator (Flag7Catalog.representative 33) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 33) a033_0_2
    (automorphism_of_check _ _ a033_0_2_check.1) 0
  rw [a033_0_2_check.2] at h
  exact h.symm

def a033_0_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 3), (1, 3), (2, 3)]

theorem a033_0_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 33).edge
      (Flag7Catalog.representative 33).edge a033_0_3 = true ∧ a033_0_3 0 = 3 := by
  decide +kernel

/-- The first-position groups 0 and 3 have the same exact sum. -/
theorem a033_0_3_orbit :
    groupNumerator (Flag7Catalog.representative 33) 3 =
      groupNumerator (Flag7Catalog.representative 33) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 33) a033_0_3
    (automorphism_of_check _ _ a033_0_3_check.1) 0
  rw [a033_0_3_check.2] at h
  exact h.symm

def a034_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1)]

theorem a034_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 34).edge
      (Flag7Catalog.representative 34).edge a034_0_1 = true ∧ a034_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a034_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 34) 1 =
      groupNumerator (Flag7Catalog.representative 34) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 34) a034_0_1
    (automorphism_of_check _ _ a034_0_1_check.1) 0
  rw [a034_0_1_check.2] at h
  exact h.symm

def a034_0_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 2), (1, 2)]

theorem a034_0_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 34).edge
      (Flag7Catalog.representative 34).edge a034_0_2 = true ∧ a034_0_2 0 = 2 := by
  decide +kernel

/-- The first-position groups 0 and 2 have the same exact sum. -/
theorem a034_0_2_orbit :
    groupNumerator (Flag7Catalog.representative 34) 2 =
      groupNumerator (Flag7Catalog.representative 34) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 34) a034_0_2
    (automorphism_of_check _ _ a034_0_2_check.1) 0
  rw [a034_0_2_check.2] at h
  exact h.symm

def a034_0_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 3), (1, 3), (2, 3)]

theorem a034_0_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 34).edge
      (Flag7Catalog.representative 34).edge a034_0_3 = true ∧ a034_0_3 0 = 3 := by
  decide +kernel

/-- The first-position groups 0 and 3 have the same exact sum. -/
theorem a034_0_3_orbit :
    groupNumerator (Flag7Catalog.representative 34) 3 =
      groupNumerator (Flag7Catalog.representative 34) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 34) a034_0_3
    (automorphism_of_check _ _ a034_0_3_check.1) 0
  rw [a034_0_3_check.2] at h
  exact h.symm

def a034_0_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 4), (1, 4), (2, 4), (3, 4)]

theorem a034_0_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 34).edge
      (Flag7Catalog.representative 34).edge a034_0_4 = true ∧ a034_0_4 0 = 4 := by
  decide +kernel

/-- The first-position groups 0 and 4 have the same exact sum. -/
theorem a034_0_4_orbit :
    groupNumerator (Flag7Catalog.representative 34) 4 =
      groupNumerator (Flag7Catalog.representative 34) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 34) a034_0_4
    (automorphism_of_check _ _ a034_0_4_check.1) 0
  rw [a034_0_4_check.2] at h
  exact h.symm

def a034_5_6 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(5, 6)]

theorem a034_5_6_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 34).edge
      (Flag7Catalog.representative 34).edge a034_5_6 = true ∧ a034_5_6 5 = 6 := by
  decide +kernel

/-- The first-position groups 5 and 6 have the same exact sum. -/
theorem a034_5_6_orbit :
    groupNumerator (Flag7Catalog.representative 34) 6 =
      groupNumerator (Flag7Catalog.representative 34) 5 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 34) a034_5_6
    (automorphism_of_check _ _ a034_5_6_check.1) 5
  rw [a034_5_6_check.2] at h
  exact h.symm

def a035_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1), (4, 5)]

theorem a035_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 35).edge
      (Flag7Catalog.representative 35).edge a035_0_1 = true ∧ a035_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a035_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 35) 1 =
      groupNumerator (Flag7Catalog.representative 35) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 35) a035_0_1
    (automorphism_of_check _ _ a035_0_1_check.1) 0
  rw [a035_0_1_check.2] at h
  exact h.symm

def a035_2_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(2, 3)]

theorem a035_2_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 35).edge
      (Flag7Catalog.representative 35).edge a035_2_3 = true ∧ a035_2_3 2 = 3 := by
  decide +kernel

/-- The first-position groups 2 and 3 have the same exact sum. -/
theorem a035_2_3_orbit :
    groupNumerator (Flag7Catalog.representative 35) 3 =
      groupNumerator (Flag7Catalog.representative 35) 2 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 35) a035_2_3
    (automorphism_of_check _ _ a035_2_3_check.1) 2
  rw [a035_2_3_check.2] at h
  exact h.symm

def a035_4_5 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1), (4, 5)]

theorem a035_4_5_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 35).edge
      (Flag7Catalog.representative 35).edge a035_4_5 = true ∧ a035_4_5 4 = 5 := by
  decide +kernel

/-- The first-position groups 4 and 5 have the same exact sum. -/
theorem a035_4_5_orbit :
    groupNumerator (Flag7Catalog.representative 35) 5 =
      groupNumerator (Flag7Catalog.representative 35) 4 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 35) a035_4_5
    (automorphism_of_check _ _ a035_4_5_check.1) 4
  rw [a035_4_5_check.2] at h
  exact h.symm

def a036_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1), (4, 5)]

theorem a036_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 36).edge
      (Flag7Catalog.representative 36).edge a036_0_1 = true ∧ a036_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a036_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 36) 1 =
      groupNumerator (Flag7Catalog.representative 36) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 36) a036_0_1
    (automorphism_of_check _ _ a036_0_1_check.1) 0
  rw [a036_0_1_check.2] at h
  exact h.symm

def a036_0_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 2), (1, 2), (4, 6), (5, 6)]

theorem a036_0_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 36).edge
      (Flag7Catalog.representative 36).edge a036_0_2 = true ∧ a036_0_2 0 = 2 := by
  decide +kernel

/-- The first-position groups 0 and 2 have the same exact sum. -/
theorem a036_0_2_orbit :
    groupNumerator (Flag7Catalog.representative 36) 2 =
      groupNumerator (Flag7Catalog.representative 36) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 36) a036_0_2
    (automorphism_of_check _ _ a036_0_2_check.1) 0
  rw [a036_0_2_check.2] at h
  exact h.symm

def a036_0_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 4)]

theorem a036_0_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 36).edge
      (Flag7Catalog.representative 36).edge a036_0_4 = true ∧ a036_0_4 0 = 4 := by
  decide +kernel

/-- The first-position groups 0 and 4 have the same exact sum. -/
theorem a036_0_4_orbit :
    groupNumerator (Flag7Catalog.representative 36) 4 =
      groupNumerator (Flag7Catalog.representative 36) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 36) a036_0_4
    (automorphism_of_check _ _ a036_0_4_check.1) 0
  rw [a036_0_4_check.2] at h
  exact h.symm

def a036_0_5 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 5), (1, 5), (4, 5)]

theorem a036_0_5_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 36).edge
      (Flag7Catalog.representative 36).edge a036_0_5 = true ∧ a036_0_5 0 = 5 := by
  decide +kernel

/-- The first-position groups 0 and 5 have the same exact sum. -/
theorem a036_0_5_orbit :
    groupNumerator (Flag7Catalog.representative 36) 5 =
      groupNumerator (Flag7Catalog.representative 36) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 36) a036_0_5
    (automorphism_of_check _ _ a036_0_5_check.1) 0
  rw [a036_0_5_check.2] at h
  exact h.symm

def a036_0_6 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 6), (1, 6), (2, 6), (4, 6), (5, 6)]

theorem a036_0_6_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 36).edge
      (Flag7Catalog.representative 36).edge a036_0_6 = true ∧ a036_0_6 0 = 6 := by
  decide +kernel

/-- The first-position groups 0 and 6 have the same exact sum. -/
theorem a036_0_6_orbit :
    groupNumerator (Flag7Catalog.representative 36) 6 =
      groupNumerator (Flag7Catalog.representative 36) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 36) a036_0_6
    (automorphism_of_check _ _ a036_0_6_check.1) 0
  rw [a036_0_6_check.2] at h
  exact h.symm

def a037_0_6 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 6), (2, 4)]

theorem a037_0_6_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 37).edge
      (Flag7Catalog.representative 37).edge a037_0_6 = true ∧ a037_0_6 0 = 6 := by
  decide +kernel

/-- The first-position groups 0 and 6 have the same exact sum. -/
theorem a037_0_6_orbit :
    groupNumerator (Flag7Catalog.representative 37) 6 =
      groupNumerator (Flag7Catalog.representative 37) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 37) a037_0_6
    (automorphism_of_check _ _ a037_0_6_check.1) 0
  rw [a037_0_6_check.2] at h
  exact h.symm

def a037_1_5 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 5)]

theorem a037_1_5_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 37).edge
      (Flag7Catalog.representative 37).edge a037_1_5 = true ∧ a037_1_5 1 = 5 := by
  decide +kernel

/-- The first-position groups 1 and 5 have the same exact sum. -/
theorem a037_1_5_orbit :
    groupNumerator (Flag7Catalog.representative 37) 5 =
      groupNumerator (Flag7Catalog.representative 37) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 37) a037_1_5
    (automorphism_of_check _ _ a037_1_5_check.1) 1
  rw [a037_1_5_check.2] at h
  exact h.symm

def a037_2_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 6), (2, 4)]

theorem a037_2_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 37).edge
      (Flag7Catalog.representative 37).edge a037_2_4 = true ∧ a037_2_4 2 = 4 := by
  decide +kernel

/-- The first-position groups 2 and 4 have the same exact sum. -/
theorem a037_2_4_orbit :
    groupNumerator (Flag7Catalog.representative 37) 4 =
      groupNumerator (Flag7Catalog.representative 37) 2 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 37) a037_2_4
    (automorphism_of_check _ _ a037_2_4_check.1) 2
  rw [a037_2_4_check.2] at h
  exact h.symm

def a038_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1), (4, 5)]

theorem a038_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 38).edge
      (Flag7Catalog.representative 38).edge a038_0_1 = true ∧ a038_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a038_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 38) 1 =
      groupNumerator (Flag7Catalog.representative 38) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 38) a038_0_1
    (automorphism_of_check _ _ a038_0_1_check.1) 0
  rw [a038_0_1_check.2] at h
  exact h.symm

def a038_4_5 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1), (4, 5)]

theorem a038_4_5_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 38).edge
      (Flag7Catalog.representative 38).edge a038_4_5 = true ∧ a038_4_5 4 = 5 := by
  decide +kernel

/-- The first-position groups 4 and 5 have the same exact sum. -/
theorem a038_4_5_orbit :
    groupNumerator (Flag7Catalog.representative 38) 5 =
      groupNumerator (Flag7Catalog.representative 38) 4 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 38) a038_4_5
    (automorphism_of_check _ _ a038_4_5_check.1) 4
  rw [a038_4_5_check.2] at h
  exact h.symm

def a039_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1), (4, 5)]

theorem a039_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 39).edge
      (Flag7Catalog.representative 39).edge a039_0_1 = true ∧ a039_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a039_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 39) 1 =
      groupNumerator (Flag7Catalog.representative 39) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 39) a039_0_1
    (automorphism_of_check _ _ a039_0_1_check.1) 0
  rw [a039_0_1_check.2] at h
  exact h.symm

def a039_0_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 4)]

theorem a039_0_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 39).edge
      (Flag7Catalog.representative 39).edge a039_0_4 = true ∧ a039_0_4 0 = 4 := by
  decide +kernel

/-- The first-position groups 0 and 4 have the same exact sum. -/
theorem a039_0_4_orbit :
    groupNumerator (Flag7Catalog.representative 39) 4 =
      groupNumerator (Flag7Catalog.representative 39) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 39) a039_0_4
    (automorphism_of_check _ _ a039_0_4_check.1) 0
  rw [a039_0_4_check.2] at h
  exact h.symm

def a039_0_5 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 5), (1, 5), (4, 5)]

theorem a039_0_5_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 39).edge
      (Flag7Catalog.representative 39).edge a039_0_5 = true ∧ a039_0_5 0 = 5 := by
  decide +kernel

/-- The first-position groups 0 and 5 have the same exact sum. -/
theorem a039_0_5_orbit :
    groupNumerator (Flag7Catalog.representative 39) 5 =
      groupNumerator (Flag7Catalog.representative 39) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 39) a039_0_5
    (automorphism_of_check _ _ a039_0_5_check.1) 0
  rw [a039_0_5_check.2] at h
  exact h.symm

def a039_2_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(2, 3)]

theorem a039_2_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 39).edge
      (Flag7Catalog.representative 39).edge a039_2_3 = true ∧ a039_2_3 2 = 3 := by
  decide +kernel

/-- The first-position groups 2 and 3 have the same exact sum. -/
theorem a039_2_3_orbit :
    groupNumerator (Flag7Catalog.representative 39) 3 =
      groupNumerator (Flag7Catalog.representative 39) 2 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 39) a039_2_3
    (automorphism_of_check _ _ a039_2_3_check.1) 2
  rw [a039_2_3_check.2] at h
  exact h.symm

def a040_1_5 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 5)]

theorem a040_1_5_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 40).edge
      (Flag7Catalog.representative 40).edge a040_1_5 = true ∧ a040_1_5 1 = 5 := by
  decide +kernel

/-- The first-position groups 1 and 5 have the same exact sum. -/
theorem a040_1_5_orbit :
    groupNumerator (Flag7Catalog.representative 40) 5 =
      groupNumerator (Flag7Catalog.representative 40) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 40) a040_1_5
    (automorphism_of_check _ _ a040_1_5_check.1) 1
  rw [a040_1_5_check.2] at h
  exact h.symm

def a040_2_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(2, 3)]

theorem a040_2_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 40).edge
      (Flag7Catalog.representative 40).edge a040_2_3 = true ∧ a040_2_3 2 = 3 := by
  decide +kernel

/-- The first-position groups 2 and 3 have the same exact sum. -/
theorem a040_2_3_orbit :
    groupNumerator (Flag7Catalog.representative 40) 3 =
      groupNumerator (Flag7Catalog.representative 40) 2 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 40) a040_2_3
    (automorphism_of_check _ _ a040_2_3_check.1) 2
  rw [a040_2_3_check.2] at h
  exact h.symm

def a041_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1), (4, 5)]

theorem a041_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 41).edge
      (Flag7Catalog.representative 41).edge a041_0_1 = true ∧ a041_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a041_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 41) 1 =
      groupNumerator (Flag7Catalog.representative 41) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 41) a041_0_1
    (automorphism_of_check _ _ a041_0_1_check.1) 0
  rw [a041_0_1_check.2] at h
  exact h.symm

def a041_2_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(2, 3)]

theorem a041_2_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 41).edge
      (Flag7Catalog.representative 41).edge a041_2_3 = true ∧ a041_2_3 2 = 3 := by
  decide +kernel

/-- The first-position groups 2 and 3 have the same exact sum. -/
theorem a041_2_3_orbit :
    groupNumerator (Flag7Catalog.representative 41) 3 =
      groupNumerator (Flag7Catalog.representative 41) 2 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 41) a041_2_3
    (automorphism_of_check _ _ a041_2_3_check.1) 2
  rw [a041_2_3_check.2] at h
  exact h.symm

def a041_4_5 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1), (4, 5)]

theorem a041_4_5_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 41).edge
      (Flag7Catalog.representative 41).edge a041_4_5 = true ∧ a041_4_5 4 = 5 := by
  decide +kernel

/-- The first-position groups 4 and 5 have the same exact sum. -/
theorem a041_4_5_orbit :
    groupNumerator (Flag7Catalog.representative 41) 5 =
      groupNumerator (Flag7Catalog.representative 41) 4 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 41) a041_4_5
    (automorphism_of_check _ _ a041_4_5_check.1) 4
  rw [a041_4_5_check.2] at h
  exact h.symm

def a042_0_6 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 6), (1, 5), (2, 4)]

theorem a042_0_6_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 42).edge
      (Flag7Catalog.representative 42).edge a042_0_6 = true ∧ a042_0_6 0 = 6 := by
  decide +kernel

/-- The first-position groups 0 and 6 have the same exact sum. -/
theorem a042_0_6_orbit :
    groupNumerator (Flag7Catalog.representative 42) 6 =
      groupNumerator (Flag7Catalog.representative 42) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 42) a042_0_6
    (automorphism_of_check _ _ a042_0_6_check.1) 0
  rw [a042_0_6_check.2] at h
  exact h.symm

def a042_1_5 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 6), (1, 5), (2, 4)]

theorem a042_1_5_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 42).edge
      (Flag7Catalog.representative 42).edge a042_1_5 = true ∧ a042_1_5 1 = 5 := by
  decide +kernel

/-- The first-position groups 1 and 5 have the same exact sum. -/
theorem a042_1_5_orbit :
    groupNumerator (Flag7Catalog.representative 42) 5 =
      groupNumerator (Flag7Catalog.representative 42) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 42) a042_1_5
    (automorphism_of_check _ _ a042_1_5_check.1) 1
  rw [a042_1_5_check.2] at h
  exact h.symm

def a042_2_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 6), (1, 5), (2, 4)]

theorem a042_2_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 42).edge
      (Flag7Catalog.representative 42).edge a042_2_4 = true ∧ a042_2_4 2 = 4 := by
  decide +kernel

/-- The first-position groups 2 and 4 have the same exact sum. -/
theorem a042_2_4_orbit :
    groupNumerator (Flag7Catalog.representative 42) 4 =
      groupNumerator (Flag7Catalog.representative 42) 2 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 42) a042_2_4
    (automorphism_of_check _ _ a042_2_4_check.1) 2
  rw [a042_2_4_check.2] at h
  exact h.symm

def a043_2_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(2, 3)]

theorem a043_2_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 43).edge
      (Flag7Catalog.representative 43).edge a043_2_3 = true ∧ a043_2_3 2 = 3 := by
  decide +kernel

/-- The first-position groups 2 and 3 have the same exact sum. -/
theorem a043_2_3_orbit :
    groupNumerator (Flag7Catalog.representative 43) 3 =
      groupNumerator (Flag7Catalog.representative 43) 2 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 43) a043_2_3
    (automorphism_of_check _ _ a043_2_3_check.1) 2
  rw [a043_2_3_check.2] at h
  exact h.symm

def a044_2_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(2, 3)]

theorem a044_2_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 44).edge
      (Flag7Catalog.representative 44).edge a044_2_3 = true ∧ a044_2_3 2 = 3 := by
  decide +kernel

/-- The first-position groups 2 and 3 have the same exact sum. -/
theorem a044_2_3_orbit :
    groupNumerator (Flag7Catalog.representative 44) 3 =
      groupNumerator (Flag7Catalog.representative 44) 2 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 44) a044_2_3
    (automorphism_of_check _ _ a044_2_3_check.1) 2
  rw [a044_2_3_check.2] at h
  exact h.symm

def a045_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1), (4, 6)]

theorem a045_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 45).edge
      (Flag7Catalog.representative 45).edge a045_0_1 = true ∧ a045_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a045_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 45) 1 =
      groupNumerator (Flag7Catalog.representative 45) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 45) a045_0_1
    (automorphism_of_check _ _ a045_0_1_check.1) 0
  rw [a045_0_1_check.2] at h
  exact h.symm

def a045_0_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 4), (5, 6)]

theorem a045_0_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 45).edge
      (Flag7Catalog.representative 45).edge a045_0_4 = true ∧ a045_0_4 0 = 4 := by
  decide +kernel

/-- The first-position groups 0 and 4 have the same exact sum. -/
theorem a045_0_4_orbit :
    groupNumerator (Flag7Catalog.representative 45) 4 =
      groupNumerator (Flag7Catalog.representative 45) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 45) a045_0_4
    (automorphism_of_check _ _ a045_0_4_check.1) 0
  rw [a045_0_4_check.2] at h
  exact h.symm

def a045_0_5 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 5), (1, 4)]

theorem a045_0_5_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 45).edge
      (Flag7Catalog.representative 45).edge a045_0_5 = true ∧ a045_0_5 0 = 5 := by
  decide +kernel

/-- The first-position groups 0 and 5 have the same exact sum. -/
theorem a045_0_5_orbit :
    groupNumerator (Flag7Catalog.representative 45) 5 =
      groupNumerator (Flag7Catalog.representative 45) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 45) a045_0_5
    (automorphism_of_check _ _ a045_0_5_check.1) 0
  rw [a045_0_5_check.2] at h
  exact h.symm

def a045_0_6 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 6), (1, 6), (4, 6), (5, 6)]

theorem a045_0_6_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 45).edge
      (Flag7Catalog.representative 45).edge a045_0_6 = true ∧ a045_0_6 0 = 6 := by
  decide +kernel

/-- The first-position groups 0 and 6 have the same exact sum. -/
theorem a045_0_6_orbit :
    groupNumerator (Flag7Catalog.representative 45) 6 =
      groupNumerator (Flag7Catalog.representative 45) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 45) a045_0_6
    (automorphism_of_check _ _ a045_0_6_check.1) 0
  rw [a045_0_6_check.2] at h
  exact h.symm

def a045_2_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(2, 3)]

theorem a045_2_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 45).edge
      (Flag7Catalog.representative 45).edge a045_2_3 = true ∧ a045_2_3 2 = 3 := by
  decide +kernel

/-- The first-position groups 2 and 3 have the same exact sum. -/
theorem a045_2_3_orbit :
    groupNumerator (Flag7Catalog.representative 45) 3 =
      groupNumerator (Flag7Catalog.representative 45) 2 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 45) a045_2_3
    (automorphism_of_check _ _ a045_2_3_check.1) 2
  rw [a045_2_3_check.2] at h
  exact h.symm

def a046_0_5 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 5), (1, 4)]

theorem a046_0_5_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 46).edge
      (Flag7Catalog.representative 46).edge a046_0_5 = true ∧ a046_0_5 0 = 5 := by
  decide +kernel

/-- The first-position groups 0 and 5 have the same exact sum. -/
theorem a046_0_5_orbit :
    groupNumerator (Flag7Catalog.representative 46) 5 =
      groupNumerator (Flag7Catalog.representative 46) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 46) a046_0_5
    (automorphism_of_check _ _ a046_0_5_check.1) 0
  rw [a046_0_5_check.2] at h
  exact h.symm

def a046_1_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 5), (1, 4)]

theorem a046_1_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 46).edge
      (Flag7Catalog.representative 46).edge a046_1_4 = true ∧ a046_1_4 1 = 4 := by
  decide +kernel

/-- The first-position groups 1 and 4 have the same exact sum. -/
theorem a046_1_4_orbit :
    groupNumerator (Flag7Catalog.representative 46) 4 =
      groupNumerator (Flag7Catalog.representative 46) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 46) a046_1_4
    (automorphism_of_check _ _ a046_1_4_check.1) 1
  rw [a046_1_4_check.2] at h
  exact h.symm

def a047_0_5 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 5), (1, 4)]

theorem a047_0_5_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 47).edge
      (Flag7Catalog.representative 47).edge a047_0_5 = true ∧ a047_0_5 0 = 5 := by
  decide +kernel

/-- The first-position groups 0 and 5 have the same exact sum. -/
theorem a047_0_5_orbit :
    groupNumerator (Flag7Catalog.representative 47) 5 =
      groupNumerator (Flag7Catalog.representative 47) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 47) a047_0_5
    (automorphism_of_check _ _ a047_0_5_check.1) 0
  rw [a047_0_5_check.2] at h
  exact h.symm

def a047_1_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 5), (1, 4)]

theorem a047_1_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 47).edge
      (Flag7Catalog.representative 47).edge a047_1_4 = true ∧ a047_1_4 1 = 4 := by
  decide +kernel

/-- The first-position groups 1 and 4 have the same exact sum. -/
theorem a047_1_4_orbit :
    groupNumerator (Flag7Catalog.representative 47) 4 =
      groupNumerator (Flag7Catalog.representative 47) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 47) a047_1_4
    (automorphism_of_check _ _ a047_1_4_check.1) 1
  rw [a047_1_4_check.2] at h
  exact h.symm

def a047_2_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(2, 3)]

theorem a047_2_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 47).edge
      (Flag7Catalog.representative 47).edge a047_2_3 = true ∧ a047_2_3 2 = 3 := by
  decide +kernel

/-- The first-position groups 2 and 3 have the same exact sum. -/
theorem a047_2_3_orbit :
    groupNumerator (Flag7Catalog.representative 47) 3 =
      groupNumerator (Flag7Catalog.representative 47) 2 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 47) a047_2_3
    (automorphism_of_check _ _ a047_2_3_check.1) 2
  rw [a047_2_3_check.2] at h
  exact h.symm

def a048_0_5 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 5), (1, 6), (2, 4)]

theorem a048_0_5_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 48).edge
      (Flag7Catalog.representative 48).edge a048_0_5 = true ∧ a048_0_5 0 = 5 := by
  decide +kernel

/-- The first-position groups 0 and 5 have the same exact sum. -/
theorem a048_0_5_orbit :
    groupNumerator (Flag7Catalog.representative 48) 5 =
      groupNumerator (Flag7Catalog.representative 48) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 48) a048_0_5
    (automorphism_of_check _ _ a048_0_5_check.1) 0
  rw [a048_0_5_check.2] at h
  exact h.symm

def a048_1_6 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 5), (1, 6), (2, 4)]

theorem a048_1_6_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 48).edge
      (Flag7Catalog.representative 48).edge a048_1_6 = true ∧ a048_1_6 1 = 6 := by
  decide +kernel

/-- The first-position groups 1 and 6 have the same exact sum. -/
theorem a048_1_6_orbit :
    groupNumerator (Flag7Catalog.representative 48) 6 =
      groupNumerator (Flag7Catalog.representative 48) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 48) a048_1_6
    (automorphism_of_check _ _ a048_1_6_check.1) 1
  rw [a048_1_6_check.2] at h
  exact h.symm

def a048_2_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 5), (1, 6), (2, 4)]

theorem a048_2_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 48).edge
      (Flag7Catalog.representative 48).edge a048_2_4 = true ∧ a048_2_4 2 = 4 := by
  decide +kernel

/-- The first-position groups 2 and 4 have the same exact sum. -/
theorem a048_2_4_orbit :
    groupNumerator (Flag7Catalog.representative 48) 4 =
      groupNumerator (Flag7Catalog.representative 48) 2 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 48) a048_2_4
    (automorphism_of_check _ _ a048_2_4_check.1) 2
  rw [a048_2_4_check.2] at h
  exact h.symm

def a049_0_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 4)]

theorem a049_0_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 49).edge
      (Flag7Catalog.representative 49).edge a049_0_4 = true ∧ a049_0_4 0 = 4 := by
  decide +kernel

/-- The first-position groups 0 and 4 have the same exact sum. -/
theorem a049_0_4_orbit :
    groupNumerator (Flag7Catalog.representative 49) 4 =
      groupNumerator (Flag7Catalog.representative 49) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 49) a049_0_4
    (automorphism_of_check _ _ a049_0_4_check.1) 0
  rw [a049_0_4_check.2] at h
  exact h.symm

def a049_1_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 2)]

theorem a049_1_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 49).edge
      (Flag7Catalog.representative 49).edge a049_1_2 = true ∧ a049_1_2 1 = 2 := by
  decide +kernel

/-- The first-position groups 1 and 2 have the same exact sum. -/
theorem a049_1_2_orbit :
    groupNumerator (Flag7Catalog.representative 49) 2 =
      groupNumerator (Flag7Catalog.representative 49) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 49) a049_1_2
    (automorphism_of_check _ _ a049_1_2_check.1) 1
  rw [a049_1_2_check.2] at h
  exact h.symm

def a049_1_5 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 5), (2, 6)]

theorem a049_1_5_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 49).edge
      (Flag7Catalog.representative 49).edge a049_1_5 = true ∧ a049_1_5 1 = 5 := by
  decide +kernel

/-- The first-position groups 1 and 5 have the same exact sum. -/
theorem a049_1_5_orbit :
    groupNumerator (Flag7Catalog.representative 49) 5 =
      groupNumerator (Flag7Catalog.representative 49) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 49) a049_1_5
    (automorphism_of_check _ _ a049_1_5_check.1) 1
  rw [a049_1_5_check.2] at h
  exact h.symm

def a049_1_6 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 6), (2, 5), (5, 6)]

theorem a049_1_6_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 49).edge
      (Flag7Catalog.representative 49).edge a049_1_6 = true ∧ a049_1_6 1 = 6 := by
  decide +kernel

/-- The first-position groups 1 and 6 have the same exact sum. -/
theorem a049_1_6_orbit :
    groupNumerator (Flag7Catalog.representative 49) 6 =
      groupNumerator (Flag7Catalog.representative 49) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 49) a049_1_6
    (automorphism_of_check _ _ a049_1_6_check.1) 1
  rw [a049_1_6_check.2] at h
  exact h.symm

def a050_1_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 2)]

theorem a050_1_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 50).edge
      (Flag7Catalog.representative 50).edge a050_1_2 = true ∧ a050_1_2 1 = 2 := by
  decide +kernel

/-- The first-position groups 1 and 2 have the same exact sum. -/
theorem a050_1_2_orbit :
    groupNumerator (Flag7Catalog.representative 50) 2 =
      groupNumerator (Flag7Catalog.representative 50) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 50) a050_1_2
    (automorphism_of_check _ _ a050_1_2_check.1) 1
  rw [a050_1_2_check.2] at h
  exact h.symm

def a051_0_6 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 6), (3, 4)]

theorem a051_0_6_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 51).edge
      (Flag7Catalog.representative 51).edge a051_0_6 = true ∧ a051_0_6 0 = 6 := by
  decide +kernel

/-- The first-position groups 0 and 6 have the same exact sum. -/
theorem a051_0_6_orbit :
    groupNumerator (Flag7Catalog.representative 51) 6 =
      groupNumerator (Flag7Catalog.representative 51) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 51) a051_0_6
    (automorphism_of_check _ _ a051_0_6_check.1) 0
  rw [a051_0_6_check.2] at h
  exact h.symm

def a051_1_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 2)]

theorem a051_1_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 51).edge
      (Flag7Catalog.representative 51).edge a051_1_2 = true ∧ a051_1_2 1 = 2 := by
  decide +kernel

/-- The first-position groups 1 and 2 have the same exact sum. -/
theorem a051_1_2_orbit :
    groupNumerator (Flag7Catalog.representative 51) 2 =
      groupNumerator (Flag7Catalog.representative 51) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 51) a051_1_2
    (automorphism_of_check _ _ a051_1_2_check.1) 1
  rw [a051_1_2_check.2] at h
  exact h.symm

def a051_3_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 6), (3, 4)]

theorem a051_3_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 51).edge
      (Flag7Catalog.representative 51).edge a051_3_4 = true ∧ a051_3_4 3 = 4 := by
  decide +kernel

/-- The first-position groups 3 and 4 have the same exact sum. -/
theorem a051_3_4_orbit :
    groupNumerator (Flag7Catalog.representative 51) 4 =
      groupNumerator (Flag7Catalog.representative 51) 3 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 51) a051_3_4
    (automorphism_of_check _ _ a051_3_4_check.1) 3
  rw [a051_3_4_check.2] at h
  exact h.symm

def a053_0_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 4)]

theorem a053_0_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 53).edge
      (Flag7Catalog.representative 53).edge a053_0_4 = true ∧ a053_0_4 0 = 4 := by
  decide +kernel

/-- The first-position groups 0 and 4 have the same exact sum. -/
theorem a053_0_4_orbit :
    groupNumerator (Flag7Catalog.representative 53) 4 =
      groupNumerator (Flag7Catalog.representative 53) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 53) a053_0_4
    (automorphism_of_check _ _ a053_0_4_check.1) 0
  rw [a053_0_4_check.2] at h
  exact h.symm

def a053_1_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 2)]

theorem a053_1_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 53).edge
      (Flag7Catalog.representative 53).edge a053_1_2 = true ∧ a053_1_2 1 = 2 := by
  decide +kernel

/-- The first-position groups 1 and 2 have the same exact sum. -/
theorem a053_1_2_orbit :
    groupNumerator (Flag7Catalog.representative 53) 2 =
      groupNumerator (Flag7Catalog.representative 53) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 53) a053_1_2
    (automorphism_of_check _ _ a053_1_2_check.1) 1
  rw [a053_1_2_check.2] at h
  exact h.symm

def a054_1_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 2)]

theorem a054_1_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 54).edge
      (Flag7Catalog.representative 54).edge a054_1_2 = true ∧ a054_1_2 1 = 2 := by
  decide +kernel

/-- The first-position groups 1 and 2 have the same exact sum. -/
theorem a054_1_2_orbit :
    groupNumerator (Flag7Catalog.representative 54) 2 =
      groupNumerator (Flag7Catalog.representative 54) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 54) a054_1_2
    (automorphism_of_check _ _ a054_1_2_check.1) 1
  rw [a054_1_2_check.2] at h
  exact h.symm

def a055_1_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 2)]

theorem a055_1_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 55).edge
      (Flag7Catalog.representative 55).edge a055_1_2 = true ∧ a055_1_2 1 = 2 := by
  decide +kernel

/-- The first-position groups 1 and 2 have the same exact sum. -/
theorem a055_1_2_orbit :
    groupNumerator (Flag7Catalog.representative 55) 2 =
      groupNumerator (Flag7Catalog.representative 55) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 55) a055_1_2
    (automorphism_of_check _ _ a055_1_2_check.1) 1
  rw [a055_1_2_check.2] at h
  exact h.symm

def a056_1_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 2)]

theorem a056_1_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 56).edge
      (Flag7Catalog.representative 56).edge a056_1_2 = true ∧ a056_1_2 1 = 2 := by
  decide +kernel

/-- The first-position groups 1 and 2 have the same exact sum. -/
theorem a056_1_2_orbit :
    groupNumerator (Flag7Catalog.representative 56) 2 =
      groupNumerator (Flag7Catalog.representative 56) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 56) a056_1_2
    (automorphism_of_check _ _ a056_1_2_check.1) 1
  rw [a056_1_2_check.2] at h
  exact h.symm

def a057_0_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 4), (5, 6)]

theorem a057_0_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 57).edge
      (Flag7Catalog.representative 57).edge a057_0_4 = true ∧ a057_0_4 0 = 4 := by
  decide +kernel

/-- The first-position groups 0 and 4 have the same exact sum. -/
theorem a057_0_4_orbit :
    groupNumerator (Flag7Catalog.representative 57) 4 =
      groupNumerator (Flag7Catalog.representative 57) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 57) a057_0_4
    (automorphism_of_check _ _ a057_0_4_check.1) 0
  rw [a057_0_4_check.2] at h
  exact h.symm

def a057_1_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 2)]

theorem a057_1_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 57).edge
      (Flag7Catalog.representative 57).edge a057_1_2 = true ∧ a057_1_2 1 = 2 := by
  decide +kernel

/-- The first-position groups 1 and 2 have the same exact sum. -/
theorem a057_1_2_orbit :
    groupNumerator (Flag7Catalog.representative 57) 2 =
      groupNumerator (Flag7Catalog.representative 57) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 57) a057_1_2
    (automorphism_of_check _ _ a057_1_2_check.1) 1
  rw [a057_1_2_check.2] at h
  exact h.symm

def a057_5_6 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 4), (5, 6)]

theorem a057_5_6_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 57).edge
      (Flag7Catalog.representative 57).edge a057_5_6 = true ∧ a057_5_6 5 = 6 := by
  decide +kernel

/-- The first-position groups 5 and 6 have the same exact sum. -/
theorem a057_5_6_orbit :
    groupNumerator (Flag7Catalog.representative 57) 6 =
      groupNumerator (Flag7Catalog.representative 57) 5 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 57) a057_5_6
    (automorphism_of_check _ _ a057_5_6_check.1) 5
  rw [a057_5_6_check.2] at h
  exact h.symm

def a058_0_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 4), (2, 3), (5, 6)]

theorem a058_0_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 58).edge
      (Flag7Catalog.representative 58).edge a058_0_4 = true ∧ a058_0_4 0 = 4 := by
  decide +kernel

/-- The first-position groups 0 and 4 have the same exact sum. -/
theorem a058_0_4_orbit :
    groupNumerator (Flag7Catalog.representative 58) 4 =
      groupNumerator (Flag7Catalog.representative 58) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 58) a058_0_4
    (automorphism_of_check _ _ a058_0_4_check.1) 0
  rw [a058_0_4_check.2] at h
  exact h.symm

def a058_2_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 4), (2, 3), (5, 6)]

theorem a058_2_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 58).edge
      (Flag7Catalog.representative 58).edge a058_2_3 = true ∧ a058_2_3 2 = 3 := by
  decide +kernel

/-- The first-position groups 2 and 3 have the same exact sum. -/
theorem a058_2_3_orbit :
    groupNumerator (Flag7Catalog.representative 58) 3 =
      groupNumerator (Flag7Catalog.representative 58) 2 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 58) a058_2_3
    (automorphism_of_check _ _ a058_2_3_check.1) 2
  rw [a058_2_3_check.2] at h
  exact h.symm

def a058_5_6 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 4), (2, 3), (5, 6)]

theorem a058_5_6_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 58).edge
      (Flag7Catalog.representative 58).edge a058_5_6 = true ∧ a058_5_6 5 = 6 := by
  decide +kernel

/-- The first-position groups 5 and 6 have the same exact sum. -/
theorem a058_5_6_orbit :
    groupNumerator (Flag7Catalog.representative 58) 6 =
      groupNumerator (Flag7Catalog.representative 58) 5 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 58) a058_5_6
    (automorphism_of_check _ _ a058_5_6_check.1) 5
  rw [a058_5_6_check.2] at h
  exact h.symm

def a059_1_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 2)]

theorem a059_1_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 59).edge
      (Flag7Catalog.representative 59).edge a059_1_2 = true ∧ a059_1_2 1 = 2 := by
  decide +kernel

/-- The first-position groups 1 and 2 have the same exact sum. -/
theorem a059_1_2_orbit :
    groupNumerator (Flag7Catalog.representative 59) 2 =
      groupNumerator (Flag7Catalog.representative 59) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 59) a059_1_2
    (automorphism_of_check _ _ a059_1_2_check.1) 1
  rw [a059_1_2_check.2] at h
  exact h.symm

def a060_1_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 2)]

theorem a060_1_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 60).edge
      (Flag7Catalog.representative 60).edge a060_1_2 = true ∧ a060_1_2 1 = 2 := by
  decide +kernel

/-- The first-position groups 1 and 2 have the same exact sum. -/
theorem a060_1_2_orbit :
    groupNumerator (Flag7Catalog.representative 60) 2 =
      groupNumerator (Flag7Catalog.representative 60) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 60) a060_1_2
    (automorphism_of_check _ _ a060_1_2_check.1) 1
  rw [a060_1_2_check.2] at h
  exact h.symm

def a061_0_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 4)]

theorem a061_0_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 61).edge
      (Flag7Catalog.representative 61).edge a061_0_4 = true ∧ a061_0_4 0 = 4 := by
  decide +kernel

/-- The first-position groups 0 and 4 have the same exact sum. -/
theorem a061_0_4_orbit :
    groupNumerator (Flag7Catalog.representative 61) 4 =
      groupNumerator (Flag7Catalog.representative 61) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 61) a061_0_4
    (automorphism_of_check _ _ a061_0_4_check.1) 0
  rw [a061_0_4_check.2] at h
  exact h.symm

def a061_1_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 2)]

theorem a061_1_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 61).edge
      (Flag7Catalog.representative 61).edge a061_1_2 = true ∧ a061_1_2 1 = 2 := by
  decide +kernel

/-- The first-position groups 1 and 2 have the same exact sum. -/
theorem a061_1_2_orbit :
    groupNumerator (Flag7Catalog.representative 61) 2 =
      groupNumerator (Flag7Catalog.representative 61) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 61) a061_1_2
    (automorphism_of_check _ _ a061_1_2_check.1) 1
  rw [a061_1_2_check.2] at h
  exact h.symm

def a061_1_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 3), (2, 3)]

theorem a061_1_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 61).edge
      (Flag7Catalog.representative 61).edge a061_1_3 = true ∧ a061_1_3 1 = 3 := by
  decide +kernel

/-- The first-position groups 1 and 3 have the same exact sum. -/
theorem a061_1_3_orbit :
    groupNumerator (Flag7Catalog.representative 61) 3 =
      groupNumerator (Flag7Catalog.representative 61) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 61) a061_1_3
    (automorphism_of_check _ _ a061_1_3_check.1) 1
  rw [a061_1_3_check.2] at h
  exact h.symm

def a061_5_6 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(5, 6)]

theorem a061_5_6_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 61).edge
      (Flag7Catalog.representative 61).edge a061_5_6 = true ∧ a061_5_6 5 = 6 := by
  decide +kernel

/-- The first-position groups 5 and 6 have the same exact sum. -/
theorem a061_5_6_orbit :
    groupNumerator (Flag7Catalog.representative 61) 6 =
      groupNumerator (Flag7Catalog.representative 61) 5 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 61) a061_5_6
    (automorphism_of_check _ _ a061_5_6_check.1) 5
  rw [a061_5_6_check.2] at h
  exact h.symm

def a062_1_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 2)]

theorem a062_1_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 62).edge
      (Flag7Catalog.representative 62).edge a062_1_2 = true ∧ a062_1_2 1 = 2 := by
  decide +kernel

/-- The first-position groups 1 and 2 have the same exact sum. -/
theorem a062_1_2_orbit :
    groupNumerator (Flag7Catalog.representative 62) 2 =
      groupNumerator (Flag7Catalog.representative 62) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 62) a062_1_2
    (automorphism_of_check _ _ a062_1_2_check.1) 1
  rw [a062_1_2_check.2] at h
  exact h.symm

def a062_1_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 3), (2, 3)]

theorem a062_1_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 62).edge
      (Flag7Catalog.representative 62).edge a062_1_3 = true ∧ a062_1_3 1 = 3 := by
  decide +kernel

/-- The first-position groups 1 and 3 have the same exact sum. -/
theorem a062_1_3_orbit :
    groupNumerator (Flag7Catalog.representative 62) 3 =
      groupNumerator (Flag7Catalog.representative 62) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 62) a062_1_3
    (automorphism_of_check _ _ a062_1_3_check.1) 1
  rw [a062_1_3_check.2] at h
  exact h.symm

def a063_1_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 2)]

theorem a063_1_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 63).edge
      (Flag7Catalog.representative 63).edge a063_1_2 = true ∧ a063_1_2 1 = 2 := by
  decide +kernel

/-- The first-position groups 1 and 2 have the same exact sum. -/
theorem a063_1_2_orbit :
    groupNumerator (Flag7Catalog.representative 63) 2 =
      groupNumerator (Flag7Catalog.representative 63) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 63) a063_1_2
    (automorphism_of_check _ _ a063_1_2_check.1) 1
  rw [a063_1_2_check.2] at h
  exact h.symm

def a063_1_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 3), (2, 3)]

theorem a063_1_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 63).edge
      (Flag7Catalog.representative 63).edge a063_1_3 = true ∧ a063_1_3 1 = 3 := by
  decide +kernel

/-- The first-position groups 1 and 3 have the same exact sum. -/
theorem a063_1_3_orbit :
    groupNumerator (Flag7Catalog.representative 63) 3 =
      groupNumerator (Flag7Catalog.representative 63) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 63) a063_1_3
    (automorphism_of_check _ _ a063_1_3_check.1) 1
  rw [a063_1_3_check.2] at h
  exact h.symm

def a063_5_6 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(5, 6)]

theorem a063_5_6_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 63).edge
      (Flag7Catalog.representative 63).edge a063_5_6 = true ∧ a063_5_6 5 = 6 := by
  decide +kernel

/-- The first-position groups 5 and 6 have the same exact sum. -/
theorem a063_5_6_orbit :
    groupNumerator (Flag7Catalog.representative 63) 6 =
      groupNumerator (Flag7Catalog.representative 63) 5 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 63) a063_5_6
    (automorphism_of_check _ _ a063_5_6_check.1) 5
  rw [a063_5_6_check.2] at h
  exact h.symm

def a064_0_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 4), (5, 6)]

theorem a064_0_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 64).edge
      (Flag7Catalog.representative 64).edge a064_0_4 = true ∧ a064_0_4 0 = 4 := by
  decide +kernel

/-- The first-position groups 0 and 4 have the same exact sum. -/
theorem a064_0_4_orbit :
    groupNumerator (Flag7Catalog.representative 64) 4 =
      groupNumerator (Flag7Catalog.representative 64) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 64) a064_0_4
    (automorphism_of_check _ _ a064_0_4_check.1) 0
  rw [a064_0_4_check.2] at h
  exact h.symm

def a064_1_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 2)]

theorem a064_1_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 64).edge
      (Flag7Catalog.representative 64).edge a064_1_2 = true ∧ a064_1_2 1 = 2 := by
  decide +kernel

/-- The first-position groups 1 and 2 have the same exact sum. -/
theorem a064_1_2_orbit :
    groupNumerator (Flag7Catalog.representative 64) 2 =
      groupNumerator (Flag7Catalog.representative 64) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 64) a064_1_2
    (automorphism_of_check _ _ a064_1_2_check.1) 1
  rw [a064_1_2_check.2] at h
  exact h.symm

def a064_1_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 3), (2, 3)]

theorem a064_1_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 64).edge
      (Flag7Catalog.representative 64).edge a064_1_3 = true ∧ a064_1_3 1 = 3 := by
  decide +kernel

/-- The first-position groups 1 and 3 have the same exact sum. -/
theorem a064_1_3_orbit :
    groupNumerator (Flag7Catalog.representative 64) 3 =
      groupNumerator (Flag7Catalog.representative 64) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 64) a064_1_3
    (automorphism_of_check _ _ a064_1_3_check.1) 1
  rw [a064_1_3_check.2] at h
  exact h.symm

def a064_5_6 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 4), (5, 6)]

theorem a064_5_6_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 64).edge
      (Flag7Catalog.representative 64).edge a064_5_6 = true ∧ a064_5_6 5 = 6 := by
  decide +kernel

/-- The first-position groups 5 and 6 have the same exact sum. -/
theorem a064_5_6_orbit :
    groupNumerator (Flag7Catalog.representative 64) 6 =
      groupNumerator (Flag7Catalog.representative 64) 5 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 64) a064_5_6
    (automorphism_of_check _ _ a064_5_6_check.1) 5
  rw [a064_5_6_check.2] at h
  exact h.symm

def a065_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1)]

theorem a065_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 65).edge
      (Flag7Catalog.representative 65).edge a065_0_1 = true ∧ a065_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a065_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 65) 1 =
      groupNumerator (Flag7Catalog.representative 65) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 65) a065_0_1
    (automorphism_of_check _ _ a065_0_1_check.1) 0
  rw [a065_0_1_check.2] at h
  exact h.symm

def a065_4_5 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(4, 5)]

theorem a065_4_5_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 65).edge
      (Flag7Catalog.representative 65).edge a065_4_5 = true ∧ a065_4_5 4 = 5 := by
  decide +kernel

/-- The first-position groups 4 and 5 have the same exact sum. -/
theorem a065_4_5_orbit :
    groupNumerator (Flag7Catalog.representative 65) 5 =
      groupNumerator (Flag7Catalog.representative 65) 4 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 65) a065_4_5
    (automorphism_of_check _ _ a065_4_5_check.1) 4
  rw [a065_4_5_check.2] at h
  exact h.symm

def a066_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1)]

theorem a066_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 66).edge
      (Flag7Catalog.representative 66).edge a066_0_1 = true ∧ a066_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a066_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 66) 1 =
      groupNumerator (Flag7Catalog.representative 66) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 66) a066_0_1
    (automorphism_of_check _ _ a066_0_1_check.1) 0
  rw [a066_0_1_check.2] at h
  exact h.symm

def a066_2_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(2, 3)]

theorem a066_2_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 66).edge
      (Flag7Catalog.representative 66).edge a066_2_3 = true ∧ a066_2_3 2 = 3 := by
  decide +kernel

/-- The first-position groups 2 and 3 have the same exact sum. -/
theorem a066_2_3_orbit :
    groupNumerator (Flag7Catalog.representative 66) 3 =
      groupNumerator (Flag7Catalog.representative 66) 2 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 66) a066_2_3
    (automorphism_of_check _ _ a066_2_3_check.1) 2
  rw [a066_2_3_check.2] at h
  exact h.symm

def a066_4_5 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(4, 5)]

theorem a066_4_5_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 66).edge
      (Flag7Catalog.representative 66).edge a066_4_5 = true ∧ a066_4_5 4 = 5 := by
  decide +kernel

/-- The first-position groups 4 and 5 have the same exact sum. -/
theorem a066_4_5_orbit :
    groupNumerator (Flag7Catalog.representative 66) 5 =
      groupNumerator (Flag7Catalog.representative 66) 4 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 66) a066_4_5
    (automorphism_of_check _ _ a066_4_5_check.1) 4
  rw [a066_4_5_check.2] at h
  exact h.symm

def a067_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1), (5, 6)]

theorem a067_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 67).edge
      (Flag7Catalog.representative 67).edge a067_0_1 = true ∧ a067_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a067_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 67) 1 =
      groupNumerator (Flag7Catalog.representative 67) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 67) a067_0_1
    (automorphism_of_check _ _ a067_0_1_check.1) 0
  rw [a067_0_1_check.2] at h
  exact h.symm

def a067_0_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 2), (1, 2), (4, 5), (5, 6)]

theorem a067_0_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 67).edge
      (Flag7Catalog.representative 67).edge a067_0_2 = true ∧ a067_0_2 0 = 2 := by
  decide +kernel

/-- The first-position groups 0 and 2 have the same exact sum. -/
theorem a067_0_2_orbit :
    groupNumerator (Flag7Catalog.representative 67) 2 =
      groupNumerator (Flag7Catalog.representative 67) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 67) a067_0_2
    (automorphism_of_check _ _ a067_0_2_check.1) 0
  rw [a067_0_2_check.2] at h
  exact h.symm

def a067_0_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 4), (1, 5), (2, 6)]

theorem a067_0_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 67).edge
      (Flag7Catalog.representative 67).edge a067_0_4 = true ∧ a067_0_4 0 = 4 := by
  decide +kernel

/-- The first-position groups 0 and 4 have the same exact sum. -/
theorem a067_0_4_orbit :
    groupNumerator (Flag7Catalog.representative 67) 4 =
      groupNumerator (Flag7Catalog.representative 67) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 67) a067_0_4
    (automorphism_of_check _ _ a067_0_4_check.1) 0
  rw [a067_0_4_check.2] at h
  exact h.symm

def a067_0_5 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 5), (1, 4), (2, 6), (4, 5), (5, 6)]

theorem a067_0_5_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 67).edge
      (Flag7Catalog.representative 67).edge a067_0_5 = true ∧ a067_0_5 0 = 5 := by
  decide +kernel

/-- The first-position groups 0 and 5 have the same exact sum. -/
theorem a067_0_5_orbit :
    groupNumerator (Flag7Catalog.representative 67) 5 =
      groupNumerator (Flag7Catalog.representative 67) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 67) a067_0_5
    (automorphism_of_check _ _ a067_0_5_check.1) 0
  rw [a067_0_5_check.2] at h
  exact h.symm

def a067_0_6 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 6), (1, 4), (2, 5)]

theorem a067_0_6_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 67).edge
      (Flag7Catalog.representative 67).edge a067_0_6 = true ∧ a067_0_6 0 = 6 := by
  decide +kernel

/-- The first-position groups 0 and 6 have the same exact sum. -/
theorem a067_0_6_orbit :
    groupNumerator (Flag7Catalog.representative 67) 6 =
      groupNumerator (Flag7Catalog.representative 67) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 67) a067_0_6
    (automorphism_of_check _ _ a067_0_6_check.1) 0
  rw [a067_0_6_check.2] at h
  exact h.symm

def a068_0_6 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 6), (1, 4), (2, 5)]

theorem a068_0_6_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 68).edge
      (Flag7Catalog.representative 68).edge a068_0_6 = true ∧ a068_0_6 0 = 6 := by
  decide +kernel

/-- The first-position groups 0 and 6 have the same exact sum. -/
theorem a068_0_6_orbit :
    groupNumerator (Flag7Catalog.representative 68) 6 =
      groupNumerator (Flag7Catalog.representative 68) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 68) a068_0_6
    (automorphism_of_check _ _ a068_0_6_check.1) 0
  rw [a068_0_6_check.2] at h
  exact h.symm

def a068_1_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 2), (4, 5)]

theorem a068_1_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 68).edge
      (Flag7Catalog.representative 68).edge a068_1_2 = true ∧ a068_1_2 1 = 2 := by
  decide +kernel

/-- The first-position groups 1 and 2 have the same exact sum. -/
theorem a068_1_2_orbit :
    groupNumerator (Flag7Catalog.representative 68) 2 =
      groupNumerator (Flag7Catalog.representative 68) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 68) a068_1_2
    (automorphism_of_check _ _ a068_1_2_check.1) 1
  rw [a068_1_2_check.2] at h
  exact h.symm

def a068_1_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 6), (1, 4), (2, 5)]

theorem a068_1_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 68).edge
      (Flag7Catalog.representative 68).edge a068_1_4 = true ∧ a068_1_4 1 = 4 := by
  decide +kernel

/-- The first-position groups 1 and 4 have the same exact sum. -/
theorem a068_1_4_orbit :
    groupNumerator (Flag7Catalog.representative 68) 4 =
      groupNumerator (Flag7Catalog.representative 68) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 68) a068_1_4
    (automorphism_of_check _ _ a068_1_4_check.1) 1
  rw [a068_1_4_check.2] at h
  exact h.symm

def a068_1_5 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 6), (1, 5), (2, 4)]

theorem a068_1_5_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 68).edge
      (Flag7Catalog.representative 68).edge a068_1_5 = true ∧ a068_1_5 1 = 5 := by
  decide +kernel

/-- The first-position groups 1 and 5 have the same exact sum. -/
theorem a068_1_5_orbit :
    groupNumerator (Flag7Catalog.representative 68) 5 =
      groupNumerator (Flag7Catalog.representative 68) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 68) a068_1_5
    (automorphism_of_check _ _ a068_1_5_check.1) 1
  rw [a068_1_5_check.2] at h
  exact h.symm

def a069_1_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 2), (4, 5)]

theorem a069_1_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 69).edge
      (Flag7Catalog.representative 69).edge a069_1_2 = true ∧ a069_1_2 1 = 2 := by
  decide +kernel

/-- The first-position groups 1 and 2 have the same exact sum. -/
theorem a069_1_2_orbit :
    groupNumerator (Flag7Catalog.representative 69) 2 =
      groupNumerator (Flag7Catalog.representative 69) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 69) a069_1_2
    (automorphism_of_check _ _ a069_1_2_check.1) 1
  rw [a069_1_2_check.2] at h
  exact h.symm

def a069_4_5 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 2), (4, 5)]

theorem a069_4_5_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 69).edge
      (Flag7Catalog.representative 69).edge a069_4_5 = true ∧ a069_4_5 4 = 5 := by
  decide +kernel

/-- The first-position groups 4 and 5 have the same exact sum. -/
theorem a069_4_5_orbit :
    groupNumerator (Flag7Catalog.representative 69) 5 =
      groupNumerator (Flag7Catalog.representative 69) 4 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 69) a069_4_5
    (automorphism_of_check _ _ a069_4_5_check.1) 4
  rw [a069_4_5_check.2] at h
  exact h.symm

def a070_1_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 2), (4, 5)]

theorem a070_1_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 70).edge
      (Flag7Catalog.representative 70).edge a070_1_2 = true ∧ a070_1_2 1 = 2 := by
  decide +kernel

/-- The first-position groups 1 and 2 have the same exact sum. -/
theorem a070_1_2_orbit :
    groupNumerator (Flag7Catalog.representative 70) 2 =
      groupNumerator (Flag7Catalog.representative 70) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 70) a070_1_2
    (automorphism_of_check _ _ a070_1_2_check.1) 1
  rw [a070_1_2_check.2] at h
  exact h.symm

def a070_4_5 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 2), (4, 5)]

theorem a070_4_5_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 70).edge
      (Flag7Catalog.representative 70).edge a070_4_5 = true ∧ a070_4_5 4 = 5 := by
  decide +kernel

/-- The first-position groups 4 and 5 have the same exact sum. -/
theorem a070_4_5_orbit :
    groupNumerator (Flag7Catalog.representative 70) 5 =
      groupNumerator (Flag7Catalog.representative 70) 4 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 70) a070_4_5
    (automorphism_of_check _ _ a070_4_5_check.1) 4
  rw [a070_4_5_check.2] at h
  exact h.symm

def a071_0_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 2), (1, 3), (4, 6)]

theorem a071_0_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 71).edge
      (Flag7Catalog.representative 71).edge a071_0_2 = true ∧ a071_0_2 0 = 2 := by
  decide +kernel

/-- The first-position groups 0 and 2 have the same exact sum. -/
theorem a071_0_2_orbit :
    groupNumerator (Flag7Catalog.representative 71) 2 =
      groupNumerator (Flag7Catalog.representative 71) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 71) a071_0_2
    (automorphism_of_check _ _ a071_0_2_check.1) 0
  rw [a071_0_2_check.2] at h
  exact h.symm

def a071_1_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 2), (1, 3), (4, 6)]

theorem a071_1_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 71).edge
      (Flag7Catalog.representative 71).edge a071_1_3 = true ∧ a071_1_3 1 = 3 := by
  decide +kernel

/-- The first-position groups 1 and 3 have the same exact sum. -/
theorem a071_1_3_orbit :
    groupNumerator (Flag7Catalog.representative 71) 3 =
      groupNumerator (Flag7Catalog.representative 71) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 71) a071_1_3
    (automorphism_of_check _ _ a071_1_3_check.1) 1
  rw [a071_1_3_check.2] at h
  exact h.symm

def a071_4_6 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 2), (1, 3), (4, 6)]

theorem a071_4_6_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 71).edge
      (Flag7Catalog.representative 71).edge a071_4_6 = true ∧ a071_4_6 4 = 6 := by
  decide +kernel

/-- The first-position groups 4 and 6 have the same exact sum. -/
theorem a071_4_6_orbit :
    groupNumerator (Flag7Catalog.representative 71) 6 =
      groupNumerator (Flag7Catalog.representative 71) 4 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 71) a071_4_6
    (automorphism_of_check _ _ a071_4_6_check.1) 4
  rw [a071_4_6_check.2] at h
  exact h.symm

def a072_1_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 2), (4, 5)]

theorem a072_1_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 72).edge
      (Flag7Catalog.representative 72).edge a072_1_2 = true ∧ a072_1_2 1 = 2 := by
  decide +kernel

/-- The first-position groups 1 and 2 have the same exact sum. -/
theorem a072_1_2_orbit :
    groupNumerator (Flag7Catalog.representative 72) 2 =
      groupNumerator (Flag7Catalog.representative 72) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 72) a072_1_2
    (automorphism_of_check _ _ a072_1_2_check.1) 1
  rw [a072_1_2_check.2] at h
  exact h.symm

def a072_4_5 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 2), (4, 5)]

theorem a072_4_5_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 72).edge
      (Flag7Catalog.representative 72).edge a072_4_5 = true ∧ a072_4_5 4 = 5 := by
  decide +kernel

/-- The first-position groups 4 and 5 have the same exact sum. -/
theorem a072_4_5_orbit :
    groupNumerator (Flag7Catalog.representative 72) 5 =
      groupNumerator (Flag7Catalog.representative 72) 4 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 72) a072_4_5
    (automorphism_of_check _ _ a072_4_5_check.1) 4
  rw [a072_4_5_check.2] at h
  exact h.symm

def a073_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1)]

theorem a073_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 73).edge
      (Flag7Catalog.representative 73).edge a073_0_1 = true ∧ a073_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a073_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 73) 1 =
      groupNumerator (Flag7Catalog.representative 73) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 73) a073_0_1
    (automorphism_of_check _ _ a073_0_1_check.1) 0
  rw [a073_0_1_check.2] at h
  exact h.symm

def a073_0_5 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 5), (1, 6), (2, 4)]

theorem a073_0_5_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 73).edge
      (Flag7Catalog.representative 73).edge a073_0_5 = true ∧ a073_0_5 0 = 5 := by
  decide +kernel

/-- The first-position groups 0 and 5 have the same exact sum. -/
theorem a073_0_5_orbit :
    groupNumerator (Flag7Catalog.representative 73) 5 =
      groupNumerator (Flag7Catalog.representative 73) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 73) a073_0_5
    (automorphism_of_check _ _ a073_0_5_check.1) 0
  rw [a073_0_5_check.2] at h
  exact h.symm

def a073_0_6 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 6), (1, 5), (2, 4), (5, 6)]

theorem a073_0_6_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 73).edge
      (Flag7Catalog.representative 73).edge a073_0_6 = true ∧ a073_0_6 0 = 6 := by
  decide +kernel

/-- The first-position groups 0 and 6 have the same exact sum. -/
theorem a073_0_6_orbit :
    groupNumerator (Flag7Catalog.representative 73) 6 =
      groupNumerator (Flag7Catalog.representative 73) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 73) a073_0_6
    (automorphism_of_check _ _ a073_0_6_check.1) 0
  rw [a073_0_6_check.2] at h
  exact h.symm

def a073_2_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 5), (1, 6), (2, 4)]

theorem a073_2_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 73).edge
      (Flag7Catalog.representative 73).edge a073_2_4 = true ∧ a073_2_4 2 = 4 := by
  decide +kernel

/-- The first-position groups 2 and 4 have the same exact sum. -/
theorem a073_2_4_orbit :
    groupNumerator (Flag7Catalog.representative 73) 4 =
      groupNumerator (Flag7Catalog.representative 73) 2 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 73) a073_2_4
    (automorphism_of_check _ _ a073_2_4_check.1) 2
  rw [a073_2_4_check.2] at h
  exact h.symm

def a074_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1)]

theorem a074_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 74).edge
      (Flag7Catalog.representative 74).edge a074_0_1 = true ∧ a074_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a074_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 74) 1 =
      groupNumerator (Flag7Catalog.representative 74) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 74) a074_0_1
    (automorphism_of_check _ _ a074_0_1_check.1) 0
  rw [a074_0_1_check.2] at h
  exact h.symm

def a074_2_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(2, 3), (5, 6)]

theorem a074_2_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 74).edge
      (Flag7Catalog.representative 74).edge a074_2_3 = true ∧ a074_2_3 2 = 3 := by
  decide +kernel

/-- The first-position groups 2 and 3 have the same exact sum. -/
theorem a074_2_3_orbit :
    groupNumerator (Flag7Catalog.representative 74) 3 =
      groupNumerator (Flag7Catalog.representative 74) 2 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 74) a074_2_3
    (automorphism_of_check _ _ a074_2_3_check.1) 2
  rw [a074_2_3_check.2] at h
  exact h.symm

def a074_5_6 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(2, 3), (5, 6)]

theorem a074_5_6_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 74).edge
      (Flag7Catalog.representative 74).edge a074_5_6 = true ∧ a074_5_6 5 = 6 := by
  decide +kernel

/-- The first-position groups 5 and 6 have the same exact sum. -/
theorem a074_5_6_orbit :
    groupNumerator (Flag7Catalog.representative 74) 6 =
      groupNumerator (Flag7Catalog.representative 74) 5 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 74) a074_5_6
    (automorphism_of_check _ _ a074_5_6_check.1) 5
  rw [a074_5_6_check.2] at h
  exact h.symm

def a075_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1)]

theorem a075_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 75).edge
      (Flag7Catalog.representative 75).edge a075_0_1 = true ∧ a075_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a075_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 75) 1 =
      groupNumerator (Flag7Catalog.representative 75) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 75) a075_0_1
    (automorphism_of_check _ _ a075_0_1_check.1) 0
  rw [a075_0_1_check.2] at h
  exact h.symm

def a076_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1)]

theorem a076_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 76).edge
      (Flag7Catalog.representative 76).edge a076_0_1 = true ∧ a076_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a076_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 76) 1 =
      groupNumerator (Flag7Catalog.representative 76) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 76) a076_0_1
    (automorphism_of_check _ _ a076_0_1_check.1) 0
  rw [a076_0_1_check.2] at h
  exact h.symm

def a076_0_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 4), (1, 6)]

theorem a076_0_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 76).edge
      (Flag7Catalog.representative 76).edge a076_0_4 = true ∧ a076_0_4 0 = 4 := by
  decide +kernel

/-- The first-position groups 0 and 4 have the same exact sum. -/
theorem a076_0_4_orbit :
    groupNumerator (Flag7Catalog.representative 76) 4 =
      groupNumerator (Flag7Catalog.representative 76) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 76) a076_0_4
    (automorphism_of_check _ _ a076_0_4_check.1) 0
  rw [a076_0_4_check.2] at h
  exact h.symm

def a076_0_6 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 6), (1, 4), (4, 6)]

theorem a076_0_6_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 76).edge
      (Flag7Catalog.representative 76).edge a076_0_6 = true ∧ a076_0_6 0 = 6 := by
  decide +kernel

/-- The first-position groups 0 and 6 have the same exact sum. -/
theorem a076_0_6_orbit :
    groupNumerator (Flag7Catalog.representative 76) 6 =
      groupNumerator (Flag7Catalog.representative 76) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 76) a076_0_6
    (automorphism_of_check _ _ a076_0_6_check.1) 0
  rw [a076_0_6_check.2] at h
  exact h.symm

def a076_2_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(2, 3)]

theorem a076_2_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 76).edge
      (Flag7Catalog.representative 76).edge a076_2_3 = true ∧ a076_2_3 2 = 3 := by
  decide +kernel

/-- The first-position groups 2 and 3 have the same exact sum. -/
theorem a076_2_3_orbit :
    groupNumerator (Flag7Catalog.representative 76) 3 =
      groupNumerator (Flag7Catalog.representative 76) 2 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 76) a076_2_3
    (automorphism_of_check _ _ a076_2_3_check.1) 2
  rw [a076_2_3_check.2] at h
  exact h.symm

def a077_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1)]

theorem a077_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 77).edge
      (Flag7Catalog.representative 77).edge a077_0_1 = true ∧ a077_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a077_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 77) 1 =
      groupNumerator (Flag7Catalog.representative 77) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 77) a077_0_1
    (automorphism_of_check _ _ a077_0_1_check.1) 0
  rw [a077_0_1_check.2] at h
  exact h.symm

def a078_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1)]

theorem a078_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 78).edge
      (Flag7Catalog.representative 78).edge a078_0_1 = true ∧ a078_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a078_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 78) 1 =
      groupNumerator (Flag7Catalog.representative 78) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 78) a078_0_1
    (automorphism_of_check _ _ a078_0_1_check.1) 0
  rw [a078_0_1_check.2] at h
  exact h.symm

def a078_0_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 2), (1, 3), (4, 5)]

theorem a078_0_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 78).edge
      (Flag7Catalog.representative 78).edge a078_0_2 = true ∧ a078_0_2 0 = 2 := by
  decide +kernel

/-- The first-position groups 0 and 2 have the same exact sum. -/
theorem a078_0_2_orbit :
    groupNumerator (Flag7Catalog.representative 78) 2 =
      groupNumerator (Flag7Catalog.representative 78) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 78) a078_0_2
    (automorphism_of_check _ _ a078_0_2_check.1) 0
  rw [a078_0_2_check.2] at h
  exact h.symm

def a078_0_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 3), (1, 2), (2, 3), (4, 5)]

theorem a078_0_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 78).edge
      (Flag7Catalog.representative 78).edge a078_0_3 = true ∧ a078_0_3 0 = 3 := by
  decide +kernel

/-- The first-position groups 0 and 3 have the same exact sum. -/
theorem a078_0_3_orbit :
    groupNumerator (Flag7Catalog.representative 78) 3 =
      groupNumerator (Flag7Catalog.representative 78) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 78) a078_0_3
    (automorphism_of_check _ _ a078_0_3_check.1) 0
  rw [a078_0_3_check.2] at h
  exact h.symm

def a078_4_5 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 2), (1, 3), (4, 5)]

theorem a078_4_5_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 78).edge
      (Flag7Catalog.representative 78).edge a078_4_5 = true ∧ a078_4_5 4 = 5 := by
  decide +kernel

/-- The first-position groups 4 and 5 have the same exact sum. -/
theorem a078_4_5_orbit :
    groupNumerator (Flag7Catalog.representative 78) 5 =
      groupNumerator (Flag7Catalog.representative 78) 4 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 78) a078_4_5
    (automorphism_of_check _ _ a078_4_5_check.1) 4
  rw [a078_4_5_check.2] at h
  exact h.symm

def a079_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1)]

theorem a079_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 79).edge
      (Flag7Catalog.representative 79).edge a079_0_1 = true ∧ a079_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a079_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 79) 1 =
      groupNumerator (Flag7Catalog.representative 79) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 79) a079_0_1
    (automorphism_of_check _ _ a079_0_1_check.1) 0
  rw [a079_0_1_check.2] at h
  exact h.symm

def a079_2_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(2, 3)]

theorem a079_2_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 79).edge
      (Flag7Catalog.representative 79).edge a079_2_3 = true ∧ a079_2_3 2 = 3 := by
  decide +kernel

/-- The first-position groups 2 and 3 have the same exact sum. -/
theorem a079_2_3_orbit :
    groupNumerator (Flag7Catalog.representative 79) 3 =
      groupNumerator (Flag7Catalog.representative 79) 2 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 79) a079_2_3
    (automorphism_of_check _ _ a079_2_3_check.1) 2
  rw [a079_2_3_check.2] at h
  exact h.symm

def a080_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1), (5, 6)]

theorem a080_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 80).edge
      (Flag7Catalog.representative 80).edge a080_0_1 = true ∧ a080_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a080_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 80) 1 =
      groupNumerator (Flag7Catalog.representative 80) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 80) a080_0_1
    (automorphism_of_check _ _ a080_0_1_check.1) 0
  rw [a080_0_1_check.2] at h
  exact h.symm

def a080_2_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(2, 3)]

theorem a080_2_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 80).edge
      (Flag7Catalog.representative 80).edge a080_2_3 = true ∧ a080_2_3 2 = 3 := by
  decide +kernel

/-- The first-position groups 2 and 3 have the same exact sum. -/
theorem a080_2_3_orbit :
    groupNumerator (Flag7Catalog.representative 80) 3 =
      groupNumerator (Flag7Catalog.representative 80) 2 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 80) a080_2_3
    (automorphism_of_check _ _ a080_2_3_check.1) 2
  rw [a080_2_3_check.2] at h
  exact h.symm

def a080_5_6 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1), (5, 6)]

theorem a080_5_6_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 80).edge
      (Flag7Catalog.representative 80).edge a080_5_6 = true ∧ a080_5_6 5 = 6 := by
  decide +kernel

/-- The first-position groups 5 and 6 have the same exact sum. -/
theorem a080_5_6_orbit :
    groupNumerator (Flag7Catalog.representative 80) 6 =
      groupNumerator (Flag7Catalog.representative 80) 5 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 80) a080_5_6
    (automorphism_of_check _ _ a080_5_6_check.1) 5
  rw [a080_5_6_check.2] at h
  exact h.symm

def a081_2_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(2, 3)]

theorem a081_2_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 81).edge
      (Flag7Catalog.representative 81).edge a081_2_3 = true ∧ a081_2_3 2 = 3 := by
  decide +kernel

/-- The first-position groups 2 and 3 have the same exact sum. -/
theorem a081_2_3_orbit :
    groupNumerator (Flag7Catalog.representative 81) 3 =
      groupNumerator (Flag7Catalog.representative 81) 2 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 81) a081_2_3
    (automorphism_of_check _ _ a081_2_3_check.1) 2
  rw [a081_2_3_check.2] at h
  exact h.symm

def a082_2_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(2, 3)]

theorem a082_2_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 82).edge
      (Flag7Catalog.representative 82).edge a082_2_3 = true ∧ a082_2_3 2 = 3 := by
  decide +kernel

/-- The first-position groups 2 and 3 have the same exact sum. -/
theorem a082_2_3_orbit :
    groupNumerator (Flag7Catalog.representative 82) 3 =
      groupNumerator (Flag7Catalog.representative 82) 2 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 82) a082_2_3
    (automorphism_of_check _ _ a082_2_3_check.1) 2
  rw [a082_2_3_check.2] at h
  exact h.symm

def a083_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1)]

theorem a083_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 83).edge
      (Flag7Catalog.representative 83).edge a083_0_1 = true ∧ a083_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a083_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 83) 1 =
      groupNumerator (Flag7Catalog.representative 83) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 83) a083_0_1
    (automorphism_of_check _ _ a083_0_1_check.1) 0
  rw [a083_0_1_check.2] at h
  exact h.symm

def a083_2_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(2, 3)]

theorem a083_2_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 83).edge
      (Flag7Catalog.representative 83).edge a083_2_3 = true ∧ a083_2_3 2 = 3 := by
  decide +kernel

/-- The first-position groups 2 and 3 have the same exact sum. -/
theorem a083_2_3_orbit :
    groupNumerator (Flag7Catalog.representative 83) 3 =
      groupNumerator (Flag7Catalog.representative 83) 2 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 83) a083_2_3
    (automorphism_of_check _ _ a083_2_3_check.1) 2
  rw [a083_2_3_check.2] at h
  exact h.symm

def a083_5_6 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(5, 6)]

theorem a083_5_6_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 83).edge
      (Flag7Catalog.representative 83).edge a083_5_6 = true ∧ a083_5_6 5 = 6 := by
  decide +kernel

/-- The first-position groups 5 and 6 have the same exact sum. -/
theorem a083_5_6_orbit :
    groupNumerator (Flag7Catalog.representative 83) 6 =
      groupNumerator (Flag7Catalog.representative 83) 5 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 83) a083_5_6
    (automorphism_of_check _ _ a083_5_6_check.1) 5
  rw [a083_5_6_check.2] at h
  exact h.symm

def a084_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1)]

theorem a084_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 84).edge
      (Flag7Catalog.representative 84).edge a084_0_1 = true ∧ a084_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a084_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 84) 1 =
      groupNumerator (Flag7Catalog.representative 84) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 84) a084_0_1
    (automorphism_of_check _ _ a084_0_1_check.1) 0
  rw [a084_0_1_check.2] at h
  exact h.symm

def a084_0_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 2), (1, 3), (4, 5)]

theorem a084_0_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 84).edge
      (Flag7Catalog.representative 84).edge a084_0_2 = true ∧ a084_0_2 0 = 2 := by
  decide +kernel

/-- The first-position groups 0 and 2 have the same exact sum. -/
theorem a084_0_2_orbit :
    groupNumerator (Flag7Catalog.representative 84) 2 =
      groupNumerator (Flag7Catalog.representative 84) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 84) a084_0_2
    (automorphism_of_check _ _ a084_0_2_check.1) 0
  rw [a084_0_2_check.2] at h
  exact h.symm

def a084_0_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 3), (1, 2), (2, 3), (4, 5)]

theorem a084_0_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 84).edge
      (Flag7Catalog.representative 84).edge a084_0_3 = true ∧ a084_0_3 0 = 3 := by
  decide +kernel

/-- The first-position groups 0 and 3 have the same exact sum. -/
theorem a084_0_3_orbit :
    groupNumerator (Flag7Catalog.representative 84) 3 =
      groupNumerator (Flag7Catalog.representative 84) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 84) a084_0_3
    (automorphism_of_check _ _ a084_0_3_check.1) 0
  rw [a084_0_3_check.2] at h
  exact h.symm

def a084_4_5 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 2), (1, 3), (4, 5)]

theorem a084_4_5_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 84).edge
      (Flag7Catalog.representative 84).edge a084_4_5 = true ∧ a084_4_5 4 = 5 := by
  decide +kernel

/-- The first-position groups 4 and 5 have the same exact sum. -/
theorem a084_4_5_orbit :
    groupNumerator (Flag7Catalog.representative 84) 5 =
      groupNumerator (Flag7Catalog.representative 84) 4 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 84) a084_4_5
    (automorphism_of_check _ _ a084_4_5_check.1) 4
  rw [a084_4_5_check.2] at h
  exact h.symm

def a085_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1)]

theorem a085_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 85).edge
      (Flag7Catalog.representative 85).edge a085_0_1 = true ∧ a085_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a085_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 85) 1 =
      groupNumerator (Flag7Catalog.representative 85) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 85) a085_0_1
    (automorphism_of_check _ _ a085_0_1_check.1) 0
  rw [a085_0_1_check.2] at h
  exact h.symm

def a085_0_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 2), (1, 2)]

theorem a085_0_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 85).edge
      (Flag7Catalog.representative 85).edge a085_0_2 = true ∧ a085_0_2 0 = 2 := by
  decide +kernel

/-- The first-position groups 0 and 2 have the same exact sum. -/
theorem a085_0_2_orbit :
    groupNumerator (Flag7Catalog.representative 85) 2 =
      groupNumerator (Flag7Catalog.representative 85) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 85) a085_0_2
    (automorphism_of_check _ _ a085_0_2_check.1) 0
  rw [a085_0_2_check.2] at h
  exact h.symm

def a085_0_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 4), (1, 5), (2, 6)]

theorem a085_0_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 85).edge
      (Flag7Catalog.representative 85).edge a085_0_4 = true ∧ a085_0_4 0 = 4 := by
  decide +kernel

/-- The first-position groups 0 and 4 have the same exact sum. -/
theorem a085_0_4_orbit :
    groupNumerator (Flag7Catalog.representative 85) 4 =
      groupNumerator (Flag7Catalog.representative 85) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 85) a085_0_4
    (automorphism_of_check _ _ a085_0_4_check.1) 0
  rw [a085_0_4_check.2] at h
  exact h.symm

def a085_0_5 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 5), (1, 4), (2, 6), (4, 5)]

theorem a085_0_5_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 85).edge
      (Flag7Catalog.representative 85).edge a085_0_5 = true ∧ a085_0_5 0 = 5 := by
  decide +kernel

/-- The first-position groups 0 and 5 have the same exact sum. -/
theorem a085_0_5_orbit :
    groupNumerator (Flag7Catalog.representative 85) 5 =
      groupNumerator (Flag7Catalog.representative 85) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 85) a085_0_5
    (automorphism_of_check _ _ a085_0_5_check.1) 0
  rw [a085_0_5_check.2] at h
  exact h.symm

def a085_0_6 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 6), (1, 4), (2, 5), (4, 6), (5, 6)]

theorem a085_0_6_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 85).edge
      (Flag7Catalog.representative 85).edge a085_0_6 = true ∧ a085_0_6 0 = 6 := by
  decide +kernel

/-- The first-position groups 0 and 6 have the same exact sum. -/
theorem a085_0_6_orbit :
    groupNumerator (Flag7Catalog.representative 85) 6 =
      groupNumerator (Flag7Catalog.representative 85) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 85) a085_0_6
    (automorphism_of_check _ _ a085_0_6_check.1) 0
  rw [a085_0_6_check.2] at h
  exact h.symm

def a086_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1)]

theorem a086_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 86).edge
      (Flag7Catalog.representative 86).edge a086_0_1 = true ∧ a086_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a086_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 86) 1 =
      groupNumerator (Flag7Catalog.representative 86) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 86) a086_0_1
    (automorphism_of_check _ _ a086_0_1_check.1) 0
  rw [a086_0_1_check.2] at h
  exact h.symm

def a086_0_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 2), (1, 2)]

theorem a086_0_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 86).edge
      (Flag7Catalog.representative 86).edge a086_0_2 = true ∧ a086_0_2 0 = 2 := by
  decide +kernel

/-- The first-position groups 0 and 2 have the same exact sum. -/
theorem a086_0_2_orbit :
    groupNumerator (Flag7Catalog.representative 86) 2 =
      groupNumerator (Flag7Catalog.representative 86) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 86) a086_0_2
    (automorphism_of_check _ _ a086_0_2_check.1) 0
  rw [a086_0_2_check.2] at h
  exact h.symm

def a086_4_5 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(4, 5)]

theorem a086_4_5_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 86).edge
      (Flag7Catalog.representative 86).edge a086_4_5 = true ∧ a086_4_5 4 = 5 := by
  decide +kernel

/-- The first-position groups 4 and 5 have the same exact sum. -/
theorem a086_4_5_orbit :
    groupNumerator (Flag7Catalog.representative 86) 5 =
      groupNumerator (Flag7Catalog.representative 86) 4 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 86) a086_4_5
    (automorphism_of_check _ _ a086_4_5_check.1) 4
  rw [a086_4_5_check.2] at h
  exact h.symm

def a087_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1)]

theorem a087_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 87).edge
      (Flag7Catalog.representative 87).edge a087_0_1 = true ∧ a087_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a087_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 87) 1 =
      groupNumerator (Flag7Catalog.representative 87) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 87) a087_0_1
    (automorphism_of_check _ _ a087_0_1_check.1) 0
  rw [a087_0_1_check.2] at h
  exact h.symm

def a087_2_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(2, 3), (4, 5)]

theorem a087_2_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 87).edge
      (Flag7Catalog.representative 87).edge a087_2_3 = true ∧ a087_2_3 2 = 3 := by
  decide +kernel

/-- The first-position groups 2 and 3 have the same exact sum. -/
theorem a087_2_3_orbit :
    groupNumerator (Flag7Catalog.representative 87) 3 =
      groupNumerator (Flag7Catalog.representative 87) 2 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 87) a087_2_3
    (automorphism_of_check _ _ a087_2_3_check.1) 2
  rw [a087_2_3_check.2] at h
  exact h.symm

def a087_4_5 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(2, 3), (4, 5)]

theorem a087_4_5_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 87).edge
      (Flag7Catalog.representative 87).edge a087_4_5 = true ∧ a087_4_5 4 = 5 := by
  decide +kernel

/-- The first-position groups 4 and 5 have the same exact sum. -/
theorem a087_4_5_orbit :
    groupNumerator (Flag7Catalog.representative 87) 5 =
      groupNumerator (Flag7Catalog.representative 87) 4 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 87) a087_4_5
    (automorphism_of_check _ _ a087_4_5_check.1) 4
  rw [a087_4_5_check.2] at h
  exact h.symm

def a088_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1)]

theorem a088_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 88).edge
      (Flag7Catalog.representative 88).edge a088_0_1 = true ∧ a088_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a088_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 88) 1 =
      groupNumerator (Flag7Catalog.representative 88) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 88) a088_0_1
    (automorphism_of_check _ _ a088_0_1_check.1) 0
  rw [a088_0_1_check.2] at h
  exact h.symm

def a088_0_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 2), (1, 2)]

theorem a088_0_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 88).edge
      (Flag7Catalog.representative 88).edge a088_0_2 = true ∧ a088_0_2 0 = 2 := by
  decide +kernel

/-- The first-position groups 0 and 2 have the same exact sum. -/
theorem a088_0_2_orbit :
    groupNumerator (Flag7Catalog.representative 88) 2 =
      groupNumerator (Flag7Catalog.representative 88) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 88) a088_0_2
    (automorphism_of_check _ _ a088_0_2_check.1) 0
  rw [a088_0_2_check.2] at h
  exact h.symm

def a088_5_6 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(5, 6)]

theorem a088_5_6_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 88).edge
      (Flag7Catalog.representative 88).edge a088_5_6 = true ∧ a088_5_6 5 = 6 := by
  decide +kernel

/-- The first-position groups 5 and 6 have the same exact sum. -/
theorem a088_5_6_orbit :
    groupNumerator (Flag7Catalog.representative 88) 6 =
      groupNumerator (Flag7Catalog.representative 88) 5 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 88) a088_5_6
    (automorphism_of_check _ _ a088_5_6_check.1) 5
  rw [a088_5_6_check.2] at h
  exact h.symm

def a089_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1)]

theorem a089_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 89).edge
      (Flag7Catalog.representative 89).edge a089_0_1 = true ∧ a089_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a089_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 89) 1 =
      groupNumerator (Flag7Catalog.representative 89) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 89) a089_0_1
    (automorphism_of_check _ _ a089_0_1_check.1) 0
  rw [a089_0_1_check.2] at h
  exact h.symm

def a089_0_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 2), (1, 2)]

theorem a089_0_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 89).edge
      (Flag7Catalog.representative 89).edge a089_0_2 = true ∧ a089_0_2 0 = 2 := by
  decide +kernel

/-- The first-position groups 0 and 2 have the same exact sum. -/
theorem a089_0_2_orbit :
    groupNumerator (Flag7Catalog.representative 89) 2 =
      groupNumerator (Flag7Catalog.representative 89) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 89) a089_0_2
    (automorphism_of_check _ _ a089_0_2_check.1) 0
  rw [a089_0_2_check.2] at h
  exact h.symm

def a089_0_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 3), (1, 3), (2, 3)]

theorem a089_0_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 89).edge
      (Flag7Catalog.representative 89).edge a089_0_3 = true ∧ a089_0_3 0 = 3 := by
  decide +kernel

/-- The first-position groups 0 and 3 have the same exact sum. -/
theorem a089_0_3_orbit :
    groupNumerator (Flag7Catalog.representative 89) 3 =
      groupNumerator (Flag7Catalog.representative 89) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 89) a089_0_3
    (automorphism_of_check _ _ a089_0_3_check.1) 0
  rw [a089_0_3_check.2] at h
  exact h.symm

def a089_4_5 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(4, 5)]

theorem a089_4_5_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 89).edge
      (Flag7Catalog.representative 89).edge a089_4_5 = true ∧ a089_4_5 4 = 5 := by
  decide +kernel

/-- The first-position groups 4 and 5 have the same exact sum. -/
theorem a089_4_5_orbit :
    groupNumerator (Flag7Catalog.representative 89) 5 =
      groupNumerator (Flag7Catalog.representative 89) 4 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 89) a089_4_5
    (automorphism_of_check _ _ a089_4_5_check.1) 4
  rw [a089_4_5_check.2] at h
  exact h.symm

def a089_4_6 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(4, 6), (5, 6)]

theorem a089_4_6_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 89).edge
      (Flag7Catalog.representative 89).edge a089_4_6 = true ∧ a089_4_6 4 = 6 := by
  decide +kernel

/-- The first-position groups 4 and 6 have the same exact sum. -/
theorem a089_4_6_orbit :
    groupNumerator (Flag7Catalog.representative 89) 6 =
      groupNumerator (Flag7Catalog.representative 89) 4 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 89) a089_4_6
    (automorphism_of_check _ _ a089_4_6_check.1) 4
  rw [a089_4_6_check.2] at h
  exact h.symm

def a090_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1), (3, 4)]

theorem a090_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 90).edge
      (Flag7Catalog.representative 90).edge a090_0_1 = true ∧ a090_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a090_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 90) 1 =
      groupNumerator (Flag7Catalog.representative 90) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 90) a090_0_1
    (automorphism_of_check _ _ a090_0_1_check.1) 0
  rw [a090_0_1_check.2] at h
  exact h.symm

def a090_2_5 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(2, 5)]

theorem a090_2_5_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 90).edge
      (Flag7Catalog.representative 90).edge a090_2_5 = true ∧ a090_2_5 2 = 5 := by
  decide +kernel

/-- The first-position groups 2 and 5 have the same exact sum. -/
theorem a090_2_5_orbit :
    groupNumerator (Flag7Catalog.representative 90) 5 =
      groupNumerator (Flag7Catalog.representative 90) 2 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 90) a090_2_5
    (automorphism_of_check _ _ a090_2_5_check.1) 2
  rw [a090_2_5_check.2] at h
  exact h.symm

def a090_3_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1), (3, 4)]

theorem a090_3_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 90).edge
      (Flag7Catalog.representative 90).edge a090_3_4 = true ∧ a090_3_4 3 = 4 := by
  decide +kernel

/-- The first-position groups 3 and 4 have the same exact sum. -/
theorem a090_3_4_orbit :
    groupNumerator (Flag7Catalog.representative 90) 4 =
      groupNumerator (Flag7Catalog.representative 90) 3 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 90) a090_3_4
    (automorphism_of_check _ _ a090_3_4_check.1) 3
  rw [a090_3_4_check.2] at h
  exact h.symm

def a091_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1), (3, 4)]

theorem a091_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 91).edge
      (Flag7Catalog.representative 91).edge a091_0_1 = true ∧ a091_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a091_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 91) 1 =
      groupNumerator (Flag7Catalog.representative 91) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 91) a091_0_1
    (automorphism_of_check _ _ a091_0_1_check.1) 0
  rw [a091_0_1_check.2] at h
  exact h.symm

def a091_0_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 2), (1, 2), (3, 5), (4, 5)]

theorem a091_0_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 91).edge
      (Flag7Catalog.representative 91).edge a091_0_2 = true ∧ a091_0_2 0 = 2 := by
  decide +kernel

/-- The first-position groups 0 and 2 have the same exact sum. -/
theorem a091_0_2_orbit :
    groupNumerator (Flag7Catalog.representative 91) 2 =
      groupNumerator (Flag7Catalog.representative 91) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 91) a091_0_2
    (automorphism_of_check _ _ a091_0_2_check.1) 0
  rw [a091_0_2_check.2] at h
  exact h.symm

def a091_3_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1), (3, 4)]

theorem a091_3_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 91).edge
      (Flag7Catalog.representative 91).edge a091_3_4 = true ∧ a091_3_4 3 = 4 := by
  decide +kernel

/-- The first-position groups 3 and 4 have the same exact sum. -/
theorem a091_3_4_orbit :
    groupNumerator (Flag7Catalog.representative 91) 4 =
      groupNumerator (Flag7Catalog.representative 91) 3 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 91) a091_3_4
    (automorphism_of_check _ _ a091_3_4_check.1) 3
  rw [a091_3_4_check.2] at h
  exact h.symm

def a091_3_5 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 2), (1, 2), (3, 5), (4, 5)]

theorem a091_3_5_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 91).edge
      (Flag7Catalog.representative 91).edge a091_3_5 = true ∧ a091_3_5 3 = 5 := by
  decide +kernel

/-- The first-position groups 3 and 5 have the same exact sum. -/
theorem a091_3_5_orbit :
    groupNumerator (Flag7Catalog.representative 91) 5 =
      groupNumerator (Flag7Catalog.representative 91) 3 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 91) a091_3_5
    (automorphism_of_check _ _ a091_3_5_check.1) 3
  rw [a091_3_5_check.2] at h
  exact h.symm

def a092_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1), (3, 4), (5, 6)]

theorem a092_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 92).edge
      (Flag7Catalog.representative 92).edge a092_0_1 = true ∧ a092_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a092_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 92) 1 =
      groupNumerator (Flag7Catalog.representative 92) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 92) a092_0_1
    (automorphism_of_check _ _ a092_0_1_check.1) 0
  rw [a092_0_1_check.2] at h
  exact h.symm

def a092_3_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1), (3, 4), (5, 6)]

theorem a092_3_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 92).edge
      (Flag7Catalog.representative 92).edge a092_3_4 = true ∧ a092_3_4 3 = 4 := by
  decide +kernel

/-- The first-position groups 3 and 4 have the same exact sum. -/
theorem a092_3_4_orbit :
    groupNumerator (Flag7Catalog.representative 92) 4 =
      groupNumerator (Flag7Catalog.representative 92) 3 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 92) a092_3_4
    (automorphism_of_check _ _ a092_3_4_check.1) 3
  rw [a092_3_4_check.2] at h
  exact h.symm

def a092_5_6 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1), (3, 4), (5, 6)]

theorem a092_5_6_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 92).edge
      (Flag7Catalog.representative 92).edge a092_5_6 = true ∧ a092_5_6 5 = 6 := by
  decide +kernel

/-- The first-position groups 5 and 6 have the same exact sum. -/
theorem a092_5_6_orbit :
    groupNumerator (Flag7Catalog.representative 92) 6 =
      groupNumerator (Flag7Catalog.representative 92) 5 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 92) a092_5_6
    (automorphism_of_check _ _ a092_5_6_check.1) 5
  rw [a092_5_6_check.2] at h
  exact h.symm

def a094_0_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 2), (3, 6)]

theorem a094_0_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 94).edge
      (Flag7Catalog.representative 94).edge a094_0_2 = true ∧ a094_0_2 0 = 2 := by
  decide +kernel

/-- The first-position groups 0 and 2 have the same exact sum. -/
theorem a094_0_2_orbit :
    groupNumerator (Flag7Catalog.representative 94) 2 =
      groupNumerator (Flag7Catalog.representative 94) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 94) a094_0_2
    (automorphism_of_check _ _ a094_0_2_check.1) 0
  rw [a094_0_2_check.2] at h
  exact h.symm

def a094_0_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 3), (5, 6)]

theorem a094_0_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 94).edge
      (Flag7Catalog.representative 94).edge a094_0_3 = true ∧ a094_0_3 0 = 3 := by
  decide +kernel

/-- The first-position groups 0 and 3 have the same exact sum. -/
theorem a094_0_3_orbit :
    groupNumerator (Flag7Catalog.representative 94) 3 =
      groupNumerator (Flag7Catalog.representative 94) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 94) a094_0_3
    (automorphism_of_check _ _ a094_0_3_check.1) 0
  rw [a094_0_3_check.2] at h
  exact h.symm

def a094_0_5 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 5), (2, 3)]

theorem a094_0_5_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 94).edge
      (Flag7Catalog.representative 94).edge a094_0_5 = true ∧ a094_0_5 0 = 5 := by
  decide +kernel

/-- The first-position groups 0 and 5 have the same exact sum. -/
theorem a094_0_5_orbit :
    groupNumerator (Flag7Catalog.representative 94) 5 =
      groupNumerator (Flag7Catalog.representative 94) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 94) a094_0_5
    (automorphism_of_check _ _ a094_0_5_check.1) 0
  rw [a094_0_5_check.2] at h
  exact h.symm

def a094_0_6 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 6), (2, 6), (3, 6), (5, 6)]

theorem a094_0_6_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 94).edge
      (Flag7Catalog.representative 94).edge a094_0_6 = true ∧ a094_0_6 0 = 6 := by
  decide +kernel

/-- The first-position groups 0 and 6 have the same exact sum. -/
theorem a094_0_6_orbit :
    groupNumerator (Flag7Catalog.representative 94) 6 =
      groupNumerator (Flag7Catalog.representative 94) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 94) a094_0_6
    (automorphism_of_check _ _ a094_0_6_check.1) 0
  rw [a094_0_6_check.2] at h
  exact h.symm

def a094_1_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 4)]

theorem a094_1_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 94).edge
      (Flag7Catalog.representative 94).edge a094_1_4 = true ∧ a094_1_4 1 = 4 := by
  decide +kernel

/-- The first-position groups 1 and 4 have the same exact sum. -/
theorem a094_1_4_orbit :
    groupNumerator (Flag7Catalog.representative 94) 4 =
      groupNumerator (Flag7Catalog.representative 94) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 94) a094_1_4
    (automorphism_of_check _ _ a094_1_4_check.1) 1
  rw [a094_1_4_check.2] at h
  exact h.symm

def a095_0_5 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 5), (2, 3)]

theorem a095_0_5_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 95).edge
      (Flag7Catalog.representative 95).edge a095_0_5 = true ∧ a095_0_5 0 = 5 := by
  decide +kernel

/-- The first-position groups 0 and 5 have the same exact sum. -/
theorem a095_0_5_orbit :
    groupNumerator (Flag7Catalog.representative 95) 5 =
      groupNumerator (Flag7Catalog.representative 95) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 95) a095_0_5
    (automorphism_of_check _ _ a095_0_5_check.1) 0
  rw [a095_0_5_check.2] at h
  exact h.symm

def a095_2_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 5), (2, 3)]

theorem a095_2_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 95).edge
      (Flag7Catalog.representative 95).edge a095_2_3 = true ∧ a095_2_3 2 = 3 := by
  decide +kernel

/-- The first-position groups 2 and 3 have the same exact sum. -/
theorem a095_2_3_orbit :
    groupNumerator (Flag7Catalog.representative 95) 3 =
      groupNumerator (Flag7Catalog.representative 95) 2 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 95) a095_2_3
    (automorphism_of_check _ _ a095_2_3_check.1) 2
  rw [a095_2_3_check.2] at h
  exact h.symm

def a096_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1), (3, 4)]

theorem a096_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 96).edge
      (Flag7Catalog.representative 96).edge a096_0_1 = true ∧ a096_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a096_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 96) 1 =
      groupNumerator (Flag7Catalog.representative 96) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 96) a096_0_1
    (automorphism_of_check _ _ a096_0_1_check.1) 0
  rw [a096_0_1_check.2] at h
  exact h.symm

def a096_0_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 3), (1, 4), (5, 6)]

theorem a096_0_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 96).edge
      (Flag7Catalog.representative 96).edge a096_0_3 = true ∧ a096_0_3 0 = 3 := by
  decide +kernel

/-- The first-position groups 0 and 3 have the same exact sum. -/
theorem a096_0_3_orbit :
    groupNumerator (Flag7Catalog.representative 96) 3 =
      groupNumerator (Flag7Catalog.representative 96) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 96) a096_0_3
    (automorphism_of_check _ _ a096_0_3_check.1) 0
  rw [a096_0_3_check.2] at h
  exact h.symm

def a096_0_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 4), (1, 3), (5, 6)]

theorem a096_0_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 96).edge
      (Flag7Catalog.representative 96).edge a096_0_4 = true ∧ a096_0_4 0 = 4 := by
  decide +kernel

/-- The first-position groups 0 and 4 have the same exact sum. -/
theorem a096_0_4_orbit :
    groupNumerator (Flag7Catalog.representative 96) 4 =
      groupNumerator (Flag7Catalog.representative 96) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 96) a096_0_4
    (automorphism_of_check _ _ a096_0_4_check.1) 0
  rw [a096_0_4_check.2] at h
  exact h.symm

def a096_5_6 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 3), (1, 4), (5, 6)]

theorem a096_5_6_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 96).edge
      (Flag7Catalog.representative 96).edge a096_5_6 = true ∧ a096_5_6 5 = 6 := by
  decide +kernel

/-- The first-position groups 5 and 6 have the same exact sum. -/
theorem a096_5_6_orbit :
    groupNumerator (Flag7Catalog.representative 96) 6 =
      groupNumerator (Flag7Catalog.representative 96) 5 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 96) a096_5_6
    (automorphism_of_check _ _ a096_5_6_check.1) 5
  rw [a096_5_6_check.2] at h
  exact h.symm

def a098_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1), (2, 6), (3, 5)]

theorem a098_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 98).edge
      (Flag7Catalog.representative 98).edge a098_0_1 = true ∧ a098_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a098_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 98) 1 =
      groupNumerator (Flag7Catalog.representative 98) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 98) a098_0_1
    (automorphism_of_check _ _ a098_0_1_check.1) 0
  rw [a098_0_1_check.2] at h
  exact h.symm

def a098_0_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 2), (3, 6), (4, 5)]

theorem a098_0_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 98).edge
      (Flag7Catalog.representative 98).edge a098_0_2 = true ∧ a098_0_2 0 = 2 := by
  decide +kernel

/-- The first-position groups 0 and 2 have the same exact sum. -/
theorem a098_0_2_orbit :
    groupNumerator (Flag7Catalog.representative 98) 2 =
      groupNumerator (Flag7Catalog.representative 98) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 98) a098_0_2
    (automorphism_of_check _ _ a098_0_2_check.1) 0
  rw [a098_0_2_check.2] at h
  exact h.symm

def a098_0_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 3), (1, 2), (4, 6)]

theorem a098_0_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 98).edge
      (Flag7Catalog.representative 98).edge a098_0_3 = true ∧ a098_0_3 0 = 3 := by
  decide +kernel

/-- The first-position groups 0 and 3 have the same exact sum. -/
theorem a098_0_3_orbit :
    groupNumerator (Flag7Catalog.representative 98) 3 =
      groupNumerator (Flag7Catalog.representative 98) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 98) a098_0_3
    (automorphism_of_check _ _ a098_0_3_check.1) 0
  rw [a098_0_3_check.2] at h
  exact h.symm

def a098_0_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 4), (1, 3), (5, 6)]

theorem a098_0_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 98).edge
      (Flag7Catalog.representative 98).edge a098_0_4 = true ∧ a098_0_4 0 = 4 := by
  decide +kernel

/-- The first-position groups 0 and 4 have the same exact sum. -/
theorem a098_0_4_orbit :
    groupNumerator (Flag7Catalog.representative 98) 4 =
      groupNumerator (Flag7Catalog.representative 98) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 98) a098_0_4
    (automorphism_of_check _ _ a098_0_4_check.1) 0
  rw [a098_0_4_check.2] at h
  exact h.symm

def a098_0_5 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 5), (1, 4), (2, 3)]

theorem a098_0_5_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 98).edge
      (Flag7Catalog.representative 98).edge a098_0_5 = true ∧ a098_0_5 0 = 5 := by
  decide +kernel

/-- The first-position groups 0 and 5 have the same exact sum. -/
theorem a098_0_5_orbit :
    groupNumerator (Flag7Catalog.representative 98) 5 =
      groupNumerator (Flag7Catalog.representative 98) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 98) a098_0_5
    (automorphism_of_check _ _ a098_0_5_check.1) 0
  rw [a098_0_5_check.2] at h
  exact h.symm

def a098_0_6 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6)]

theorem a098_0_6_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 98).edge
      (Flag7Catalog.representative 98).edge a098_0_6 = true ∧ a098_0_6 0 = 6 := by
  decide +kernel

/-- The first-position groups 0 and 6 have the same exact sum. -/
theorem a098_0_6_orbit :
    groupNumerator (Flag7Catalog.representative 98) 6 =
      groupNumerator (Flag7Catalog.representative 98) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 98) a098_0_6
    (automorphism_of_check _ _ a098_0_6_check.1) 0
  rw [a098_0_6_check.2] at h
  exact h.symm

def a099_1_6 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 6), (2, 5), (3, 4)]

theorem a099_1_6_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 99).edge
      (Flag7Catalog.representative 99).edge a099_1_6 = true ∧ a099_1_6 1 = 6 := by
  decide +kernel

/-- The first-position groups 1 and 6 have the same exact sum. -/
theorem a099_1_6_orbit :
    groupNumerator (Flag7Catalog.representative 99) 6 =
      groupNumerator (Flag7Catalog.representative 99) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 99) a099_1_6
    (automorphism_of_check _ _ a099_1_6_check.1) 1
  rw [a099_1_6_check.2] at h
  exact h.symm

def a099_2_5 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 6), (2, 5), (3, 4)]

theorem a099_2_5_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 99).edge
      (Flag7Catalog.representative 99).edge a099_2_5 = true ∧ a099_2_5 2 = 5 := by
  decide +kernel

/-- The first-position groups 2 and 5 have the same exact sum. -/
theorem a099_2_5_orbit :
    groupNumerator (Flag7Catalog.representative 99) 5 =
      groupNumerator (Flag7Catalog.representative 99) 2 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 99) a099_2_5
    (automorphism_of_check _ _ a099_2_5_check.1) 2
  rw [a099_2_5_check.2] at h
  exact h.symm

def a099_3_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 6), (2, 5), (3, 4)]

theorem a099_3_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 99).edge
      (Flag7Catalog.representative 99).edge a099_3_4 = true ∧ a099_3_4 3 = 4 := by
  decide +kernel

/-- The first-position groups 3 and 4 have the same exact sum. -/
theorem a099_3_4_orbit :
    groupNumerator (Flag7Catalog.representative 99) 4 =
      groupNumerator (Flag7Catalog.representative 99) 3 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 99) a099_3_4
    (automorphism_of_check _ _ a099_3_4_check.1) 3
  rw [a099_3_4_check.2] at h
  exact h.symm

def a100_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1), (3, 5)]

theorem a100_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 100).edge
      (Flag7Catalog.representative 100).edge a100_0_1 = true ∧ a100_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a100_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 100) 1 =
      groupNumerator (Flag7Catalog.representative 100) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 100) a100_0_1
    (automorphism_of_check _ _ a100_0_1_check.1) 0
  rw [a100_0_1_check.2] at h
  exact h.symm

def a100_3_5 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1), (3, 5)]

theorem a100_3_5_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 100).edge
      (Flag7Catalog.representative 100).edge a100_3_5 = true ∧ a100_3_5 3 = 5 := by
  decide +kernel

/-- The first-position groups 3 and 5 have the same exact sum. -/
theorem a100_3_5_orbit :
    groupNumerator (Flag7Catalog.representative 100) 5 =
      groupNumerator (Flag7Catalog.representative 100) 3 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 100) a100_3_5
    (automorphism_of_check _ _ a100_3_5_check.1) 3
  rw [a100_3_5_check.2] at h
  exact h.symm

def a101_0_5 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 5), (1, 6), (2, 4)]

theorem a101_0_5_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 101).edge
      (Flag7Catalog.representative 101).edge a101_0_5 = true ∧ a101_0_5 0 = 5 := by
  decide +kernel

/-- The first-position groups 0 and 5 have the same exact sum. -/
theorem a101_0_5_orbit :
    groupNumerator (Flag7Catalog.representative 101) 5 =
      groupNumerator (Flag7Catalog.representative 101) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 101) a101_0_5
    (automorphism_of_check _ _ a101_0_5_check.1) 0
  rw [a101_0_5_check.2] at h
  exact h.symm

def a101_1_6 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 5), (1, 6), (2, 4)]

theorem a101_1_6_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 101).edge
      (Flag7Catalog.representative 101).edge a101_1_6 = true ∧ a101_1_6 1 = 6 := by
  decide +kernel

/-- The first-position groups 1 and 6 have the same exact sum. -/
theorem a101_1_6_orbit :
    groupNumerator (Flag7Catalog.representative 101) 6 =
      groupNumerator (Flag7Catalog.representative 101) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 101) a101_1_6
    (automorphism_of_check _ _ a101_1_6_check.1) 1
  rw [a101_1_6_check.2] at h
  exact h.symm

def a101_2_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 5), (1, 6), (2, 4)]

theorem a101_2_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 101).edge
      (Flag7Catalog.representative 101).edge a101_2_4 = true ∧ a101_2_4 2 = 4 := by
  decide +kernel

/-- The first-position groups 2 and 4 have the same exact sum. -/
theorem a101_2_4_orbit :
    groupNumerator (Flag7Catalog.representative 101) 4 =
      groupNumerator (Flag7Catalog.representative 101) 2 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 101) a101_2_4
    (automorphism_of_check _ _ a101_2_4_check.1) 2
  rw [a101_2_4_check.2] at h
  exact h.symm

def a102_1_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 2)]

theorem a102_1_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 102).edge
      (Flag7Catalog.representative 102).edge a102_1_2 = true ∧ a102_1_2 1 = 2 := by
  decide +kernel

/-- The first-position groups 1 and 2 have the same exact sum. -/
theorem a102_1_2_orbit :
    groupNumerator (Flag7Catalog.representative 102) 2 =
      groupNumerator (Flag7Catalog.representative 102) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 102) a102_1_2
    (automorphism_of_check _ _ a102_1_2_check.1) 1
  rw [a102_1_2_check.2] at h
  exact h.symm

def a102_4_5 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(4, 5)]

theorem a102_4_5_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 102).edge
      (Flag7Catalog.representative 102).edge a102_4_5 = true ∧ a102_4_5 4 = 5 := by
  decide +kernel

/-- The first-position groups 4 and 5 have the same exact sum. -/
theorem a102_4_5_orbit :
    groupNumerator (Flag7Catalog.representative 102) 5 =
      groupNumerator (Flag7Catalog.representative 102) 4 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 102) a102_4_5
    (automorphism_of_check _ _ a102_4_5_check.1) 4
  rw [a102_4_5_check.2] at h
  exact h.symm

def a103_1_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 2)]

theorem a103_1_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 103).edge
      (Flag7Catalog.representative 103).edge a103_1_2 = true ∧ a103_1_2 1 = 2 := by
  decide +kernel

/-- The first-position groups 1 and 2 have the same exact sum. -/
theorem a103_1_2_orbit :
    groupNumerator (Flag7Catalog.representative 103) 2 =
      groupNumerator (Flag7Catalog.representative 103) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 103) a103_1_2
    (automorphism_of_check _ _ a103_1_2_check.1) 1
  rw [a103_1_2_check.2] at h
  exact h.symm

def a103_5_6 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(5, 6)]

theorem a103_5_6_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 103).edge
      (Flag7Catalog.representative 103).edge a103_5_6 = true ∧ a103_5_6 5 = 6 := by
  decide +kernel

/-- The first-position groups 5 and 6 have the same exact sum. -/
theorem a103_5_6_orbit :
    groupNumerator (Flag7Catalog.representative 103) 6 =
      groupNumerator (Flag7Catalog.representative 103) 5 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 103) a103_5_6
    (automorphism_of_check _ _ a103_5_6_check.1) 5
  rw [a103_5_6_check.2] at h
  exact h.symm

def a104_0_3 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 3), (5, 6)]

theorem a104_0_3_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 104).edge
      (Flag7Catalog.representative 104).edge a104_0_3 = true ∧ a104_0_3 0 = 3 := by
  decide +kernel

/-- The first-position groups 0 and 3 have the same exact sum. -/
theorem a104_0_3_orbit :
    groupNumerator (Flag7Catalog.representative 104) 3 =
      groupNumerator (Flag7Catalog.representative 104) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 104) a104_0_3
    (automorphism_of_check _ _ a104_0_3_check.1) 0
  rw [a104_0_3_check.2] at h
  exact h.symm

def a104_1_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 2)]

theorem a104_1_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 104).edge
      (Flag7Catalog.representative 104).edge a104_1_2 = true ∧ a104_1_2 1 = 2 := by
  decide +kernel

/-- The first-position groups 1 and 2 have the same exact sum. -/
theorem a104_1_2_orbit :
    groupNumerator (Flag7Catalog.representative 104) 2 =
      groupNumerator (Flag7Catalog.representative 104) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 104) a104_1_2
    (automorphism_of_check _ _ a104_1_2_check.1) 1
  rw [a104_1_2_check.2] at h
  exact h.symm

def a104_5_6 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 3), (5, 6)]

theorem a104_5_6_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 104).edge
      (Flag7Catalog.representative 104).edge a104_5_6 = true ∧ a104_5_6 5 = 6 := by
  decide +kernel

/-- The first-position groups 5 and 6 have the same exact sum. -/
theorem a104_5_6_orbit :
    groupNumerator (Flag7Catalog.representative 104) 6 =
      groupNumerator (Flag7Catalog.representative 104) 5 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 104) a104_5_6
    (automorphism_of_check _ _ a104_5_6_check.1) 5
  rw [a104_5_6_check.2] at h
  exact h.symm

def a105_0_5 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 5), (1, 4), (2, 6)]

theorem a105_0_5_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 105).edge
      (Flag7Catalog.representative 105).edge a105_0_5 = true ∧ a105_0_5 0 = 5 := by
  decide +kernel

/-- The first-position groups 0 and 5 have the same exact sum. -/
theorem a105_0_5_orbit :
    groupNumerator (Flag7Catalog.representative 105) 5 =
      groupNumerator (Flag7Catalog.representative 105) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 105) a105_0_5
    (automorphism_of_check _ _ a105_0_5_check.1) 0
  rw [a105_0_5_check.2] at h
  exact h.symm

def a105_1_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 2)]

theorem a105_1_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 105).edge
      (Flag7Catalog.representative 105).edge a105_1_2 = true ∧ a105_1_2 1 = 2 := by
  decide +kernel

/-- The first-position groups 1 and 2 have the same exact sum. -/
theorem a105_1_2_orbit :
    groupNumerator (Flag7Catalog.representative 105) 2 =
      groupNumerator (Flag7Catalog.representative 105) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 105) a105_1_2
    (automorphism_of_check _ _ a105_1_2_check.1) 1
  rw [a105_1_2_check.2] at h
  exact h.symm

def a105_1_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 5), (1, 4), (2, 6)]

theorem a105_1_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 105).edge
      (Flag7Catalog.representative 105).edge a105_1_4 = true ∧ a105_1_4 1 = 4 := by
  decide +kernel

/-- The first-position groups 1 and 4 have the same exact sum. -/
theorem a105_1_4_orbit :
    groupNumerator (Flag7Catalog.representative 105) 4 =
      groupNumerator (Flag7Catalog.representative 105) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 105) a105_1_4
    (automorphism_of_check _ _ a105_1_4_check.1) 1
  rw [a105_1_4_check.2] at h
  exact h.symm

def a105_1_6 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 5), (1, 6), (2, 4), (4, 6)]

theorem a105_1_6_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 105).edge
      (Flag7Catalog.representative 105).edge a105_1_6 = true ∧ a105_1_6 1 = 6 := by
  decide +kernel

/-- The first-position groups 1 and 6 have the same exact sum. -/
theorem a105_1_6_orbit :
    groupNumerator (Flag7Catalog.representative 105) 6 =
      groupNumerator (Flag7Catalog.representative 105) 1 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 105) a105_1_6
    (automorphism_of_check _ _ a105_1_6_check.1) 1
  rw [a105_1_6_check.2] at h
  exact h.symm

def a106_0_1 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1), (4, 5)]

theorem a106_0_1_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 106).edge
      (Flag7Catalog.representative 106).edge a106_0_1 = true ∧ a106_0_1 0 = 1 := by
  decide +kernel

/-- The first-position groups 0 and 1 have the same exact sum. -/
theorem a106_0_1_orbit :
    groupNumerator (Flag7Catalog.representative 106) 1 =
      groupNumerator (Flag7Catalog.representative 106) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 106) a106_0_1
    (automorphism_of_check _ _ a106_0_1_check.1) 0
  rw [a106_0_1_check.2] at h
  exact h.symm

def a106_0_2 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 2), (1, 2), (3, 4), (4, 5)]

theorem a106_0_2_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 106).edge
      (Flag7Catalog.representative 106).edge a106_0_2 = true ∧ a106_0_2 0 = 2 := by
  decide +kernel

/-- The first-position groups 0 and 2 have the same exact sum. -/
theorem a106_0_2_orbit :
    groupNumerator (Flag7Catalog.representative 106) 2 =
      groupNumerator (Flag7Catalog.representative 106) 0 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 106) a106_0_2
    (automorphism_of_check _ _ a106_0_2_check.1) 0
  rw [a106_0_2_check.2] at h
  exact h.symm

def a106_3_4 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(1, 2), (3, 4)]

theorem a106_3_4_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 106).edge
      (Flag7Catalog.representative 106).edge a106_3_4 = true ∧ a106_3_4 3 = 4 := by
  decide +kernel

/-- The first-position groups 3 and 4 have the same exact sum. -/
theorem a106_3_4_orbit :
    groupNumerator (Flag7Catalog.representative 106) 4 =
      groupNumerator (Flag7Catalog.representative 106) 3 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 106) a106_3_4
    (automorphism_of_check _ _ a106_3_4_check.1) 3
  rw [a106_3_4_check.2] at h
  exact h.symm

def a106_3_5 : Equiv.Perm (Fin 7) := Flag7Catalog.swapPerm 6 [(0, 1), (1, 2), (3, 5), (4, 5)]

theorem a106_3_5_check :
    Flag7Catalog.isoCheck (Flag7Catalog.representative 106).edge
      (Flag7Catalog.representative 106).edge a106_3_5 = true ∧ a106_3_5 3 = 5 := by
  decide +kernel

/-- The first-position groups 3 and 5 have the same exact sum. -/
theorem a106_3_5_orbit :
    groupNumerator (Flag7Catalog.representative 106) 5 =
      groupNumerator (Flag7Catalog.representative 106) 3 := by
  have h := groupNumerator_automorphism (Flag7Catalog.representative 106) a106_3_5
    (automorphism_of_check _ _ a106_3_5_check.1) 3
  rw [a106_3_5_check.2] at h
  exact h.symm

end FiniteFlagAlgebra.Flag7Autos
