import Submission.Flag7EffectiveCore
import Submission.Flag7Effective.Block13

set_option Elab.async false

/-!
# Checked expanded matrix for certificate block 14

The tables are proposed integer products; the theorems below check every
entry in the Lean kernel and connect the result to the original rational SOS
matrix. Splitting by rows limits memory use.
-/
namespace FiniteFlagAlgebra.Flag7Effective.Block14
open Finset Matrix FiniteFlagAlgebra.Flag7PSD FiniteFlagAlgebra.Flag7Data
open scoped BigOperators Matrix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def basisInt : Matrix (Fin 11) (Fin 4) ℤ :=
  !![0, 0, 0, 0;
  0, -1, 0, -1;
  -1, 0, 0, -1;
  -1, -1, 0, -2;
  1, 1, 0, 1;
  1, 0, 0, 0;
  0, 1, 0, 0;
  0, 0, 0, -1;
  0, 0, -1, 1;
  0, 0, 1, 0;
  0, 0, 0, 1]

def intermediate : Matrix (Fin 11) (Fin 4) ℤ :=
  !![0, 0, 0, 0;
  105663261161, -197076480235, -4657578286, -8323305306;
  -197069643164, 105654393412, -4650895829, -8314437557;
  -91406382003, -91422086823, -9308474115, -16637742863;
  110077079585, 110083916656, -5632033235, -10347392276;
  215740340746, -86992563579, -10289611521, -18670697582;
  -86992563579, 215738310068, -10282929064, -18661829833;
  18670697582, 18661829833, -14940507350, -26985135139;
  -8381086061, -8378900769, -273631913129, 12044627789;
  -10289611521, -10282929064, 288572420479, 14940507350;
  -18670697582, -18661829833, 14940507350, 26985135139]

def expanded : Matrix (Fin 11) (Fin 11) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 205399785541, -97339955855, 108059829686, -99736524380, 105663261161, -197076480235, 8323305306, -3665727020, -4657578286, -8323305306;
  0, -97339955855, 205384080721, 108044124866, -99729687309, -197069643164, 105654393412, 8314437557, -3663541728, -4650895829, -8314437557;
  0, 108059829686, 108044124866, 216103954552, -199466211689, -91406382003, -91422086823, 16637742863, -7329268748, -9308474115, -16637742863;
  0, -99736524380, -99729687309, -199466211689, 209813603965, 110077079585, 110083916656, 10347392276, -4715359041, -5632033235, -10347392276;
  0, 105663261161, -197069643164, -91406382003, 110077079585, 215740340746, -86992563579, 18670697582, -8381086061, -10289611521, -18670697582;
  0, -197076480235, 105654393412, -91422086823, 110083916656, -86992563579, 215738310068, 18661829833, -8378900769, -10282929064, -18661829833;
  0, 8323305306, 8314437557, 16637742863, 10347392276, 18670697582, 18661829833, 26985135139, -12044627789, -14940507350, -26985135139;
  0, -3665727020, -3663541728, -7329268748, -4715359041, -8381086061, -8378900769, -12044627789, 285676540918, -273631913129, 12044627789;
  0, -4657578286, -4650895829, -9308474115, -5632033235, -10289611521, -10282929064, -14940507350, -273631913129, 288572420479, 14940507350;
  0, -8323305306, -8314437557, -16637742863, -10347392276, -18670697582, -18661829833, -26985135139, 12044627789, 14940507350, 26985135139]

theorem basisRow00 : ∀ j : Fin 4,
    Flag7Data.Block14.basis 0 j = ((basisInt 0 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow01 : ∀ j : Fin 4,
    Flag7Data.Block14.basis 1 j = ((basisInt 1 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow02 : ∀ j : Fin 4,
    Flag7Data.Block14.basis 2 j = ((basisInt 2 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow03 : ∀ j : Fin 4,
    Flag7Data.Block14.basis 3 j = ((basisInt 3 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow04 : ∀ j : Fin 4,
    Flag7Data.Block14.basis 4 j = ((basisInt 4 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow05 : ∀ j : Fin 4,
    Flag7Data.Block14.basis 5 j = ((basisInt 5 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow06 : ∀ j : Fin 4,
    Flag7Data.Block14.basis 6 j = ((basisInt 6 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow07 : ∀ j : Fin 4,
    Flag7Data.Block14.basis 7 j = ((basisInt 7 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow08 : ∀ j : Fin 4,
    Flag7Data.Block14.basis 8 j = ((basisInt 8 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow09 : ∀ j : Fin 4,
    Flag7Data.Block14.basis 9 j = ((basisInt 9 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow10 : ∀ j : Fin 4,
    Flag7Data.Block14.basis 10 j = ((basisInt 10 j : ℤ) : ℚ) := by decide +kernel

theorem basis_equal : Flag7Data.Block14.basis = basisInt.map (fun z : ℤ => (z : ℚ)) := by
  ext i j
  fin_cases i
  · exact basisRow00 j
  · exact basisRow01 j
  · exact basisRow02 j
  · exact basisRow03 j
  · exact basisRow04 j
  · exact basisRow05 j
  · exact basisRow06 j
  · exact basisRow07 j
  · exact basisRow08 j
  · exact basisRow09 j
  · exact basisRow10 j

theorem productRow00 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block14.numerator) 0 j = intermediate 0 j := by decide +kernel
theorem productRow01 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block14.numerator) 1 j = intermediate 1 j := by decide +kernel
theorem productRow02 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block14.numerator) 2 j = intermediate 2 j := by decide +kernel
theorem productRow03 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block14.numerator) 3 j = intermediate 3 j := by decide +kernel
theorem productRow04 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block14.numerator) 4 j = intermediate 4 j := by decide +kernel
theorem productRow05 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block14.numerator) 5 j = intermediate 5 j := by decide +kernel
theorem productRow06 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block14.numerator) 6 j = intermediate 6 j := by decide +kernel
theorem productRow07 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block14.numerator) 7 j = intermediate 7 j := by decide +kernel
theorem productRow08 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block14.numerator) 8 j = intermediate 8 j := by decide +kernel
theorem productRow09 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block14.numerator) 9 j = intermediate 9 j := by decide +kernel
theorem productRow10 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block14.numerator) 10 j = intermediate 10 j := by decide +kernel

theorem intermediate_equal : basisInt * Flag7Data.Block14.numerator = intermediate := by
  ext i j
  fin_cases i
  · exact productRow00 j
  · exact productRow01 j
  · exact productRow02 j
  · exact productRow03 j
  · exact productRow04 j
  · exact productRow05 j
  · exact productRow06 j
  · exact productRow07 j
  · exact productRow08 j
  · exact productRow09 j
  · exact productRow10 j

theorem expansionRow00 : ∀ j : Fin 11,
    (intermediate * basisIntᵀ) 0 j = expanded 0 j := by decide +kernel
theorem expansionRow01 : ∀ j : Fin 11,
    (intermediate * basisIntᵀ) 1 j = expanded 1 j := by decide +kernel
theorem expansionRow02 : ∀ j : Fin 11,
    (intermediate * basisIntᵀ) 2 j = expanded 2 j := by decide +kernel
theorem expansionRow03 : ∀ j : Fin 11,
    (intermediate * basisIntᵀ) 3 j = expanded 3 j := by decide +kernel
theorem expansionRow04 : ∀ j : Fin 11,
    (intermediate * basisIntᵀ) 4 j = expanded 4 j := by decide +kernel
theorem expansionRow05 : ∀ j : Fin 11,
    (intermediate * basisIntᵀ) 5 j = expanded 5 j := by decide +kernel
theorem expansionRow06 : ∀ j : Fin 11,
    (intermediate * basisIntᵀ) 6 j = expanded 6 j := by decide +kernel
theorem expansionRow07 : ∀ j : Fin 11,
    (intermediate * basisIntᵀ) 7 j = expanded 7 j := by decide +kernel
theorem expansionRow08 : ∀ j : Fin 11,
    (intermediate * basisIntᵀ) 8 j = expanded 8 j := by decide +kernel
theorem expansionRow09 : ∀ j : Fin 11,
    (intermediate * basisIntᵀ) 9 j = expanded 9 j := by decide +kernel
theorem expansionRow10 : ∀ j : Fin 11,
    (intermediate * basisIntᵀ) 10 j = expanded 10 j := by decide +kernel

theorem expansion_equal : intermediate * basisIntᵀ = expanded := by
  ext i j
  fin_cases i
  · exact expansionRow00 j
  · exact expansionRow01 j
  · exact expansionRow02 j
  · exact expansionRow03 j
  · exact expansionRow04 j
  · exact expansionRow05 j
  · exact expansionRow06 j
  · exact expansionRow07 j
  · exact expansionRow08 j
  · exact expansionRow09 j
  · exact expansionRow10 j

/-- Exact equality to the original certificate matrix, not a numerical fit. -/
theorem matrix_equal : Flag7Data.Block14.matrix =
    fun i j => ((expanded i j : ℤ) : ℚ) / Flag7Data.Block14.denominator := by
  apply expanded_matrix basisInt Flag7Data.Block14.numerator expanded Flag7Data.Block14.basis
    Flag7Data.Block14.denominator basis_equal
  rw [intermediate_equal, expansion_equal]

end FiniteFlagAlgebra.Flag7Effective.Block14
