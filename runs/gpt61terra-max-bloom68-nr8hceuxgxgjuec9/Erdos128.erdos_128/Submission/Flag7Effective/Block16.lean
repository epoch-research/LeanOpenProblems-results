import Submission.Flag7EffectiveCore
import Submission.Flag7Effective.Block15

set_option Elab.async false

/-!
# Checked expanded matrix for certificate block 16

The tables are proposed integer products; the theorems below check every
entry in the Lean kernel and connect the result to the original rational SOS
matrix. Splitting by rows limits memory use.
-/
namespace FiniteFlagAlgebra.Flag7Effective.Block16
open Finset Matrix FiniteFlagAlgebra.Flag7PSD FiniteFlagAlgebra.Flag7Data
open scoped BigOperators Matrix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def basisInt : Matrix (Fin 11) (Fin 9) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0;
  0, -1, -1, 0, -1, 0, -1, 0, 0;
  0, 1, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, -1, 0, -1, 0, -1, -1;
  0, 0, 1, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 1, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 1, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 1, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 1, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 1, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 1]

def intermediate : Matrix (Fin 11) (Fin 9) ℤ :=
  !![39023100, 0, 0, 0, 0, 0, 0, 0, 0;
  0, -194649604297, 6396894122, -188235396185, 6805876179, 13218117973, -194322157928, 181421794728, -187498826534;
  0, 375738390774, -194116698265, 181596733342, 6305075615, -187794250455, 6722836173, -187909429210, 13043120374;
  0, 181063825949, -187702465420, -6646622845, 13126308776, -174581933938, -187581979323, -6495707898, -174461503949;
  0, -194116698265, 375595873829, 181454147351, -194705810992, 180864992751, 6829741306, 13241932256, -187858606938;
  0, 181596733342, 181454147351, 363078564198, -188383407408, -6937296174, 13567922900, -174673334760, -174821310419;
  0, 6305075615, -194705810992, -188383407408, 376246971627, 181516075686, -194652112429, -187828769994, 181569792940;
  0, -187794250455, 180864992751, -6937296174, 181516075686, 362408584288, -187804935955, -174592552129, -6296802047;
  0, 6722836173, 6829741306, 13567922900, -194652112429, -187804935955, 375421692878, 181074472220, 180744520158;
  0, -187909429210, 13241932256, -174673334760, -187828769994, -174592552129, 181074472220, 362523835836, -6762241049;
  0, 13043120374, -187858606938, -174821310419, 181569792940, -6296802047, 180744520158, -6762241049, 362341857464]

def expanded : Matrix (Fin 11) (Fin 11) ℤ :=
  !![39023100, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 375768991924, -194649604297, 181094310018, 6396894122, -188235396185, 6805876179, 13218117973, -194322157928, 181421794728, -187498826534;
  0, -194649604297, 375738390774, 181063825949, -194116698265, 181596733342, 6305075615, -187794250455, 6722836173, -187909429210, 13043120374;
  0, 181094310018, 181063825949, 362185768630, -187702465420, -6646622845, 13126308776, -174581933938, -187581979323, -6495707898, -174461503949;
  0, 6396894122, -194116698265, -187702465420, 375595873829, 181454147351, -194705810992, 180864992751, 6829741306, 13241932256, -187858606938;
  0, -188235396185, 181596733342, -6646622845, 181454147351, 363078564198, -188383407408, -6937296174, 13567922900, -174673334760, -174821310419;
  0, 6805876179, 6305075615, 13126308776, -194705810992, -188383407408, 376246971627, 181516075686, -194652112429, -187828769994, 181569792940;
  0, 13218117973, -187794250455, -174581933938, 180864992751, -6937296174, 181516075686, 362408584288, -187804935955, -174592552129, -6296802047;
  0, -194322157928, 6722836173, -187581979323, 6829741306, 13567922900, -194652112429, -187804935955, 375421692878, 181074472220, 180744520158;
  0, 181421794728, -187909429210, -6495707898, 13241932256, -174673334760, -187828769994, -174592552129, 181074472220, 362523835836, -6762241049;
  0, -187498826534, 13043120374, -174461503949, -187858606938, -174821310419, 181569792940, -6296802047, 180744520158, -6762241049, 362341857464]

theorem basisRow00 : ∀ j : Fin 9,
    Flag7Data.Block16.basis 0 j = ((basisInt 0 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow01 : ∀ j : Fin 9,
    Flag7Data.Block16.basis 1 j = ((basisInt 1 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow02 : ∀ j : Fin 9,
    Flag7Data.Block16.basis 2 j = ((basisInt 2 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow03 : ∀ j : Fin 9,
    Flag7Data.Block16.basis 3 j = ((basisInt 3 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow04 : ∀ j : Fin 9,
    Flag7Data.Block16.basis 4 j = ((basisInt 4 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow05 : ∀ j : Fin 9,
    Flag7Data.Block16.basis 5 j = ((basisInt 5 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow06 : ∀ j : Fin 9,
    Flag7Data.Block16.basis 6 j = ((basisInt 6 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow07 : ∀ j : Fin 9,
    Flag7Data.Block16.basis 7 j = ((basisInt 7 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow08 : ∀ j : Fin 9,
    Flag7Data.Block16.basis 8 j = ((basisInt 8 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow09 : ∀ j : Fin 9,
    Flag7Data.Block16.basis 9 j = ((basisInt 9 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow10 : ∀ j : Fin 9,
    Flag7Data.Block16.basis 10 j = ((basisInt 10 j : ℤ) : ℚ) := by decide +kernel

theorem basis_equal : Flag7Data.Block16.basis = basisInt.map (fun z : ℤ => (z : ℚ)) := by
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

theorem productRow00 : ∀ j : Fin 9,
    (basisInt * Flag7Data.Block16.numerator) 0 j = intermediate 0 j := by decide +kernel
theorem productRow01 : ∀ j : Fin 9,
    (basisInt * Flag7Data.Block16.numerator) 1 j = intermediate 1 j := by decide +kernel
theorem productRow02 : ∀ j : Fin 9,
    (basisInt * Flag7Data.Block16.numerator) 2 j = intermediate 2 j := by decide +kernel
theorem productRow03 : ∀ j : Fin 9,
    (basisInt * Flag7Data.Block16.numerator) 3 j = intermediate 3 j := by decide +kernel
theorem productRow04 : ∀ j : Fin 9,
    (basisInt * Flag7Data.Block16.numerator) 4 j = intermediate 4 j := by decide +kernel
theorem productRow05 : ∀ j : Fin 9,
    (basisInt * Flag7Data.Block16.numerator) 5 j = intermediate 5 j := by decide +kernel
theorem productRow06 : ∀ j : Fin 9,
    (basisInt * Flag7Data.Block16.numerator) 6 j = intermediate 6 j := by decide +kernel
theorem productRow07 : ∀ j : Fin 9,
    (basisInt * Flag7Data.Block16.numerator) 7 j = intermediate 7 j := by decide +kernel
theorem productRow08 : ∀ j : Fin 9,
    (basisInt * Flag7Data.Block16.numerator) 8 j = intermediate 8 j := by decide +kernel
theorem productRow09 : ∀ j : Fin 9,
    (basisInt * Flag7Data.Block16.numerator) 9 j = intermediate 9 j := by decide +kernel
theorem productRow10 : ∀ j : Fin 9,
    (basisInt * Flag7Data.Block16.numerator) 10 j = intermediate 10 j := by decide +kernel

theorem intermediate_equal : basisInt * Flag7Data.Block16.numerator = intermediate := by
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
theorem matrix_equal : Flag7Data.Block16.matrix =
    fun i j => ((expanded i j : ℤ) : ℚ) / Flag7Data.Block16.denominator := by
  apply expanded_matrix basisInt Flag7Data.Block16.numerator expanded Flag7Data.Block16.basis
    Flag7Data.Block16.denominator basis_equal
  rw [intermediate_equal, expansion_equal]

end FiniteFlagAlgebra.Flag7Effective.Block16
