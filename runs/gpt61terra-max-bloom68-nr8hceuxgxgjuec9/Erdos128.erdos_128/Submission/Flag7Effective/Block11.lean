import Submission.Flag7EffectiveCore
import Submission.Flag7Effective.Block10

set_option Elab.async false

/-!
# Checked expanded matrix for certificate block 11

The tables are proposed integer products; the theorems below check every
entry in the Lean kernel and connect the result to the original rational SOS
matrix. Splitting by rows limits memory use.
-/
namespace FiniteFlagAlgebra.Flag7Effective.Block11
open Finset Matrix FiniteFlagAlgebra.Flag7PSD FiniteFlagAlgebra.Flag7Data
open scoped BigOperators Matrix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def basisInt : Matrix (Fin 14) (Fin 11) ℤ :=
  !![0, 0, 0, -1, 1, -1, 0, 0, 1, 0, 1;
  0, 0, 0, 0, -1, 0, 0, 0, -1, -1, -1;
  0, -1, 0, 0, 1, 0, -1, -1, 2, 0, 1;
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

def intermediate : Matrix (Fin 14) (Fin 11) ℤ :=
  !![-531406, 2860032, -619755, -8948679, 3835942, -12464481, 1103059, 1014669, 758660, -2255151, 2572942;
  127491715970, -83611932260, 128399560658, -168140217474, 43868760309, 34658509349, -49868500338, -48960778509, -133474303994, -78549752283, -43881076833;
  172066442369, -103882012472, -188387752557, 152711891013, 68195412106, -80349106234, 176224176711, -184231946468, 72364575704, 12153980182, -68194254587;
  299589516243, -187480023792, -59986875541, -15422291231, 112069644727, -45689100603, 126364332525, -233174538149, -61111863807, -66379792730, -112069704160;
  -187480023792, 255893326562, 172247413863, 151984499277, 68376159211, -78443998617, -182327606880, 177401774719, 73542121237, 10068571568, -68374919756;
  -59986875541, 172247413863, 300678350830, -16149675716, 112250462681, -43784087048, -232177962114, 128449513266, -59934405023, -68465178139, -112250440177;
  -15422291231, 151984499277, -16149675716, 304734457536, 136574311837, -158818442836, -6082260638, -6809629336, 145897434295, 22233151453, -136564680111;
  112069644727, 68376159211, 112250462681, 136574311837, 180476110258, -124140669874, -55949527819, -55768816933, 12415748660, -56306238214, -180454381013;
  -45689100603, -78443998617, -43784087048, -158818442836, -124140669874, 254978655760, 174587788270, 176493181938, 96140116914, -130806257792, 124148301403;
  126364332525, -182327606880, -232177962114, -6082260638, -55949527819, 174587788270, 350850119033, -7734757319, 168505300854, -118638130353, 55950857656;
  -233174538149, 177401774719, 128449513266, -6809629336, -55768816933, 176493181938, -7734757319, 353932651770, 169683155431, -120723788762, 55770228773;
  -61111863807, 73542121237, -59934405023, 145897434295, 12415748660, 96140116914, 168505300854, 169683155431, 242056843357, -108564005875, -12434282148;
  -66379792730, 10068571568, -68465178139, 22233151453, -56306238214, -130806257792, -118638130353, -120723788762, -108564005875, 187125113773, 56294882599;
  -112069704160, -68374919756, -112250440177, -136564680111, -180454381013, 124148301403, 55950857656, 55770228773, -12434282148, 56294882599, 180474857395]

def expanded : Matrix (Fin 14) (Fin 14) ℤ :=
  !![28580704, -4912393, 2948444, -531406, 2860032, -619755, -8948679, 3835942, -12464481, 1103059, 1014669, 758660, -2255151, 2572942;
  -4912393, 212036372801, -84519713405, 127491715970, -83611932260, 128399560658, -168140217474, 43868760309, 34658509349, -49868500338, -48960778509, -133474303994, -78549752283, -43881076833;
  2948444, -84519713405, 256620091156, 172066442369, -103882012472, -188387752557, 152711891013, 68195412106, -80349106234, 176224176711, -184231946468, 72364575704, 12153980182, -68194254587;
  -531406, 127491715970, 172066442369, 299589516243, -187480023792, -59986875541, -15422291231, 112069644727, -45689100603, 126364332525, -233174538149, -61111863807, -66379792730, -112069704160;
  2860032, -83611932260, -103882012472, -187480023792, 255893326562, 172247413863, 151984499277, 68376159211, -78443998617, -182327606880, 177401774719, 73542121237, 10068571568, -68374919756;
  -619755, 128399560658, -188387752557, -59986875541, 172247413863, 300678350830, -16149675716, 112250462681, -43784087048, -232177962114, 128449513266, -59934405023, -68465178139, -112250440177;
  -8948679, -168140217474, 152711891013, -15422291231, 151984499277, -16149675716, 304734457536, 136574311837, -158818442836, -6082260638, -6809629336, 145897434295, 22233151453, -136564680111;
  3835942, 43868760309, 68195412106, 112069644727, 68376159211, 112250462681, 136574311837, 180476110258, -124140669874, -55949527819, -55768816933, 12415748660, -56306238214, -180454381013;
  -12464481, 34658509349, -80349106234, -45689100603, -78443998617, -43784087048, -158818442836, -124140669874, 254978655760, 174587788270, 176493181938, 96140116914, -130806257792, 124148301403;
  1103059, -49868500338, 176224176711, 126364332525, -182327606880, -232177962114, -6082260638, -55949527819, 174587788270, 350850119033, -7734757319, 168505300854, -118638130353, 55950857656;
  1014669, -48960778509, -184231946468, -233174538149, 177401774719, 128449513266, -6809629336, -55768816933, 176493181938, -7734757319, 353932651770, 169683155431, -120723788762, 55770228773;
  758660, -133474303994, 72364575704, -61111863807, 73542121237, -59934405023, 145897434295, 12415748660, 96140116914, 168505300854, 169683155431, 242056843357, -108564005875, -12434282148;
  -2255151, -78549752283, 12153980182, -66379792730, 10068571568, -68465178139, 22233151453, -56306238214, -130806257792, -118638130353, -120723788762, -108564005875, 187125113773, 56294882599;
  2572942, -43881076833, -68194254587, -112069704160, -68374919756, -112250440177, -136564680111, -180454381013, 124148301403, 55950857656, 55770228773, -12434282148, 56294882599, 180474857395]

theorem basisRow00 : ∀ j : Fin 11,
    Flag7Data.Block11.basis 0 j = ((basisInt 0 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow01 : ∀ j : Fin 11,
    Flag7Data.Block11.basis 1 j = ((basisInt 1 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow02 : ∀ j : Fin 11,
    Flag7Data.Block11.basis 2 j = ((basisInt 2 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow03 : ∀ j : Fin 11,
    Flag7Data.Block11.basis 3 j = ((basisInt 3 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow04 : ∀ j : Fin 11,
    Flag7Data.Block11.basis 4 j = ((basisInt 4 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow05 : ∀ j : Fin 11,
    Flag7Data.Block11.basis 5 j = ((basisInt 5 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow06 : ∀ j : Fin 11,
    Flag7Data.Block11.basis 6 j = ((basisInt 6 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow07 : ∀ j : Fin 11,
    Flag7Data.Block11.basis 7 j = ((basisInt 7 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow08 : ∀ j : Fin 11,
    Flag7Data.Block11.basis 8 j = ((basisInt 8 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow09 : ∀ j : Fin 11,
    Flag7Data.Block11.basis 9 j = ((basisInt 9 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow10 : ∀ j : Fin 11,
    Flag7Data.Block11.basis 10 j = ((basisInt 10 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow11 : ∀ j : Fin 11,
    Flag7Data.Block11.basis 11 j = ((basisInt 11 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow12 : ∀ j : Fin 11,
    Flag7Data.Block11.basis 12 j = ((basisInt 12 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow13 : ∀ j : Fin 11,
    Flag7Data.Block11.basis 13 j = ((basisInt 13 j : ℤ) : ℚ) := by decide +kernel

theorem basis_equal : Flag7Data.Block11.basis = basisInt.map (fun z : ℤ => (z : ℚ)) := by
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
  · exact basisRow11 j
  · exact basisRow12 j
  · exact basisRow13 j

theorem productRow00 : ∀ j : Fin 11,
    (basisInt * Flag7Data.Block11.numerator) 0 j = intermediate 0 j := by decide +kernel
theorem productRow01 : ∀ j : Fin 11,
    (basisInt * Flag7Data.Block11.numerator) 1 j = intermediate 1 j := by decide +kernel
theorem productRow02 : ∀ j : Fin 11,
    (basisInt * Flag7Data.Block11.numerator) 2 j = intermediate 2 j := by decide +kernel
theorem productRow03 : ∀ j : Fin 11,
    (basisInt * Flag7Data.Block11.numerator) 3 j = intermediate 3 j := by decide +kernel
theorem productRow04 : ∀ j : Fin 11,
    (basisInt * Flag7Data.Block11.numerator) 4 j = intermediate 4 j := by decide +kernel
theorem productRow05 : ∀ j : Fin 11,
    (basisInt * Flag7Data.Block11.numerator) 5 j = intermediate 5 j := by decide +kernel
theorem productRow06 : ∀ j : Fin 11,
    (basisInt * Flag7Data.Block11.numerator) 6 j = intermediate 6 j := by decide +kernel
theorem productRow07 : ∀ j : Fin 11,
    (basisInt * Flag7Data.Block11.numerator) 7 j = intermediate 7 j := by decide +kernel
theorem productRow08 : ∀ j : Fin 11,
    (basisInt * Flag7Data.Block11.numerator) 8 j = intermediate 8 j := by decide +kernel
theorem productRow09 : ∀ j : Fin 11,
    (basisInt * Flag7Data.Block11.numerator) 9 j = intermediate 9 j := by decide +kernel
theorem productRow10 : ∀ j : Fin 11,
    (basisInt * Flag7Data.Block11.numerator) 10 j = intermediate 10 j := by decide +kernel
theorem productRow11 : ∀ j : Fin 11,
    (basisInt * Flag7Data.Block11.numerator) 11 j = intermediate 11 j := by decide +kernel
theorem productRow12 : ∀ j : Fin 11,
    (basisInt * Flag7Data.Block11.numerator) 12 j = intermediate 12 j := by decide +kernel
theorem productRow13 : ∀ j : Fin 11,
    (basisInt * Flag7Data.Block11.numerator) 13 j = intermediate 13 j := by decide +kernel

theorem intermediate_equal : basisInt * Flag7Data.Block11.numerator = intermediate := by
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
  · exact productRow11 j
  · exact productRow12 j
  · exact productRow13 j

theorem expansionRow00 : ∀ j : Fin 14,
    (intermediate * basisIntᵀ) 0 j = expanded 0 j := by decide +kernel
theorem expansionRow01 : ∀ j : Fin 14,
    (intermediate * basisIntᵀ) 1 j = expanded 1 j := by decide +kernel
theorem expansionRow02 : ∀ j : Fin 14,
    (intermediate * basisIntᵀ) 2 j = expanded 2 j := by decide +kernel
theorem expansionRow03 : ∀ j : Fin 14,
    (intermediate * basisIntᵀ) 3 j = expanded 3 j := by decide +kernel
theorem expansionRow04 : ∀ j : Fin 14,
    (intermediate * basisIntᵀ) 4 j = expanded 4 j := by decide +kernel
theorem expansionRow05 : ∀ j : Fin 14,
    (intermediate * basisIntᵀ) 5 j = expanded 5 j := by decide +kernel
theorem expansionRow06 : ∀ j : Fin 14,
    (intermediate * basisIntᵀ) 6 j = expanded 6 j := by decide +kernel
theorem expansionRow07 : ∀ j : Fin 14,
    (intermediate * basisIntᵀ) 7 j = expanded 7 j := by decide +kernel
theorem expansionRow08 : ∀ j : Fin 14,
    (intermediate * basisIntᵀ) 8 j = expanded 8 j := by decide +kernel
theorem expansionRow09 : ∀ j : Fin 14,
    (intermediate * basisIntᵀ) 9 j = expanded 9 j := by decide +kernel
theorem expansionRow10 : ∀ j : Fin 14,
    (intermediate * basisIntᵀ) 10 j = expanded 10 j := by decide +kernel
theorem expansionRow11 : ∀ j : Fin 14,
    (intermediate * basisIntᵀ) 11 j = expanded 11 j := by decide +kernel
theorem expansionRow12 : ∀ j : Fin 14,
    (intermediate * basisIntᵀ) 12 j = expanded 12 j := by decide +kernel
theorem expansionRow13 : ∀ j : Fin 14,
    (intermediate * basisIntᵀ) 13 j = expanded 13 j := by decide +kernel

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
  · exact expansionRow11 j
  · exact expansionRow12 j
  · exact expansionRow13 j

/-- Exact equality to the original certificate matrix, not a numerical fit. -/
theorem matrix_equal : Flag7Data.Block11.matrix =
    fun i j => ((expanded i j : ℤ) : ℚ) / Flag7Data.Block11.denominator := by
  apply expanded_matrix basisInt Flag7Data.Block11.numerator expanded Flag7Data.Block11.basis
    Flag7Data.Block11.denominator basis_equal
  rw [intermediate_equal, expansion_equal]

end FiniteFlagAlgebra.Flag7Effective.Block11
