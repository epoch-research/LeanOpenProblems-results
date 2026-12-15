import Submission.Flag7EffectiveCore
import Submission.Flag7Effective.Block11

set_option Elab.async false

/-!
# Checked expanded matrix for certificate block 12

The tables are proposed integer products; the theorems below check every
entry in the Lean kernel and connect the result to the original rational SOS
matrix. Splitting by rows limits memory use.
-/
namespace FiniteFlagAlgebra.Flag7Effective.Block12
open Finset Matrix FiniteFlagAlgebra.Flag7PSD FiniteFlagAlgebra.Flag7Data
open scoped BigOperators Matrix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def basisInt : Matrix (Fin 14) (Fin 10) ℤ :=
  !![0, -1, 0, 0, 1, 1, 1, 1, -1, -1;
  -1, 1, -1, -1, 0, 0, 0, 0, -1, -1;
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 1, 0, 0, -2, -2, -2, -2, 1, 2;
  0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 1, 1, 1, 1, -1, -2;
  0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

def intermediate : Matrix (Fin 14) (Fin 10) ℤ :=
  !![311054, -14864717, -3675377, -3687750, 272749, -3726057, 296958, -3701834, -8742608, 606601;
  -178646022707, -25865352569, 205150096985, -204515406755, -13459981656, -39327951129, -13062246351, -38930248023, -26525476396, -52389921557;
  231178911387, -25095571794, -203745501641, 206037503883, -13727991082, -38826408101, -13681446015, -38779878258, -27412874606, -52507588110;
  52507824292, -50972881501, 1421925064, 1539535548, -27191287950, -78160029659, -26746900561, -77715689730, -53932794921, -104899553723;
  -25095571794, 102023795037, 76127817172, 76897617182, -25046084578, 76947293071, -25963249048, 76030255921, -51021184102, 50980469148;
  -203745501641, 76127817172, 281310047326, -127623473938, -38508863176, 37608378784, -39028031226, 37089305853, -77542391482, -1420960078;
  206037503883, 76897617182, -127623473938, 282967366205, -38776839539, 38109974139, -39647251586, 37239674205, -78429777230, -1538594983;
  27412327370, 51028461172, 77545101873, 78432524415, -52236575674, -1219543662, -52709122527, -1692010580, -104947798083, -53938586754;
  -13727991082, -25046084578, -38508863176, -38776839539, 233301478591, 208209317450, -181039183928, -206089833067, 52236827030, 27190763845;
  -38826408101, 76947293071, 37608378784, 38109974139, 208209317450, 285188803502, -207006270485, -130064984075, 1220188702, 78163110676;
  -13681446015, -25963249048, -39028031226, -39647251586, -181039183928, -207006270485, 233773453457, 207764774996, 52709555693, 26746170437;
  -38779878258, 76030255921, 37089305853, 37239674205, -206089833067, -130064984075, 207764774996, 283827998377, 1692837477, 77718564667;
  -27412874606, -51021184102, -77542391482, -78429777230, 52236827030, 1220188702, 52709555693, 1692837477, 104971464239, 53917871373;
  -52507588110, 50980469148, -1420960078, -1538594983, 27190763845, 78163110676, 26746170437, 77718564667, 53917871373, 104919662503]

def expanded : Matrix (Fin 14) (Fin 14) ℤ :=
  !![16142540, 323363, 311054, -8677755, -14864717, -3675377, -3687750, 671222, 272749, -3726057, 296958, -3701834, -8742608, 606601;
  323363, 231061377861, -178646022707, 52390182239, -25865352569, 205150096985, -204515406755, 26524892351, -13459981656, -39327951129, -13062246351, -38930248023, -26525476396, -52389921557;
  311054, -178646022707, 231178911387, 52507824292, -25095571794, -203745501641, 206037503883, 27412327370, -13727991082, -38826408101, -13681446015, -38779878258, -27412874606, -52507588110;
  -8677755, 52390182239, 52507824292, 104923031932, -50972881501, 1421925064, 1539535548, 53917994467, -27191287950, -78160029659, -26746900561, -77715689730, -53932794921, -104899553723;
  -14864717, -25865352569, -25095571794, -50972881501, 102023795037, 76127817172, 76897617182, 51028461172, -25046084578, 76947293071, -25963249048, 76030255921, -51021184102, 50980469148;
  -3675377, 205150096985, -203745501641, 1421925064, 76127817172, 281310047326, -127623473938, 77545101873, -38508863176, 37608378784, -39028031226, 37089305853, -77542391482, -1420960078;
  -3687750, -204515406755, 206037503883, 1539535548, 76897617182, -127623473938, 282967366205, 78432524415, -38776839539, 38109974139, -39647251586, 37239674205, -78429777230, -1538594983;
  671222, 26524892351, 27412327370, 53917994467, 51028461172, 77545101873, 78432524415, 104967719148, -52236575674, -1219543662, -52709122527, -1692010580, -104947798083, -53938586754;
  272749, -13459981656, -13727991082, -27191287950, -25046084578, -38508863176, -38776839539, -52236575674, 233301478591, 208209317450, -181039183928, -206089833067, 52236827030, 27190763845;
  -3726057, -39327951129, -38826408101, -78160029659, 76947293071, 37608378784, 38109974139, -1219543662, 208209317450, 285188803502, -207006270485, -130064984075, 1220188702, 78163110676;
  296958, -13062246351, -13681446015, -26746900561, -25963249048, -39028031226, -39647251586, -52709122527, -181039183928, -207006270485, 233773453457, 207764774996, 52709555693, 26746170437;
  -3701834, -38930248023, -38779878258, -77715689730, 76030255921, 37089305853, 37239674205, -1692010580, -206089833067, -130064984075, 207764774996, 283827998377, 1692837477, 77718564667;
  -8742608, -26525476396, -27412874606, -53932794921, -51021184102, -77542391482, -78429777230, -104947798083, 52236827030, 1220188702, 52709555693, 1692837477, 104971464239, 53917871373;
  606601, -52389921557, -52507588110, -104899553723, 50980469148, -1420960078, -1538594983, -53938586754, 27190763845, 78163110676, 26746170437, 77718564667, 53917871373, 104919662503]

theorem basisRow00 : ∀ j : Fin 10,
    Flag7Data.Block12.basis 0 j = ((basisInt 0 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow01 : ∀ j : Fin 10,
    Flag7Data.Block12.basis 1 j = ((basisInt 1 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow02 : ∀ j : Fin 10,
    Flag7Data.Block12.basis 2 j = ((basisInt 2 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow03 : ∀ j : Fin 10,
    Flag7Data.Block12.basis 3 j = ((basisInt 3 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow04 : ∀ j : Fin 10,
    Flag7Data.Block12.basis 4 j = ((basisInt 4 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow05 : ∀ j : Fin 10,
    Flag7Data.Block12.basis 5 j = ((basisInt 5 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow06 : ∀ j : Fin 10,
    Flag7Data.Block12.basis 6 j = ((basisInt 6 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow07 : ∀ j : Fin 10,
    Flag7Data.Block12.basis 7 j = ((basisInt 7 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow08 : ∀ j : Fin 10,
    Flag7Data.Block12.basis 8 j = ((basisInt 8 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow09 : ∀ j : Fin 10,
    Flag7Data.Block12.basis 9 j = ((basisInt 9 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow10 : ∀ j : Fin 10,
    Flag7Data.Block12.basis 10 j = ((basisInt 10 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow11 : ∀ j : Fin 10,
    Flag7Data.Block12.basis 11 j = ((basisInt 11 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow12 : ∀ j : Fin 10,
    Flag7Data.Block12.basis 12 j = ((basisInt 12 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow13 : ∀ j : Fin 10,
    Flag7Data.Block12.basis 13 j = ((basisInt 13 j : ℤ) : ℚ) := by decide +kernel

theorem basis_equal : Flag7Data.Block12.basis = basisInt.map (fun z : ℤ => (z : ℚ)) := by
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

theorem productRow00 : ∀ j : Fin 10,
    (basisInt * Flag7Data.Block12.numerator) 0 j = intermediate 0 j := by decide +kernel
theorem productRow01 : ∀ j : Fin 10,
    (basisInt * Flag7Data.Block12.numerator) 1 j = intermediate 1 j := by decide +kernel
theorem productRow02 : ∀ j : Fin 10,
    (basisInt * Flag7Data.Block12.numerator) 2 j = intermediate 2 j := by decide +kernel
theorem productRow03 : ∀ j : Fin 10,
    (basisInt * Flag7Data.Block12.numerator) 3 j = intermediate 3 j := by decide +kernel
theorem productRow04 : ∀ j : Fin 10,
    (basisInt * Flag7Data.Block12.numerator) 4 j = intermediate 4 j := by decide +kernel
theorem productRow05 : ∀ j : Fin 10,
    (basisInt * Flag7Data.Block12.numerator) 5 j = intermediate 5 j := by decide +kernel
theorem productRow06 : ∀ j : Fin 10,
    (basisInt * Flag7Data.Block12.numerator) 6 j = intermediate 6 j := by decide +kernel
theorem productRow07 : ∀ j : Fin 10,
    (basisInt * Flag7Data.Block12.numerator) 7 j = intermediate 7 j := by decide +kernel
theorem productRow08 : ∀ j : Fin 10,
    (basisInt * Flag7Data.Block12.numerator) 8 j = intermediate 8 j := by decide +kernel
theorem productRow09 : ∀ j : Fin 10,
    (basisInt * Flag7Data.Block12.numerator) 9 j = intermediate 9 j := by decide +kernel
theorem productRow10 : ∀ j : Fin 10,
    (basisInt * Flag7Data.Block12.numerator) 10 j = intermediate 10 j := by decide +kernel
theorem productRow11 : ∀ j : Fin 10,
    (basisInt * Flag7Data.Block12.numerator) 11 j = intermediate 11 j := by decide +kernel
theorem productRow12 : ∀ j : Fin 10,
    (basisInt * Flag7Data.Block12.numerator) 12 j = intermediate 12 j := by decide +kernel
theorem productRow13 : ∀ j : Fin 10,
    (basisInt * Flag7Data.Block12.numerator) 13 j = intermediate 13 j := by decide +kernel

theorem intermediate_equal : basisInt * Flag7Data.Block12.numerator = intermediate := by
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
theorem matrix_equal : Flag7Data.Block12.matrix =
    fun i j => ((expanded i j : ℤ) : ℚ) / Flag7Data.Block12.denominator := by
  apply expanded_matrix basisInt Flag7Data.Block12.numerator expanded Flag7Data.Block12.basis
    Flag7Data.Block12.denominator basis_equal
  rw [intermediate_equal, expansion_equal]

end FiniteFlagAlgebra.Flag7Effective.Block12
