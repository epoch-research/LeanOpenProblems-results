import Submission.Flag7EffectiveCore
import Submission.Flag7Effective.Block14

set_option Elab.async false

/-!
# Checked expanded matrix for certificate block 15

The tables are proposed integer products; the theorems below check every
entry in the Lean kernel and connect the result to the original rational SOS
matrix. Splitting by rows limits memory use.
-/
namespace FiniteFlagAlgebra.Flag7Effective.Block15
open Finset Matrix FiniteFlagAlgebra.Flag7PSD FiniteFlagAlgebra.Flag7Data
open scoped BigOperators Matrix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def basisInt : Matrix (Fin 13) (Fin 12) ℤ :=
  !![-1, -1, -1, 0, -1, 0, -1, -1, -1, -1, -1, 0;
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

def intermediate : Matrix (Fin 13) (Fin 12) ℤ :=
  !![-90105147, 182257478, 119594065, 546776575, -4414260, 313612060, 76321598, -127962352, -12117536, -274089633, 79690862, -149757740;
  500948030899, -377576571889, 123182658212, -466496822120, -4678633288, 378767245087, 48214930360, -79021666457, -44079114282, 330209625628, -497109154036, -122957985087;
  -377576571889, 490408670435, 112971182500, 405412337829, 29184470637, -471005450452, -13535163304, -99366249718, -14140798677, -477547668348, 349419870886, -113831803223;
  123182658212, 112971182500, 236368228720, -60487507400, 24396918753, -92359435855, 34837433736, -178596677548, -58138522982, -147692774445, -147448041011, -236972489297;
  -466496822120, 405412337829, -60487507400, 2091206136078, -470894488886, -1823900302275, 583315438927, 167056404670, -108030686887, -991337217740, 940915765032, 58053567338;
  -4678633288, 29184470637, 24396918753, -470894488886, 607909085456, 602822666000, -464986544545, 117813062873, -142525417768, 437031600887, -604140128745, -24749049309;
  378767245087, -471005450452, -92359435855, -1823900302275, 602822666000, 2162135027086, -478772411565, 209836067434, -119739515626, 953863594293, -983726371376, 89302362215;
  48214930360, -13535163304, 34837433736, 583315438927, -464986544545, -478772411565, 602761302683, 102555480626, -137394287822, -590294561242, 417765087910, -34930830643;
  -79021666457, -99366249718, -178596677548, 167056404670, 117813062873, 209836067434, 102555480626, 400488514764, -221488417375, -3279416014, -38976668799, 179219607414;
  -44079114282, -14140798677, -58138522982, -108030686887, -142525417768, -119739515626, -137394287822, -221488417375, 279782093266, 151423627239, 186572955937, 58279963727;
  330209625628, -477547668348, -147692774445, -991337217740, 437031600887, 953863594293, -590294561242, -3279416014, 151423627239, 1069740390287, -769316734359, 148581989482;
  -497109154036, 349419870886, -147448041011, 940915765032, -604140128745, -983726371376, 417765087910, -38976668799, 186572955937, -769316734359, 1103153121355, 147510354676;
  -122957985087, -113831803223, -236972489297, 58053567338, -24749049309, 89302362215, -34930830643, 179219607414, 58279963727, 148581989482, 147510354676, 237839241448]

def expanded : Matrix (Fin 13) (Fin 13) ℤ :=
  !![50824925, -90105147, 182257478, 119594065, 546776575, -4414260, 313612060, 76321598, -127962352, -12117536, -274089633, 79690862, -149757740;
  -90105147, 500948030899, -377576571889, 123182658212, -466496822120, -4678633288, 378767245087, 48214930360, -79021666457, -44079114282, 330209625628, -497109154036, -122957985087;
  182257478, -377576571889, 490408670435, 112971182500, 405412337829, 29184470637, -471005450452, -13535163304, -99366249718, -14140798677, -477547668348, 349419870886, -113831803223;
  119594065, 123182658212, 112971182500, 236368228720, -60487507400, 24396918753, -92359435855, 34837433736, -178596677548, -58138522982, -147692774445, -147448041011, -236972489297;
  546776575, -466496822120, 405412337829, -60487507400, 2091206136078, -470894488886, -1823900302275, 583315438927, 167056404670, -108030686887, -991337217740, 940915765032, 58053567338;
  -4414260, -4678633288, 29184470637, 24396918753, -470894488886, 607909085456, 602822666000, -464986544545, 117813062873, -142525417768, 437031600887, -604140128745, -24749049309;
  313612060, 378767245087, -471005450452, -92359435855, -1823900302275, 602822666000, 2162135027086, -478772411565, 209836067434, -119739515626, 953863594293, -983726371376, 89302362215;
  76321598, 48214930360, -13535163304, 34837433736, 583315438927, -464986544545, -478772411565, 602761302683, 102555480626, -137394287822, -590294561242, 417765087910, -34930830643;
  -127962352, -79021666457, -99366249718, -178596677548, 167056404670, 117813062873, 209836067434, 102555480626, 400488514764, -221488417375, -3279416014, -38976668799, 179219607414;
  -12117536, -44079114282, -14140798677, -58138522982, -108030686887, -142525417768, -119739515626, -137394287822, -221488417375, 279782093266, 151423627239, 186572955937, 58279963727;
  -274089633, 330209625628, -477547668348, -147692774445, -991337217740, 437031600887, 953863594293, -590294561242, -3279416014, 151423627239, 1069740390287, -769316734359, 148581989482;
  79690862, -497109154036, 349419870886, -147448041011, 940915765032, -604140128745, -983726371376, 417765087910, -38976668799, 186572955937, -769316734359, 1103153121355, 147510354676;
  -149757740, -122957985087, -113831803223, -236972489297, 58053567338, -24749049309, 89302362215, -34930830643, 179219607414, 58279963727, 148581989482, 147510354676, 237839241448]

theorem basisRow00 : ∀ j : Fin 12,
    Flag7Data.Block15.basis 0 j = ((basisInt 0 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow01 : ∀ j : Fin 12,
    Flag7Data.Block15.basis 1 j = ((basisInt 1 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow02 : ∀ j : Fin 12,
    Flag7Data.Block15.basis 2 j = ((basisInt 2 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow03 : ∀ j : Fin 12,
    Flag7Data.Block15.basis 3 j = ((basisInt 3 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow04 : ∀ j : Fin 12,
    Flag7Data.Block15.basis 4 j = ((basisInt 4 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow05 : ∀ j : Fin 12,
    Flag7Data.Block15.basis 5 j = ((basisInt 5 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow06 : ∀ j : Fin 12,
    Flag7Data.Block15.basis 6 j = ((basisInt 6 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow07 : ∀ j : Fin 12,
    Flag7Data.Block15.basis 7 j = ((basisInt 7 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow08 : ∀ j : Fin 12,
    Flag7Data.Block15.basis 8 j = ((basisInt 8 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow09 : ∀ j : Fin 12,
    Flag7Data.Block15.basis 9 j = ((basisInt 9 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow10 : ∀ j : Fin 12,
    Flag7Data.Block15.basis 10 j = ((basisInt 10 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow11 : ∀ j : Fin 12,
    Flag7Data.Block15.basis 11 j = ((basisInt 11 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow12 : ∀ j : Fin 12,
    Flag7Data.Block15.basis 12 j = ((basisInt 12 j : ℤ) : ℚ) := by decide +kernel

theorem basis_equal : Flag7Data.Block15.basis = basisInt.map (fun z : ℤ => (z : ℚ)) := by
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

theorem productRow00 : ∀ j : Fin 12,
    (basisInt * Flag7Data.Block15.numerator) 0 j = intermediate 0 j := by decide +kernel
theorem productRow01 : ∀ j : Fin 12,
    (basisInt * Flag7Data.Block15.numerator) 1 j = intermediate 1 j := by decide +kernel
theorem productRow02 : ∀ j : Fin 12,
    (basisInt * Flag7Data.Block15.numerator) 2 j = intermediate 2 j := by decide +kernel
theorem productRow03 : ∀ j : Fin 12,
    (basisInt * Flag7Data.Block15.numerator) 3 j = intermediate 3 j := by decide +kernel
theorem productRow04 : ∀ j : Fin 12,
    (basisInt * Flag7Data.Block15.numerator) 4 j = intermediate 4 j := by decide +kernel
theorem productRow05 : ∀ j : Fin 12,
    (basisInt * Flag7Data.Block15.numerator) 5 j = intermediate 5 j := by decide +kernel
theorem productRow06 : ∀ j : Fin 12,
    (basisInt * Flag7Data.Block15.numerator) 6 j = intermediate 6 j := by decide +kernel
theorem productRow07 : ∀ j : Fin 12,
    (basisInt * Flag7Data.Block15.numerator) 7 j = intermediate 7 j := by decide +kernel
theorem productRow08 : ∀ j : Fin 12,
    (basisInt * Flag7Data.Block15.numerator) 8 j = intermediate 8 j := by decide +kernel
theorem productRow09 : ∀ j : Fin 12,
    (basisInt * Flag7Data.Block15.numerator) 9 j = intermediate 9 j := by decide +kernel
theorem productRow10 : ∀ j : Fin 12,
    (basisInt * Flag7Data.Block15.numerator) 10 j = intermediate 10 j := by decide +kernel
theorem productRow11 : ∀ j : Fin 12,
    (basisInt * Flag7Data.Block15.numerator) 11 j = intermediate 11 j := by decide +kernel
theorem productRow12 : ∀ j : Fin 12,
    (basisInt * Flag7Data.Block15.numerator) 12 j = intermediate 12 j := by decide +kernel

theorem intermediate_equal : basisInt * Flag7Data.Block15.numerator = intermediate := by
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

theorem expansionRow00 : ∀ j : Fin 13,
    (intermediate * basisIntᵀ) 0 j = expanded 0 j := by decide +kernel
theorem expansionRow01 : ∀ j : Fin 13,
    (intermediate * basisIntᵀ) 1 j = expanded 1 j := by decide +kernel
theorem expansionRow02 : ∀ j : Fin 13,
    (intermediate * basisIntᵀ) 2 j = expanded 2 j := by decide +kernel
theorem expansionRow03 : ∀ j : Fin 13,
    (intermediate * basisIntᵀ) 3 j = expanded 3 j := by decide +kernel
theorem expansionRow04 : ∀ j : Fin 13,
    (intermediate * basisIntᵀ) 4 j = expanded 4 j := by decide +kernel
theorem expansionRow05 : ∀ j : Fin 13,
    (intermediate * basisIntᵀ) 5 j = expanded 5 j := by decide +kernel
theorem expansionRow06 : ∀ j : Fin 13,
    (intermediate * basisIntᵀ) 6 j = expanded 6 j := by decide +kernel
theorem expansionRow07 : ∀ j : Fin 13,
    (intermediate * basisIntᵀ) 7 j = expanded 7 j := by decide +kernel
theorem expansionRow08 : ∀ j : Fin 13,
    (intermediate * basisIntᵀ) 8 j = expanded 8 j := by decide +kernel
theorem expansionRow09 : ∀ j : Fin 13,
    (intermediate * basisIntᵀ) 9 j = expanded 9 j := by decide +kernel
theorem expansionRow10 : ∀ j : Fin 13,
    (intermediate * basisIntᵀ) 10 j = expanded 10 j := by decide +kernel
theorem expansionRow11 : ∀ j : Fin 13,
    (intermediate * basisIntᵀ) 11 j = expanded 11 j := by decide +kernel
theorem expansionRow12 : ∀ j : Fin 13,
    (intermediate * basisIntᵀ) 12 j = expanded 12 j := by decide +kernel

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

/-- Exact equality to the original certificate matrix, not a numerical fit. -/
theorem matrix_equal : Flag7Data.Block15.matrix =
    fun i j => ((expanded i j : ℤ) : ℚ) / Flag7Data.Block15.denominator := by
  apply expanded_matrix basisInt Flag7Data.Block15.numerator expanded Flag7Data.Block15.basis
    Flag7Data.Block15.denominator basis_equal
  rw [intermediate_equal, expansion_equal]

end FiniteFlagAlgebra.Flag7Effective.Block15
