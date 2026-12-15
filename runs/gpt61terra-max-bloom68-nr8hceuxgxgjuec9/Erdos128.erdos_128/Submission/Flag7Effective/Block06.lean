import Submission.Flag7EffectiveCore
import Submission.Flag7Effective.Block05

set_option Elab.async false

/-!
# Checked expanded matrix for certificate block 6

The tables are proposed integer products; the theorems below check every
entry in the Lean kernel and connect the result to the original rational SOS
matrix. Splitting by rows limits memory use.
-/
namespace FiniteFlagAlgebra.Flag7Effective.Block06
open Finset Matrix FiniteFlagAlgebra.Flag7PSD FiniteFlagAlgebra.Flag7Data
open scoped BigOperators Matrix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def basisInt : Matrix (Fin 18) (Fin 13) ℤ :=
  !![0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 1;
  0, 0, -1, 1, -1, 0, 0, 0, 0, -1, 0, -1, -1;
  0, -1, 0, 1, 0, -1, 0, 0, -1, 0, 0, -1, -1;
  -1, 0, 0, 1, 0, 0, -1, -1, 0, 0, 0, -1, -1;
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -2, -1, -2;
  0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

def intermediate : Matrix (Fin 18) (Fin 13) ℤ :=
  !![-3797496802, 4788037173, 4745229436, -157282578, -5997227500, -6040032633, 3388931277, -6024006896, 3404960586, 3362122338, -620495774, 742435747, 760850023;
  -22386538887, 33195798416, -209954295905, -12122025542, 236835586776, -6292362078, 37998303406, -6645128649, 37644858731, -205498081962, 18505191459, -20239511878, -34397909623;
  -21705289523, -211153412637, 33038742384, -12555688734, -6408288629, 237761829497, 36916119612, -6081071612, -206942247756, 37244023926, 18137169971, -19890875126, -34506392179;
  -210806111508, 32058625697, 31221976605, -30889089820, -32574250007, -33410678773, 223719205607, -276936585422, -19775805480, -20612525149, 9274768951, -7081196660, -35391854698;
  220520024506, 31403006979, 32084436771, -11768321557, -6092494571, -5411279087, -205877981931, 236775601985, 36325094683, 37006129739, 17533894491, -19280141759, -33099712850;
  31403006979, 274646248278, 30266781956, -30101380483, -32257408838, -276614116540, -19057837546, -34049573798, 223475502231, -20850950202, 8671643490, -6470615015, -33984986800;
  32084436771, 30266781956, 273292179895, -30535550874, -275533208567, -32530665735, -20140382842, -33486088072, -21094916143, 221875267039, 8303415448, -6121756450, -34093736886;
  38643456920, 26995921152, 27166848452, -41592863842, 6999367607, 7170281492, -7985506681, 5739947638, -9415657241, -9244962512, 31545135262, -32098614126, -74318425927;
  -11768321557, -30101380483, -30535550874, 53598356665, 42491368421, 42057228049, 23291412521, 42844885441, 24078727753, 23645094580, 11630676340, -11690927667, 41810397747;
  -6092494571, -32257408838, -275533208567, 42491368421, 323642785852, 80350065264, 36234322178, 80667103809, 36550313612, -206710482652, 34741172881, -37496281028, 1752968040;
  -5411279087, -276614116540, -32530665735, 42057228049, 80350065264, 324450567886, 35152016098, 81230386500, -208037836105, 36033407287, 34372967830, -37147444275, 1644227586;
  -205877981931, -19057837546, -20140382842, 23291412521, 36234322178, 35152016098, 232140650753, -207642635167, -10671058902, -11753003480, 23644402145, -22083768394, 3035941653;
  236775601985, -34049573798, -33486088072, 42844885441, 80667103809, 81230386500, -207642635167, 324134240475, 35230880781, 35794734783, 33769795688, -36536819287, 3051082857;
  36325094683, 223475502231, -21094916143, 24078727753, 36550313612, -208037836105, -10671058902, 35230880781, 232613692712, -11991145118, 23041079984, -21472991684, 4442608355;
  37006129739, -20850950202, 221875267039, 23645094580, -206710482652, 36033407287, -11753003480, 35794734783, -11991145118, 230768633468, 22673081487, -21124376744, 4334135431;
  17533894491, 8671643490, 8303415448, 11630676340, 34741172881, 34372967830, 23644402145, 33769795688, 23041079984, 22673081487, 41667545447, -41934820054, -30657364881;
  -19280141759, -6470615015, -6121756450, -11690927667, -37496281028, -37147444275, -22083768394, -36536819287, -21472991684, -21124376744, -41934820054, 42304670299, 30986328134;
  -33099712850, -33984986800, -34093736886, 41810397747, 1752968040, 1644227586, 3035941653, 3051082857, 4442608355, 4334135431, -30657364881, 30986328134, 73228612651]

def expanded : Matrix (Fin 18) (Fin 18) ℤ :=
  !![297636827, -3770692622, -3813533474, 4772004073, -3797496802, 4788037173, 4745229436, -1180426823, -157282578, -5997227500, -6040032633, 3388931277, -6024006896, 3404960586, 3362122338, -620495774, 742435747, 760850023;
  -3770692622, 221132187050, -22032899110, 33548760089, -22386538887, 33195798416, -209954295905, 39902922664, -12122025542, 236835586776, -6292362078, 37998303406, -6645128649, 37644858731, -205498081962, 18505191459, -20239511878, -34397909623;
  -3813533474, -22032899110, 222175409467, 32711820094, -21705289523, -211153412637, 33038742384, 40073630808, -12555688734, -6408288629, 237761829497, 36916119612, -6081071612, -206942247756, 37244023926, 18137169971, -19890875126, -34506392179;
  4772004073, 33548760089, 32711820094, 275607452861, -210806111508, 32058625697, 31221976605, 28426278334, -30889089820, -32574250007, -33410678773, 223719205607, -276936585422, -19775805480, -20612525149, 9274768951, -7081196660, -35391854698;
  -3797496802, -22386538887, -21705289523, -210806111508, 220520024506, 31403006979, 32084436771, 38643456920, -11768321557, -6092494571, -5411279087, -205877981931, 236775601985, 36325094683, 37006129739, 17533894491, -19280141759, -33099712850;
  4788037173, 33195798416, -211153412637, 32058625697, 31403006979, 274646248278, 30266781956, 26995921152, -30101380483, -32257408838, -276614116540, -19057837546, -34049573798, 223475502231, -20850950202, 8671643490, -6470615015, -33984986800;
  4745229436, -209954295905, 33038742384, 31221976605, 32084436771, 30266781956, 273292179895, 27166848452, -30535550874, -275533208567, -32530665735, -20140382842, -33486088072, -21094916143, 221875267039, 8303415448, -6121756450, -34093736886;
  -1180426823, 39902922664, 40073630808, 28426278334, 38643456920, 26995921152, 27166848452, 76052331614, -41592863842, 6999367607, 7170281492, -7985506681, 5739947638, -9415657241, -9244962512, 31545135262, -32098614126, -74318425927;
  -157282578, -12122025542, -12555688734, -30889089820, -11768321557, -30101380483, -30535550874, -41592863842, 53598356665, 42491368421, 42057228049, 23291412521, 42844885441, 24078727753, 23645094580, 11630676340, -11690927667, 41810397747;
  -5997227500, 236835586776, -6408288629, -32574250007, -6092494571, -32257408838, -275533208567, 6999367607, 42491368421, 323642785852, 80350065264, 36234322178, 80667103809, 36550313612, -206710482652, 34741172881, -37496281028, 1752968040;
  -6040032633, -6292362078, 237761829497, -33410678773, -5411279087, -276614116540, -32530665735, 7170281492, 42057228049, 80350065264, 324450567886, 35152016098, 81230386500, -208037836105, 36033407287, 34372967830, -37147444275, 1644227586;
  3388931277, 37998303406, 36916119612, 223719205607, -205877981931, -19057837546, -20140382842, -7985506681, 23291412521, 36234322178, 35152016098, 232140650753, -207642635167, -10671058902, -11753003480, 23644402145, -22083768394, 3035941653;
  -6024006896, -6645128649, -6081071612, -276936585422, 236775601985, -34049573798, -33486088072, 5739947638, 42844885441, 80667103809, 81230386500, -207642635167, 324134240475, 35230880781, 35794734783, 33769795688, -36536819287, 3051082857;
  3404960586, 37644858731, -206942247756, -19775805480, 36325094683, 223475502231, -21094916143, -9415657241, 24078727753, 36550313612, -208037836105, -10671058902, 35230880781, 232613692712, -11991145118, 23041079984, -21472991684, 4442608355;
  3362122338, -205498081962, 37244023926, -20612525149, 37006129739, -20850950202, 221875267039, -9244962512, 23645094580, -206710482652, 36033407287, -11753003480, 35794734783, -11991145118, 230768633468, 22673081487, -21124376744, 4334135431;
  -620495774, 18505191459, 18137169971, 9274768951, 17533894491, 8671643490, 8303415448, 31545135262, 11630676340, 34741172881, 34372967830, 23644402145, 33769795688, 23041079984, 22673081487, 41667545447, -41934820054, -30657364881;
  742435747, -20239511878, -19890875126, -7081196660, -19280141759, -6470615015, -6121756450, -32098614126, -11690927667, -37496281028, -37147444275, -22083768394, -36536819287, -21472991684, -21124376744, -41934820054, 42304670299, 30986328134;
  760850023, -34397909623, -34506392179, -35391854698, -33099712850, -33984986800, -34093736886, -74318425927, 41810397747, 1752968040, 1644227586, 3035941653, 3051082857, 4442608355, 4334135431, -30657364881, 30986328134, 73228612651]

theorem basisRow00 : ∀ j : Fin 13,
    Flag7Data.Block06.basis 0 j = ((basisInt 0 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow01 : ∀ j : Fin 13,
    Flag7Data.Block06.basis 1 j = ((basisInt 1 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow02 : ∀ j : Fin 13,
    Flag7Data.Block06.basis 2 j = ((basisInt 2 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow03 : ∀ j : Fin 13,
    Flag7Data.Block06.basis 3 j = ((basisInt 3 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow04 : ∀ j : Fin 13,
    Flag7Data.Block06.basis 4 j = ((basisInt 4 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow05 : ∀ j : Fin 13,
    Flag7Data.Block06.basis 5 j = ((basisInt 5 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow06 : ∀ j : Fin 13,
    Flag7Data.Block06.basis 6 j = ((basisInt 6 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow07 : ∀ j : Fin 13,
    Flag7Data.Block06.basis 7 j = ((basisInt 7 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow08 : ∀ j : Fin 13,
    Flag7Data.Block06.basis 8 j = ((basisInt 8 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow09 : ∀ j : Fin 13,
    Flag7Data.Block06.basis 9 j = ((basisInt 9 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow10 : ∀ j : Fin 13,
    Flag7Data.Block06.basis 10 j = ((basisInt 10 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow11 : ∀ j : Fin 13,
    Flag7Data.Block06.basis 11 j = ((basisInt 11 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow12 : ∀ j : Fin 13,
    Flag7Data.Block06.basis 12 j = ((basisInt 12 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow13 : ∀ j : Fin 13,
    Flag7Data.Block06.basis 13 j = ((basisInt 13 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow14 : ∀ j : Fin 13,
    Flag7Data.Block06.basis 14 j = ((basisInt 14 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow15 : ∀ j : Fin 13,
    Flag7Data.Block06.basis 15 j = ((basisInt 15 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow16 : ∀ j : Fin 13,
    Flag7Data.Block06.basis 16 j = ((basisInt 16 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow17 : ∀ j : Fin 13,
    Flag7Data.Block06.basis 17 j = ((basisInt 17 j : ℤ) : ℚ) := by decide +kernel

theorem basis_equal : Flag7Data.Block06.basis = basisInt.map (fun z : ℤ => (z : ℚ)) := by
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
  · exact basisRow14 j
  · exact basisRow15 j
  · exact basisRow16 j
  · exact basisRow17 j

theorem productRow00 : ∀ j : Fin 13,
    (basisInt * Flag7Data.Block06.numerator) 0 j = intermediate 0 j := by decide +kernel
theorem productRow01 : ∀ j : Fin 13,
    (basisInt * Flag7Data.Block06.numerator) 1 j = intermediate 1 j := by decide +kernel
theorem productRow02 : ∀ j : Fin 13,
    (basisInt * Flag7Data.Block06.numerator) 2 j = intermediate 2 j := by decide +kernel
theorem productRow03 : ∀ j : Fin 13,
    (basisInt * Flag7Data.Block06.numerator) 3 j = intermediate 3 j := by decide +kernel
theorem productRow04 : ∀ j : Fin 13,
    (basisInt * Flag7Data.Block06.numerator) 4 j = intermediate 4 j := by decide +kernel
theorem productRow05 : ∀ j : Fin 13,
    (basisInt * Flag7Data.Block06.numerator) 5 j = intermediate 5 j := by decide +kernel
theorem productRow06 : ∀ j : Fin 13,
    (basisInt * Flag7Data.Block06.numerator) 6 j = intermediate 6 j := by decide +kernel
theorem productRow07 : ∀ j : Fin 13,
    (basisInt * Flag7Data.Block06.numerator) 7 j = intermediate 7 j := by decide +kernel
theorem productRow08 : ∀ j : Fin 13,
    (basisInt * Flag7Data.Block06.numerator) 8 j = intermediate 8 j := by decide +kernel
theorem productRow09 : ∀ j : Fin 13,
    (basisInt * Flag7Data.Block06.numerator) 9 j = intermediate 9 j := by decide +kernel
theorem productRow10 : ∀ j : Fin 13,
    (basisInt * Flag7Data.Block06.numerator) 10 j = intermediate 10 j := by decide +kernel
theorem productRow11 : ∀ j : Fin 13,
    (basisInt * Flag7Data.Block06.numerator) 11 j = intermediate 11 j := by decide +kernel
theorem productRow12 : ∀ j : Fin 13,
    (basisInt * Flag7Data.Block06.numerator) 12 j = intermediate 12 j := by decide +kernel
theorem productRow13 : ∀ j : Fin 13,
    (basisInt * Flag7Data.Block06.numerator) 13 j = intermediate 13 j := by decide +kernel
theorem productRow14 : ∀ j : Fin 13,
    (basisInt * Flag7Data.Block06.numerator) 14 j = intermediate 14 j := by decide +kernel
theorem productRow15 : ∀ j : Fin 13,
    (basisInt * Flag7Data.Block06.numerator) 15 j = intermediate 15 j := by decide +kernel
theorem productRow16 : ∀ j : Fin 13,
    (basisInt * Flag7Data.Block06.numerator) 16 j = intermediate 16 j := by decide +kernel
theorem productRow17 : ∀ j : Fin 13,
    (basisInt * Flag7Data.Block06.numerator) 17 j = intermediate 17 j := by decide +kernel

theorem intermediate_equal : basisInt * Flag7Data.Block06.numerator = intermediate := by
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
  · exact productRow14 j
  · exact productRow15 j
  · exact productRow16 j
  · exact productRow17 j

theorem expansionRow00 : ∀ j : Fin 18,
    (intermediate * basisIntᵀ) 0 j = expanded 0 j := by decide +kernel
theorem expansionRow01 : ∀ j : Fin 18,
    (intermediate * basisIntᵀ) 1 j = expanded 1 j := by decide +kernel
theorem expansionRow02 : ∀ j : Fin 18,
    (intermediate * basisIntᵀ) 2 j = expanded 2 j := by decide +kernel
theorem expansionRow03 : ∀ j : Fin 18,
    (intermediate * basisIntᵀ) 3 j = expanded 3 j := by decide +kernel
theorem expansionRow04 : ∀ j : Fin 18,
    (intermediate * basisIntᵀ) 4 j = expanded 4 j := by decide +kernel
theorem expansionRow05 : ∀ j : Fin 18,
    (intermediate * basisIntᵀ) 5 j = expanded 5 j := by decide +kernel
theorem expansionRow06 : ∀ j : Fin 18,
    (intermediate * basisIntᵀ) 6 j = expanded 6 j := by decide +kernel
theorem expansionRow07 : ∀ j : Fin 18,
    (intermediate * basisIntᵀ) 7 j = expanded 7 j := by decide +kernel
theorem expansionRow08 : ∀ j : Fin 18,
    (intermediate * basisIntᵀ) 8 j = expanded 8 j := by decide +kernel
theorem expansionRow09 : ∀ j : Fin 18,
    (intermediate * basisIntᵀ) 9 j = expanded 9 j := by decide +kernel
theorem expansionRow10 : ∀ j : Fin 18,
    (intermediate * basisIntᵀ) 10 j = expanded 10 j := by decide +kernel
theorem expansionRow11 : ∀ j : Fin 18,
    (intermediate * basisIntᵀ) 11 j = expanded 11 j := by decide +kernel
theorem expansionRow12 : ∀ j : Fin 18,
    (intermediate * basisIntᵀ) 12 j = expanded 12 j := by decide +kernel
theorem expansionRow13 : ∀ j : Fin 18,
    (intermediate * basisIntᵀ) 13 j = expanded 13 j := by decide +kernel
theorem expansionRow14 : ∀ j : Fin 18,
    (intermediate * basisIntᵀ) 14 j = expanded 14 j := by decide +kernel
theorem expansionRow15 : ∀ j : Fin 18,
    (intermediate * basisIntᵀ) 15 j = expanded 15 j := by decide +kernel
theorem expansionRow16 : ∀ j : Fin 18,
    (intermediate * basisIntᵀ) 16 j = expanded 16 j := by decide +kernel
theorem expansionRow17 : ∀ j : Fin 18,
    (intermediate * basisIntᵀ) 17 j = expanded 17 j := by decide +kernel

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
  · exact expansionRow14 j
  · exact expansionRow15 j
  · exact expansionRow16 j
  · exact expansionRow17 j

/-- Exact equality to the original certificate matrix, not a numerical fit. -/
theorem matrix_equal : Flag7Data.Block06.matrix =
    fun i j => ((expanded i j : ℤ) : ℚ) / Flag7Data.Block06.denominator := by
  apply expanded_matrix basisInt Flag7Data.Block06.numerator expanded Flag7Data.Block06.basis
    Flag7Data.Block06.denominator basis_equal
  rw [intermediate_equal, expansion_equal]

end FiniteFlagAlgebra.Flag7Effective.Block06
