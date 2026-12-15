import Submission.Flag7EffectiveCore
import Submission.Flag7Effective.Block04

set_option Elab.async false

/-!
# Checked expanded matrix for certificate block 5

The tables are proposed integer products; the theorems below check every
entry in the Lean kernel and connect the result to the original rational SOS
matrix. Splitting by rows limits memory use.
-/
namespace FiniteFlagAlgebra.Flag7Effective.Block05
open Finset Matrix FiniteFlagAlgebra.Flag7PSD FiniteFlagAlgebra.Flag7Data
open scoped BigOperators Matrix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def basisInt : Matrix (Fin 20) (Fin 14) ℤ :=
  !![0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 1;
  -1, 0, 0, 0, 0, 0, 1, -1, -1, 0, -1, 0, 0, -1;
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 1, 0, 0, -2, -1, 0, 0, -2;
  0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 1, -1, -1, 2;
  0, -1, 0, -1, -1, 0, 1, 0, 0, 0, -1, 0, 0, -1;
  0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, -1, 1, 0, 0, -1, -2, 1, 1, -3;
  0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

def intermediate : Matrix (Fin 20) (Fin 14) ℤ :=
  !![-332824, -762455, -900293, -835212, -787916, -722826, -11852387, -1264799, -1217558, 2655370, -10398562, -1229789, -1255251, 1741542;
  -92389200775, -112847708610, -20305898527, 126275948799, -112689008680, 33893281600, -40770845955, 105794792304, -133159602415, 13427800876, -13428163053, -33893254860, -33734167611, -54199027017;
  146119110518, 125901179517, -20424661513, -112807084460, 125665846011, 33283341434, -40613800368, -133002488413, 105460773564, 13093728708, -13094133362, -33283422280, -33518808238, -53707861900;
  53708599378, 13050379457, -40737986489, 13465726649, 12973774079, 67177848597, -81397612936, -27192614849, -27683673142, 26503725124, -26518107994, -67180755492, -67257025870, -107911585709;
  -20189236423, 94457171191, -54868316137, -75336767464, -75057186707, -95514142410, 59783166067, 39309978468, 39585143526, 19120285503, -19119630080, 95508520687, -73976769367, 40662005789;
  -112571746174, -18439579668, -75173821152, 50966529188, -187831769765, -61622985569, 19005666529, 145106242430, -93557603730, 32546947805, -32546247543, 61630626739, -107717860783, -13542091060;
  125901179517, 220465682900, -75296839509, -188233786474, 50631204182, -62237831883, 19162195780, -93676274648, 145046324681, 32211708158, -32211050327, 62245365682, -107505589199, -13050274833;
  33518751396, 107501021141, -95590262774, -61862354183, -62074720211, -28336119996, -21614717654, 12120132313, 11904245298, 45638595293, -45637892496, 28333484597, -141212556953, -67254010420;
  -20424661513, -75296839509, 115357887417, 95037682740, 94914740179, 74582453752, 60479880594, 40165110611, 40047211687, 19740768446, -19740093519, -74597238102, 95584765459, 40738211855;
  -112807084460, -188233786474, 95037682740, 221421668682, -17818966839, 108496883464, 19702888512, 145961521389, -93094941171, 33167664608, -33166944737, -108501400040, 61869982019, -13465611308;
  125665846011, 50631204182, 94914740179, -17818966839, 220684347083, 107881981400, 19859476414, -92821073316, 145509050646, 32832352084, -32831674661, -107886605364, 62082402143, -12973663586;
  33283341434, -62237831883, 74582453752, 108496883464, 107881981400, 141785856066, -20918101772, 12975194463, 12366229915, 46259023413, -46258301173, -141756780165, 28333495041, -67177848011;
  -40613800368, 19162195780, 60479880594, 19702888512, 19859476414, -20918101772, 120277620044, 79478828825, 79636044733, 38862072514, -38856302334, 20926670692, 21623443113, 81403695143;
  -133002488413, -93676274648, 40165110611, 145961521389, -92821073316, 12975194463, 79478828825, 185307236663, -53529124699, 52285466678, -52283684378, -12972096328, -12117015755, 27192097348;
  105460773564, 145046324681, 40047211687, -93094941171, 145509050646, 12366229915, 79636044733, -53529124699, 185130783976, 51951676393, -51949936475, -12363239515, -11901074216, 27683150782;
  13093728708, 32211708158, 19740768446, 33167664608, 32832352084, 46259023413, 38862072514, 52285466678, 51951676393, 65390219647, -65371108378, -46256698394, -45636227812, -26525491763;
  -13094133362, -32211050327, -19740093519, -33166944737, -32831674661, -46258301173, -38856302334, -52283684378, -51949936475, -65371108378, 65395207452, 46256544378, 45636093259, 26504407482;
  -33283422280, 62245365682, -74597238102, -108501400040, -107886605364, -141756780165, 20926670692, -12972096328, -12363239515, -46256698394, 46256544378, 141796184870, -28343342877, 67182139297;
  -33518808238, -107505589199, 95584765459, 61869982019, 62082402143, 28333495041, 21623443113, -12117015755, -11901074216, -45636227812, 45636093259, -28343342877, 141252043580, 67258415674;
  -53707861900, -13050274833, 40738211855, -13465611308, -12973663586, -67177848011, 81403695143, 27192097348, 27683150782, -26525491763, 26504407482, 67182139297, 67258415674, 107930928448]

def expanded : Matrix (Fin 20) (Fin 20) ℤ :=
  !![16249299, -380186, -332824, -10247649, -874775, -809784, -762455, -697473, -900293, -835212, -787916, -722826, -11852387, -1264799, -1217558, 2655370, -10398562, -1229789, -1255251, 1741542;
  -380186, 146610355001, -92389200775, 54199769380, -20465095213, 126117112606, -112847708610, 33734056255, -20305898527, 126275948799, -112689008680, 33893281600, -40770845955, 105794792304, -133159602415, 13427800876, -13428163053, -33893254860, -33734167611, -54199027017;
  -332824, -92389200775, 146119110518, 53708599378, -20189236423, -112571746174, 125901179517, 33518751396, -20424661513, -112807084460, 125665846011, 33283341434, -40613800368, -133002488413, 105460773564, 13093728708, -13094133362, -33283422280, -33518808238, -53707861900;
  -10247649, 54199769380, 53708599378, 107936216228, -40661786437, 13542200582, 13050379457, 67254005096, -40737986489, 13465726649, 12973774079, 67177848597, -81397612936, -27192614849, -27683673142, 26503725124, -26518107994, -67180755492, -67257025870, -107911585709;
  -874775, -20465095213, -20189236423, -40661786437, 114661231818, 94177573338, 94457171191, 73962017087, -54868316137, -75336767464, -75057186707, -95514142410, 59783166067, 39309978468, 39585143526, 19120285503, -19119630080, 95508520687, -73976769367, 40662005789;
  -809784, 126117112606, -112571746174, 13542200582, 94177573338, 220398825377, -18439579668, 107713238515, -75173821152, 50966529188, -187831769765, -61622985569, 19005666529, 145106242430, -93557603730, 32546947805, -32546247543, 61630626739, -107717860783, -13542091060;
  -762455, -112847708610, 125901179517, 13050379457, 94457171191, -18439579668, 220465682900, 107501021141, -75296839509, -188233786474, 50631204182, -62237831883, 19162195780, -93676274648, 145046324681, 32211708158, -32211050327, 62245365682, -107505589199, -13050274833;
  -697473, 33734056255, 33518751396, 67254005096, 73962017087, 107713238515, 107501021141, 141241550945, -95590262774, -61862354183, -62074720211, -28336119996, -21614717654, 12120132313, 11904245298, 45638595293, -45637892496, 28333484597, -141212556953, -67254010420;
  -900293, -20305898527, -20424661513, -40737986489, -54868316137, -75173821152, -75296839509, -95590262774, 115357887417, 95037682740, 94914740179, 74582453752, 60479880594, 40165110611, 40047211687, 19740768446, -19740093519, -74597238102, 95584765459, 40738211855;
  -835212, 126275948799, -112807084460, 13465726649, -75336767464, 50966529188, -188233786474, -61862354183, 95037682740, 221421668682, -17818966839, 108496883464, 19702888512, 145961521389, -93094941171, 33167664608, -33166944737, -108501400040, 61869982019, -13465611308;
  -787916, -112689008680, 125665846011, 12973774079, -75057186707, -187831769765, 50631204182, -62074720211, 94914740179, -17818966839, 220684347083, 107881981400, 19859476414, -92821073316, 145509050646, 32832352084, -32831674661, -107886605364, 62082402143, -12973663586;
  -722826, 33893281600, 33283341434, 67177848597, -95514142410, -61622985569, -62237831883, -28336119996, 74582453752, 108496883464, 107881981400, 141785856066, -20918101772, 12975194463, 12366229915, 46259023413, -46258301173, -141756780165, 28333495041, -67177848011;
  -11852387, -40770845955, -40613800368, -81397612936, 59783166067, 19005666529, 19162195780, -21614717654, 60479880594, 19702888512, 19859476414, -20918101772, 120277620044, 79478828825, 79636044733, 38862072514, -38856302334, 20926670692, 21623443113, 81403695143;
  -1264799, 105794792304, -133002488413, -27192614849, 39309978468, 145106242430, -93676274648, 12120132313, 40165110611, 145961521389, -92821073316, 12975194463, 79478828825, 185307236663, -53529124699, 52285466678, -52283684378, -12972096328, -12117015755, 27192097348;
  -1217558, -133159602415, 105460773564, -27683673142, 39585143526, -93557603730, 145046324681, 11904245298, 40047211687, -93094941171, 145509050646, 12366229915, 79636044733, -53529124699, 185130783976, 51951676393, -51949936475, -12363239515, -11901074216, 27683150782;
  2655370, 13427800876, 13093728708, 26503725124, 19120285503, 32546947805, 32211708158, 45638595293, 19740768446, 33167664608, 32832352084, 46259023413, 38862072514, 52285466678, 51951676393, 65390219647, -65371108378, -46256698394, -45636227812, -26525491763;
  -10398562, -13428163053, -13094133362, -26518107994, -19119630080, -32546247543, -32211050327, -45637892496, -19740093519, -33166944737, -32831674661, -46258301173, -38856302334, -52283684378, -51949936475, -65371108378, 65395207452, 46256544378, 45636093259, 26504407482;
  -1229789, -33893254860, -33283422280, -67180755492, 95508520687, 61630626739, 62245365682, 28333484597, -74597238102, -108501400040, -107886605364, -141756780165, 20926670692, -12972096328, -12363239515, -46256698394, 46256544378, 141796184870, -28343342877, 67182139297;
  -1255251, -33734167611, -33518808238, -67257025870, -73976769367, -107717860783, -107505589199, -141212556953, 95584765459, 61869982019, 62082402143, 28333495041, 21623443113, -12117015755, -11901074216, -45636227812, 45636093259, -28343342877, 141252043580, 67258415674;
  1741542, -54199027017, -53707861900, -107911585709, 40662005789, -13542091060, -13050274833, -67254010420, 40738211855, -13465611308, -12973663586, -67177848011, 81403695143, 27192097348, 27683150782, -26525491763, 26504407482, 67182139297, 67258415674, 107930928448]

theorem basisRow00 : ∀ j : Fin 14,
    Flag7Data.Block05.basis 0 j = ((basisInt 0 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow01 : ∀ j : Fin 14,
    Flag7Data.Block05.basis 1 j = ((basisInt 1 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow02 : ∀ j : Fin 14,
    Flag7Data.Block05.basis 2 j = ((basisInt 2 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow03 : ∀ j : Fin 14,
    Flag7Data.Block05.basis 3 j = ((basisInt 3 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow04 : ∀ j : Fin 14,
    Flag7Data.Block05.basis 4 j = ((basisInt 4 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow05 : ∀ j : Fin 14,
    Flag7Data.Block05.basis 5 j = ((basisInt 5 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow06 : ∀ j : Fin 14,
    Flag7Data.Block05.basis 6 j = ((basisInt 6 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow07 : ∀ j : Fin 14,
    Flag7Data.Block05.basis 7 j = ((basisInt 7 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow08 : ∀ j : Fin 14,
    Flag7Data.Block05.basis 8 j = ((basisInt 8 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow09 : ∀ j : Fin 14,
    Flag7Data.Block05.basis 9 j = ((basisInt 9 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow10 : ∀ j : Fin 14,
    Flag7Data.Block05.basis 10 j = ((basisInt 10 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow11 : ∀ j : Fin 14,
    Flag7Data.Block05.basis 11 j = ((basisInt 11 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow12 : ∀ j : Fin 14,
    Flag7Data.Block05.basis 12 j = ((basisInt 12 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow13 : ∀ j : Fin 14,
    Flag7Data.Block05.basis 13 j = ((basisInt 13 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow14 : ∀ j : Fin 14,
    Flag7Data.Block05.basis 14 j = ((basisInt 14 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow15 : ∀ j : Fin 14,
    Flag7Data.Block05.basis 15 j = ((basisInt 15 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow16 : ∀ j : Fin 14,
    Flag7Data.Block05.basis 16 j = ((basisInt 16 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow17 : ∀ j : Fin 14,
    Flag7Data.Block05.basis 17 j = ((basisInt 17 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow18 : ∀ j : Fin 14,
    Flag7Data.Block05.basis 18 j = ((basisInt 18 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow19 : ∀ j : Fin 14,
    Flag7Data.Block05.basis 19 j = ((basisInt 19 j : ℤ) : ℚ) := by decide +kernel

theorem basis_equal : Flag7Data.Block05.basis = basisInt.map (fun z : ℤ => (z : ℚ)) := by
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
  · exact basisRow18 j
  · exact basisRow19 j

theorem productRow00 : ∀ j : Fin 14,
    (basisInt * Flag7Data.Block05.numerator) 0 j = intermediate 0 j := by decide +kernel
theorem productRow01 : ∀ j : Fin 14,
    (basisInt * Flag7Data.Block05.numerator) 1 j = intermediate 1 j := by decide +kernel
theorem productRow02 : ∀ j : Fin 14,
    (basisInt * Flag7Data.Block05.numerator) 2 j = intermediate 2 j := by decide +kernel
theorem productRow03 : ∀ j : Fin 14,
    (basisInt * Flag7Data.Block05.numerator) 3 j = intermediate 3 j := by decide +kernel
theorem productRow04 : ∀ j : Fin 14,
    (basisInt * Flag7Data.Block05.numerator) 4 j = intermediate 4 j := by decide +kernel
theorem productRow05 : ∀ j : Fin 14,
    (basisInt * Flag7Data.Block05.numerator) 5 j = intermediate 5 j := by decide +kernel
theorem productRow06 : ∀ j : Fin 14,
    (basisInt * Flag7Data.Block05.numerator) 6 j = intermediate 6 j := by decide +kernel
theorem productRow07 : ∀ j : Fin 14,
    (basisInt * Flag7Data.Block05.numerator) 7 j = intermediate 7 j := by decide +kernel
theorem productRow08 : ∀ j : Fin 14,
    (basisInt * Flag7Data.Block05.numerator) 8 j = intermediate 8 j := by decide +kernel
theorem productRow09 : ∀ j : Fin 14,
    (basisInt * Flag7Data.Block05.numerator) 9 j = intermediate 9 j := by decide +kernel
theorem productRow10 : ∀ j : Fin 14,
    (basisInt * Flag7Data.Block05.numerator) 10 j = intermediate 10 j := by decide +kernel
theorem productRow11 : ∀ j : Fin 14,
    (basisInt * Flag7Data.Block05.numerator) 11 j = intermediate 11 j := by decide +kernel
theorem productRow12 : ∀ j : Fin 14,
    (basisInt * Flag7Data.Block05.numerator) 12 j = intermediate 12 j := by decide +kernel
theorem productRow13 : ∀ j : Fin 14,
    (basisInt * Flag7Data.Block05.numerator) 13 j = intermediate 13 j := by decide +kernel
theorem productRow14 : ∀ j : Fin 14,
    (basisInt * Flag7Data.Block05.numerator) 14 j = intermediate 14 j := by decide +kernel
theorem productRow15 : ∀ j : Fin 14,
    (basisInt * Flag7Data.Block05.numerator) 15 j = intermediate 15 j := by decide +kernel
theorem productRow16 : ∀ j : Fin 14,
    (basisInt * Flag7Data.Block05.numerator) 16 j = intermediate 16 j := by decide +kernel
theorem productRow17 : ∀ j : Fin 14,
    (basisInt * Flag7Data.Block05.numerator) 17 j = intermediate 17 j := by decide +kernel
theorem productRow18 : ∀ j : Fin 14,
    (basisInt * Flag7Data.Block05.numerator) 18 j = intermediate 18 j := by decide +kernel
theorem productRow19 : ∀ j : Fin 14,
    (basisInt * Flag7Data.Block05.numerator) 19 j = intermediate 19 j := by decide +kernel

theorem intermediate_equal : basisInt * Flag7Data.Block05.numerator = intermediate := by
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
  · exact productRow18 j
  · exact productRow19 j

theorem expansionRow00 : ∀ j : Fin 20,
    (intermediate * basisIntᵀ) 0 j = expanded 0 j := by decide +kernel
theorem expansionRow01 : ∀ j : Fin 20,
    (intermediate * basisIntᵀ) 1 j = expanded 1 j := by decide +kernel
theorem expansionRow02 : ∀ j : Fin 20,
    (intermediate * basisIntᵀ) 2 j = expanded 2 j := by decide +kernel
theorem expansionRow03 : ∀ j : Fin 20,
    (intermediate * basisIntᵀ) 3 j = expanded 3 j := by decide +kernel
theorem expansionRow04 : ∀ j : Fin 20,
    (intermediate * basisIntᵀ) 4 j = expanded 4 j := by decide +kernel
theorem expansionRow05 : ∀ j : Fin 20,
    (intermediate * basisIntᵀ) 5 j = expanded 5 j := by decide +kernel
theorem expansionRow06 : ∀ j : Fin 20,
    (intermediate * basisIntᵀ) 6 j = expanded 6 j := by decide +kernel
theorem expansionRow07 : ∀ j : Fin 20,
    (intermediate * basisIntᵀ) 7 j = expanded 7 j := by decide +kernel
theorem expansionRow08 : ∀ j : Fin 20,
    (intermediate * basisIntᵀ) 8 j = expanded 8 j := by decide +kernel
theorem expansionRow09 : ∀ j : Fin 20,
    (intermediate * basisIntᵀ) 9 j = expanded 9 j := by decide +kernel
theorem expansionRow10 : ∀ j : Fin 20,
    (intermediate * basisIntᵀ) 10 j = expanded 10 j := by decide +kernel
theorem expansionRow11 : ∀ j : Fin 20,
    (intermediate * basisIntᵀ) 11 j = expanded 11 j := by decide +kernel
theorem expansionRow12 : ∀ j : Fin 20,
    (intermediate * basisIntᵀ) 12 j = expanded 12 j := by decide +kernel
theorem expansionRow13 : ∀ j : Fin 20,
    (intermediate * basisIntᵀ) 13 j = expanded 13 j := by decide +kernel
theorem expansionRow14 : ∀ j : Fin 20,
    (intermediate * basisIntᵀ) 14 j = expanded 14 j := by decide +kernel
theorem expansionRow15 : ∀ j : Fin 20,
    (intermediate * basisIntᵀ) 15 j = expanded 15 j := by decide +kernel
theorem expansionRow16 : ∀ j : Fin 20,
    (intermediate * basisIntᵀ) 16 j = expanded 16 j := by decide +kernel
theorem expansionRow17 : ∀ j : Fin 20,
    (intermediate * basisIntᵀ) 17 j = expanded 17 j := by decide +kernel
theorem expansionRow18 : ∀ j : Fin 20,
    (intermediate * basisIntᵀ) 18 j = expanded 18 j := by decide +kernel
theorem expansionRow19 : ∀ j : Fin 20,
    (intermediate * basisIntᵀ) 19 j = expanded 19 j := by decide +kernel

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
  · exact expansionRow18 j
  · exact expansionRow19 j

/-- Exact equality to the original certificate matrix, not a numerical fit. -/
theorem matrix_equal : Flag7Data.Block05.matrix =
    fun i j => ((expanded i j : ℤ) : ℚ) / Flag7Data.Block05.denominator := by
  apply expanded_matrix basisInt Flag7Data.Block05.numerator expanded Flag7Data.Block05.basis
    Flag7Data.Block05.denominator basis_equal
  rw [intermediate_equal, expansion_equal]

end FiniteFlagAlgebra.Flag7Effective.Block05
