import Submission.Flag7EffectiveCore
import Submission.Flag7Effective.Block07

set_option Elab.async false

/-!
# Checked expanded matrix for certificate block 8

The tables are proposed integer products; the theorems below check every
entry in the Lean kernel and connect the result to the original rational SOS
matrix. Splitting by rows limits memory use.
-/
namespace FiniteFlagAlgebra.Flag7Effective.Block08
open Finset Matrix FiniteFlagAlgebra.Flag7PSD FiniteFlagAlgebra.Flag7Data
open scoped BigOperators Matrix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def basisInt : Matrix (Fin 18) (Fin 16) ℤ :=
  !![-1, -1, -1, 0, 0, -1, -1, -1, 0, 0, -1, -1, 0, 0, 0, -1;
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 1, 0, 1, 0, -1, 0, 1, 0, -1, -1, 1;
  0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

def intermediate : Matrix (Fin 18) (Fin 16) ℤ :=
  !![104587680764, 121169509536, 252581500811, -424707328772, -424420264182, -13637588884, 101040546850, -498023993464, -445626428777, -12243525781, 113307184187, -505857833408, -417069535996, -25914491908, -507526438572, -24474637207;
  553379967061, 209764722884, 166888519046, -145483547516, -510895997949, 68464423060, 376232602759, -821600809762, -327882134137, -107189602390, 176426162117, -682559882966, -505728877259, 24006564119, -859093268630, -151583384963;
  209764722884, 662633987933, 218865901299, -566275521986, -167526975570, 91538816388, 230660166551, -740159607964, -573629818314, 120464970228, 401952642018, -1033355314100, -348377658976, -192077139261, -1009403210398, -163070824545;
  -645003347730, -764031550790, -992841210607, 1037656941361, 1014523296379, 108844812042, -933318457982, 2331872043929, 834090835218, -203599918330, -868434516243, 2536486369587, 803081851591, 35362045398, 2238999655150, -277264545504;
  166888519046, 218865901299, 643385586341, -203420774960, -195710281325, 161946121175, 209713843387, -947415421042, -185344389511, 211800427271, 179351174913, -1039311096859, -171441598302, 104053082454, -993798824915, 153993870929;
  -145483547516, -566275521986, -203420774960, 1160826438693, 677694968859, 185399366052, -338391753296, 862284090823, 804820260861, 39121844947, -531332827791, 1076835358503, 674253091315, 231462912292, 901370055721, 85092938943;
  -510895997949, -167526975570, -195710281325, 677694968859, 1147623154609, 192689213820, -513374790602, 1009195060198, 702414482231, 182496319858, -336979957191, 869391273786, 752232089768, 87912976228, 863975674354, 77632719015;
  68464423060, 91538816388, 161946121175, 185399366052, 192689213820, 310013351574, -125246319095, -91255304547, 50895578994, 99309123972, -130366298805, -122855751258, 61559626970, 62059704252, -322912794105, -148601449608;
  376232602759, 230660166551, 209713843387, -338391753296, -513374790602, -125246319095, 611291541237, -696338698935, -122276050330, 115111321851, 196017683238, -972351096920, -507968197855, -171455265116, -735293982775, 68979730928;
  -821600809762, -740159607964, -947415421042, 862284090823, 1009195060198, -91255304547, -696338698935, 2454417780114, 1014790018958, 26396200942, -846447047461, 2236967930089, 799221797925, -167550603743, 2359267937500, -50144827028;
  -327882134137, -573629818314, -185344389511, 804820260861, 702414482231, 50895578994, -122276050330, 1014790018958, 1243398067773, 189996346409, -534526847632, 879079344435, 687851732304, 105506853857, 1059691633217, 244520726314;
  -107189602390, 120464970228, 211800427271, 39121844947, 182496319858, 99309123972, 115111321851, 26396200942, 189996346409, 342096000284, -104300838917, -438816544270, 54871431937, -153298995575, -208839838641, 89468467094;
  176426162117, 401952642018, 179351174913, -531332827791, -336979957191, -130366298805, 196017683238, -846447047461, -534526847632, -104300838917, 567381642490, -707378666727, -132160314606, 23618053744, -685319187547, 49755524030;
  -682559882966, -1033355314100, -1039311096859, 1076835358503, 869391273786, -122855751258, -972351096920, 2236967930089, 879079344435, -438816544270, -707378666727, 2883714376205, 1000693765468, 259217658446, 2583926407217, -57012664056;
  -505728877259, -348377658976, -171441598302, 674253091315, 752232089768, 61559626970, -507968197855, 799221797925, 687851732304, 54871431937, -132160314606, 1000693765468, 1142987848873, 228040433172, 996752466294, 221270992631;
  24006564119, -192077139261, 104053082454, 231462912292, 87912976228, 62059704252, -171455265116, -167550603743, 105506853857, -153298995575, 23618053744, 259217658446, 228040433172, 299448286610, 56257859535, 84042437013;
  -859093268630, -1009403210398, -993798824915, 901370055721, 863975674354, -322912794105, -735293982775, 2359267937500, 1059691633217, -208839838641, -685319187547, 2583926407217, 996752466294, 56257859535, 2704017236793, 170153362225;
  -151583384963, -163070824545, 153993870929, 85092938943, 77632719015, -148601449608, 68979730928, -50144827028, 244520726314, 89468467094, 49755524030, -57012664056, 221270992631, 84042437013, 170153362225, 322158661520]

def expanded : Matrix (Fin 18) (Fin 18) ℤ :=
  !![349307630815, 104587680764, 121169509536, -496309596702, 252581500811, -424707328772, -424420264182, -13637588884, 101040546850, -498023993464, -445626428777, -12243525781, 113307184187, -505857833408, -417069535996, -25914491908, -507526438572, -24474637207;
  104587680764, 553379967061, 209764722884, -645003347730, 166888519046, -145483547516, -510895997949, 68464423060, 376232602759, -821600809762, -327882134137, -107189602390, 176426162117, -682559882966, -505728877259, 24006564119, -859093268630, -151583384963;
  121169509536, 209764722884, 662633987933, -764031550790, 218865901299, -566275521986, -167526975570, 91538816388, 230660166551, -740159607964, -573629818314, 120464970228, 401952642018, -1033355314100, -348377658976, -192077139261, -1009403210398, -163070824545;
  -496309596702, -645003347730, -764031550790, 2629176897836, -992841210607, 1037656941361, 1014523296379, 108844812042, -933318457982, 2331872043929, 834090835218, -203599918330, -868434516243, 2536486369587, 803081851591, 35362045398, 2238999655150, -277264545504;
  252581500811, 166888519046, 218865901299, -992841210607, 643385586341, -203420774960, -195710281325, 161946121175, 209713843387, -947415421042, -185344389511, 211800427271, 179351174913, -1039311096859, -171441598302, 104053082454, -993798824915, 153993870929;
  -424707328772, -145483547516, -566275521986, 1037656941361, -203420774960, 1160826438693, 677694968859, 185399366052, -338391753296, 862284090823, 804820260861, 39121844947, -531332827791, 1076835358503, 674253091315, 231462912292, 901370055721, 85092938943;
  -424420264182, -510895997949, -167526975570, 1014523296379, -195710281325, 677694968859, 1147623154609, 192689213820, -513374790602, 1009195060198, 702414482231, 182496319858, -336979957191, 869391273786, 752232089768, 87912976228, 863975674354, 77632719015;
  -13637588884, 68464423060, 91538816388, 108844812042, 161946121175, 185399366052, 192689213820, 310013351574, -125246319095, -91255304547, 50895578994, 99309123972, -130366298805, -122855751258, 61559626970, 62059704252, -322912794105, -148601449608;
  101040546850, 376232602759, 230660166551, -933318457982, 209713843387, -338391753296, -513374790602, -125246319095, 611291541237, -696338698935, -122276050330, 115111321851, 196017683238, -972351096920, -507968197855, -171455265116, -735293982775, 68979730928;
  -498023993464, -821600809762, -740159607964, 2331872043929, -947415421042, 862284090823, 1009195060198, -91255304547, -696338698935, 2454417780114, 1014790018958, 26396200942, -846447047461, 2236967930089, 799221797925, -167550603743, 2359267937500, -50144827028;
  -445626428777, -327882134137, -573629818314, 834090835218, -185344389511, 804820260861, 702414482231, 50895578994, -122276050330, 1014790018958, 1243398067773, 189996346409, -534526847632, 879079344435, 687851732304, 105506853857, 1059691633217, 244520726314;
  -12243525781, -107189602390, 120464970228, -203599918330, 211800427271, 39121844947, 182496319858, 99309123972, 115111321851, 26396200942, 189996346409, 342096000284, -104300838917, -438816544270, 54871431937, -153298995575, -208839838641, 89468467094;
  113307184187, 176426162117, 401952642018, -868434516243, 179351174913, -531332827791, -336979957191, -130366298805, 196017683238, -846447047461, -534526847632, -104300838917, 567381642490, -707378666727, -132160314606, 23618053744, -685319187547, 49755524030;
  -505857833408, -682559882966, -1033355314100, 2536486369587, -1039311096859, 1076835358503, 869391273786, -122855751258, -972351096920, 2236967930089, 879079344435, -438816544270, -707378666727, 2883714376205, 1000693765468, 259217658446, 2583926407217, -57012664056;
  -417069535996, -505728877259, -348377658976, 803081851591, -171441598302, 674253091315, 752232089768, 61559626970, -507968197855, 799221797925, 687851732304, 54871431937, -132160314606, 1000693765468, 1142987848873, 228040433172, 996752466294, 221270992631;
  -25914491908, 24006564119, -192077139261, 35362045398, 104053082454, 231462912292, 87912976228, 62059704252, -171455265116, -167550603743, 105506853857, -153298995575, 23618053744, 259217658446, 228040433172, 299448286610, 56257859535, 84042437013;
  -507526438572, -859093268630, -1009403210398, 2238999655150, -993798824915, 901370055721, 863975674354, -322912794105, -735293982775, 2359267937500, 1059691633217, -208839838641, -685319187547, 2583926407217, 996752466294, 56257859535, 2704017236793, 170153362225;
  -24474637207, -151583384963, -163070824545, -277264545504, 153993870929, 85092938943, 77632719015, -148601449608, 68979730928, -50144827028, 244520726314, 89468467094, 49755524030, -57012664056, 221270992631, 84042437013, 170153362225, 322158661520]

theorem basisRow00 : ∀ j : Fin 16,
    Flag7Data.Block08.basis 0 j = ((basisInt 0 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow01 : ∀ j : Fin 16,
    Flag7Data.Block08.basis 1 j = ((basisInt 1 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow02 : ∀ j : Fin 16,
    Flag7Data.Block08.basis 2 j = ((basisInt 2 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow03 : ∀ j : Fin 16,
    Flag7Data.Block08.basis 3 j = ((basisInt 3 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow04 : ∀ j : Fin 16,
    Flag7Data.Block08.basis 4 j = ((basisInt 4 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow05 : ∀ j : Fin 16,
    Flag7Data.Block08.basis 5 j = ((basisInt 5 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow06 : ∀ j : Fin 16,
    Flag7Data.Block08.basis 6 j = ((basisInt 6 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow07 : ∀ j : Fin 16,
    Flag7Data.Block08.basis 7 j = ((basisInt 7 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow08 : ∀ j : Fin 16,
    Flag7Data.Block08.basis 8 j = ((basisInt 8 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow09 : ∀ j : Fin 16,
    Flag7Data.Block08.basis 9 j = ((basisInt 9 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow10 : ∀ j : Fin 16,
    Flag7Data.Block08.basis 10 j = ((basisInt 10 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow11 : ∀ j : Fin 16,
    Flag7Data.Block08.basis 11 j = ((basisInt 11 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow12 : ∀ j : Fin 16,
    Flag7Data.Block08.basis 12 j = ((basisInt 12 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow13 : ∀ j : Fin 16,
    Flag7Data.Block08.basis 13 j = ((basisInt 13 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow14 : ∀ j : Fin 16,
    Flag7Data.Block08.basis 14 j = ((basisInt 14 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow15 : ∀ j : Fin 16,
    Flag7Data.Block08.basis 15 j = ((basisInt 15 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow16 : ∀ j : Fin 16,
    Flag7Data.Block08.basis 16 j = ((basisInt 16 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow17 : ∀ j : Fin 16,
    Flag7Data.Block08.basis 17 j = ((basisInt 17 j : ℤ) : ℚ) := by decide +kernel

theorem basis_equal : Flag7Data.Block08.basis = basisInt.map (fun z : ℤ => (z : ℚ)) := by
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

theorem productRow00 : ∀ j : Fin 16,
    (basisInt * Flag7Data.Block08.numerator) 0 j = intermediate 0 j := by decide +kernel
theorem productRow01 : ∀ j : Fin 16,
    (basisInt * Flag7Data.Block08.numerator) 1 j = intermediate 1 j := by decide +kernel
theorem productRow02 : ∀ j : Fin 16,
    (basisInt * Flag7Data.Block08.numerator) 2 j = intermediate 2 j := by decide +kernel
theorem productRow03 : ∀ j : Fin 16,
    (basisInt * Flag7Data.Block08.numerator) 3 j = intermediate 3 j := by decide +kernel
theorem productRow04 : ∀ j : Fin 16,
    (basisInt * Flag7Data.Block08.numerator) 4 j = intermediate 4 j := by decide +kernel
theorem productRow05 : ∀ j : Fin 16,
    (basisInt * Flag7Data.Block08.numerator) 5 j = intermediate 5 j := by decide +kernel
theorem productRow06 : ∀ j : Fin 16,
    (basisInt * Flag7Data.Block08.numerator) 6 j = intermediate 6 j := by decide +kernel
theorem productRow07 : ∀ j : Fin 16,
    (basisInt * Flag7Data.Block08.numerator) 7 j = intermediate 7 j := by decide +kernel
theorem productRow08 : ∀ j : Fin 16,
    (basisInt * Flag7Data.Block08.numerator) 8 j = intermediate 8 j := by decide +kernel
theorem productRow09 : ∀ j : Fin 16,
    (basisInt * Flag7Data.Block08.numerator) 9 j = intermediate 9 j := by decide +kernel
theorem productRow10 : ∀ j : Fin 16,
    (basisInt * Flag7Data.Block08.numerator) 10 j = intermediate 10 j := by decide +kernel
theorem productRow11 : ∀ j : Fin 16,
    (basisInt * Flag7Data.Block08.numerator) 11 j = intermediate 11 j := by decide +kernel
theorem productRow12 : ∀ j : Fin 16,
    (basisInt * Flag7Data.Block08.numerator) 12 j = intermediate 12 j := by decide +kernel
theorem productRow13 : ∀ j : Fin 16,
    (basisInt * Flag7Data.Block08.numerator) 13 j = intermediate 13 j := by decide +kernel
theorem productRow14 : ∀ j : Fin 16,
    (basisInt * Flag7Data.Block08.numerator) 14 j = intermediate 14 j := by decide +kernel
theorem productRow15 : ∀ j : Fin 16,
    (basisInt * Flag7Data.Block08.numerator) 15 j = intermediate 15 j := by decide +kernel
theorem productRow16 : ∀ j : Fin 16,
    (basisInt * Flag7Data.Block08.numerator) 16 j = intermediate 16 j := by decide +kernel
theorem productRow17 : ∀ j : Fin 16,
    (basisInt * Flag7Data.Block08.numerator) 17 j = intermediate 17 j := by decide +kernel

theorem intermediate_equal : basisInt * Flag7Data.Block08.numerator = intermediate := by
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
theorem matrix_equal : Flag7Data.Block08.matrix =
    fun i j => ((expanded i j : ℤ) : ℚ) / Flag7Data.Block08.denominator := by
  apply expanded_matrix basisInt Flag7Data.Block08.numerator expanded Flag7Data.Block08.basis
    Flag7Data.Block08.denominator basis_equal
  rw [intermediate_equal, expansion_equal]

end FiniteFlagAlgebra.Flag7Effective.Block08
