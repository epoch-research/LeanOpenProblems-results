import Submission.Ostmann97.PrimeTrial
import Submission.Ostmann97.Partial
import Mathlib.Tactic.Sat.FromLRAT

/-! Finite primality and candidate tables for the 97-threshold instance.
Their contents are proved by kernel reduction, not trusted as labels. -/
open scoped Pointwise
namespace Ostmann97
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def targets : List ℕ := [97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 311, 313, 317, 337, 347, 349, 353, 359, 379, 383, 389, 397, 401, 409, 419, 431, 439, 443, 449, 461, 467, 479, 499, 503, 509, 521, 523, 557, 563, 571, 593, 601, 607, 619, 631, 641, 647, 653, 677, 727, 743, 769, 829, 857, 881, 947, 953, 977, 997, 1063, 1117, 1187, 1231, 1249, 1289, 1373, 1399, 1487, 1499]
def candidatesB : List ℕ := [1, 5, 7, 11, 13, 17, 19, 23, 25, 29, 31, 35, 37, 41, 43, 47, 49, 53, 55, 59, 61, 65, 67, 71, 73, 77, 79, 83, 85, 89, 91, 95, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499]

def primeMask : ℕ := 2873456621158470248420325497734052061775652866214869731355482033387147280453793396938632060838407782449334709911297626627588478963434863673576254035182727907151473265784315669209811419740889829865191391892063655124983058104198986654381102198533032780645795628396871239826455004794434054134647047387339524657179283852425533779835234777119470408152760918671005067654942790571436188697988621001202576785034493257727614936682896712721640233028694508859560912143248587599414461658683207248603567222575135386786528636762357762564295497882886064451247818518670260162649295032755404714817101321602404051429545564924856649919296471248579904985166450482275474906805878471357687865356819969719653998141841517069204645792530320293175027813298175065650860328956956383894269424144867892882552349897370261283095720868819320256941965738068070777538496045339851436334907910235517411004918648960968222825587026092
def primeFlag (n : ℕ) : Bool := primeMask.testBit n

theorem checked_trial_table : ∀ n : Fin 2998,
    primeFlag n.val = OstmannPrimeTrial.trialPrime 55 n.val := by
  decide

theorem checked_primeMask (n : Fin 2998) : primeFlag n.val = decide n.val.Prime := by
  rw [checked_trial_table n]
  have htest := OstmannPrimeTrial.trialPrime_correct 55 n.val (by have := n.isLt; omega)
  by_cases hp : n.val.Prime
  · have ht := htest.mpr hp
    simp [ht, hp]
  · have ht : OstmannPrimeTrial.trialPrime 55 n.val = false := by
      cases h : OstmannPrimeTrial.trialPrime 55 n.val with
      | false => rfl
      | true => exact False.elim (hp (htest.mp h))
    simp [ht, hp]

theorem checked_targets_table : targets.all
    (fun p => decide (97 ≤ p ∧ p ≤ 1499) && primeFlag p) = true := by
  decide

theorem checked_targets : targets.all (fun p => decide (97 ≤ p ∧ p ≤ 1499 ∧ p.Prime)) = true := by
  apply List.all_eq_true.mpr
  intro p hp
  have ht := (List.all_eq_true.mp checked_targets_table) p hp
  have ht' : decide (97 ≤ p ∧ p ≤ 1499) = true ∧ primeFlag p = true := by
    simpa only [Bool.and_eq_true] using ht
  have hb : 97 ≤ p ∧ p ≤ 1499 := of_decide_eq_true ht'.1
  have hf := checked_primeMask ⟨p, by omega⟩
  have pp : p.Prime := of_decide_eq_true (hf.symm.trans ht'.2)
  exact decide_eq_true ⟨hb.1, hb.2, pp⟩

theorem checked_candidates : candidatesB.all (fun b => decide (b < 1500 ∧ b % 2 = 1)) = true := by
  decide

theorem checked_candidate_table : ∀ b : Fin 1500,
    (b.val % 2 = 1 ∧ b.val % 3 ≠ 0 ∧ (b.val < 97 ∨ primeFlag b.val = true)) →
      b.val ∈ candidatesB := by
  decide

theorem checked_candidates_complete (b : Fin 1500) :
    (b.val % 2 = 1 ∧ b.val % 3 ≠ 0 ∧ (b.val < 97 ∨ b.val.Prime)) →
      b.val ∈ candidatesB := by
  intro ⟨hodd, hthree, hprime⟩
  apply checked_candidate_table b
  refine ⟨hodd, hthree, ?_⟩
  rcases hprime with hsmall | hp
  · exact Or.inl hsmall
  · right
    have hp' := checked_primeMask ⟨b.val, by have := b.isLt; omega⟩
    simpa [hp] using hp'

#print axioms checked_primeMask
#print axioms checked_targets
#print axioms checked_candidates
#print axioms checked_candidates_complete
end Ostmann97
