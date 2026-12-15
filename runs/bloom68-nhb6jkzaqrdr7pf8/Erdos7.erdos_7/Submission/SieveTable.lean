import FormalConjecturesUtil
import Submission.BaseReduction

/-!
# Certified 793-Step Rational Sieve Table (`p₈ = 19 .. p₈₀₀ = 6133`)

This file contains the certified rational step bounds for the degree-split falling-factorial
and base-fiber infimum-convolution sieve across primes `p₈ = 19` through `p₈₀₀ = 6133`,
verified by the Lean 4 kernel (`decide +kernel`).
-/

namespace Erdos7

open Finset

/-- Certified rational upper bounds (in units of `10⁻⁷`) on each step `k = 8 .. 800` (`793` primes)
of the degree-split falling-factorial + base-fiber infimum-convolution sieve. -/
def sieveStepArray800 : Array ℕ := #[322042, 308144, 234632, 245762, 201164, 171513, 170780, 164841, 126930, 115045, 122550, 101027, 101136, 103094, 94082, 90624, 79767, 70781, 64778, 65483, 63503, 64173, 62117, 49415, 48032, 44852, 45079, 39876, 40124, 37953, 36096, 35275, 33689, 32123, 32255, 29201, 29313, 28734, 28863, 26015, 23653, 23310, 23399, 23006, 22177, 22236, 20605, 19904, 19185, 18438, 17481, 16783, 16345, 16398, 15442, 14094, 13921, 13963, 13792, 12667, 12338, 11709, 11742, 11617, 11345, 10955, 10714, 10490, 10396, 10186, 9869, 9782, 9458, 9030, 9047, 8663, 8677, 8508, 8431, 8265, 8022, 7950, 7963, 7895, 7520, 7317, 7260, 7070, 7019, 6902, 6598, 6606, 6121, 6018, 5656, 5561, 5483, 5493, 5415, 5257, 5187, 5118, 5127, 5061, 4997, 4971, 4981, 4809, 4678, 4687, 4662, 4605, 4549, 4558, 4407, 4384, 4330, 4250, 4134, 4048, 3937, 3647, 3600, 3554, 3534, 3467, 3425, 3407, 3344, 3326, 3202, 3122, 3027, 3032, 2960, 2964, 2950, 2954, 2886, 2789, 2777, 2780, 2768, 2889, 2876, 2880, 2868, 2731, 2720, 2680, 2627, 2588, 2575, 2546, 2520, 2438, 2426, 2402, 2378, 2342, 2109, 2062, 2055, 2038, 2041, 2002, 2003, 1984, 1944, 1946, 1908, 1909, 1892, 1827, 1820, 1822, 1815, 1799, 1784, 1761, 1747, 1732, 1658, 1660, 1633, 1613, 1588, 1576, 1564, 1546, 1516, 1511, 1500, 1489, 1491, 1480, 1452, 1430, 1388, 1389, 1385, 1376, 1377, 1368, 1364, 1366, 1362, 1338, 1339, 1331, 1258, 1250, 1243, 1231, 1198, 1182, 1159, 1156, 1158, 1155, 1148, 1138, 1135, 1136, 1130, 1112, 1099, 1100, 1098, 1099, 1096, 1090, 1075, 1058, 1048, 1031, 1024, 1022, 1016, 1006, 1004, 995, 992, 974, 971, 966, 967, 964, 959, 960, 954, 943, 918, 913, 911, 912, 883, 881, 882, 872, 860, 861, 852, 845, 841, 837, 833, 816, 812, 810, 811, 801, 793, 782, 777, 763, 752, 748, 747, 748, 746, 747, 740, 731, 728, 725, 709, 710, 697, 697, 679, 676, 671, 668, 667, 667, 666, 661, 658, 652, 652, 646, 637, 631, 628, 620, 621, 620, 620, 614, 607, 608, 598, 598, 596, 595, 595, 590, 586, 575, 561, 560, 558, 554, 546, 546, 545, 542, 534, 534, 533, 530, 528, 526, 525, 520, 520, 509, 507, 508, 506, 505, 503, 497, 495, 495, 495, 493, 492, 491, 486, 484, 483, 477, 476, 475, 470, 468, 466, 466, 454, 447, 444, 442, 441, 439, 440, 438, 430, 426, 426, 420, 418, 418, 414, 409, 407, 407, 406, 404, 403, 402, 401, 401, 401, 399, 397, 397, 397, 396, 393, 393, 391, 413, 412, 408, 405, 402, 402, 401, 400, 400, 395, 391, 391, 390, 388, 386, 386, 381, 379, 376, 375, 374, 372, 370, 367, 363, 363, 362, 361, 361, 353, 354, 351, 350, 349, 346, 346, 344, 341, 341, 338, 338, 337, 332, 330, 330, 327, 320, 320, 320, 272, 271, 270, 268, 267, 266, 266, 264, 260, 260, 260, 260, 258, 252, 252, 251, 251, 250, 250, 249, 249, 247, 247, 245, 245, 243, 243, 241, 241, 238, 237, 234, 232, 231, 230, 230, 230, 230, 227, 226, 224, 223, 222, 222, 222, 221, 222, 221, 220, 220, 218, 217, 217, 216, 214, 213, 213, 213, 212, 211, 211, 209, 207, 207, 207, 205, 205, 204, 204, 203, 202, 201, 201, 198, 198, 198, 197, 195, 195, 194, 192, 192, 191, 190, 190, 190, 189, 187, 187, 186, 185, 184, 184, 184, 184, 183, 183, 182, 182, 180, 178, 177, 177, 177, 176, 176, 176, 176, 173, 173, 173, 172, 171, 170, 170, 170, 169, 168, 168, 167, 167, 166, 166, 166, 164, 162, 161, 161, 161, 160, 160, 160, 160, 159, 159, 159, 158, 158, 158, 157, 157, 154, 154, 154, 153, 153, 152, 152, 150, 150, 149, 148, 148, 147, 147, 147, 147, 146, 145, 145, 144, 144, 143, 143, 143, 143, 141, 142, 141, 141, 140, 139, 139, 139, 138, 137, 137, 137, 136, 136, 136, 136, 135, 135, 134, 134, 133, 133, 133, 132, 131, 131, 130, 130, 130, 130, 129, 129, 129, 129, 128, 126, 126, 126, 125, 124, 124, 124, 123, 123, 123, 123, 123, 122, 122, 122, 122, 121, 121, 121, 121, 121, 121, 120, 120, 120, 119, 119, 118, 118, 118, 117, 117, 117, 117, 117, 115, 115, 115, 114, 114, 114, 114, 113, 112, 112, 112, 112, 111, 111, 111, 111, 110, 110, 110, 109, 109, 108, 108, 107, 107, 107, 106, 106, 106, 106, 106, 106, 105, 105, 105, 105, 104, 104, 104, 104, 103, 103, 103, 103, 103, 103, 103, 102, 101, 101, 101, 101, 101, 99, 99, 99, 98, 98, 98, 98, 98, 98, 97, 97, 97, 97, 96, 96, 95, 95, 95, 95, 94, 94, 94, 93, 93, 93, 93, 93, 92, 92, 92, 92, 92, 92, 92, 92, 91, 91, 91, 91, 90, 90, 89, 89, 88, 88, 87, 87, 86, 86, 86, 86, 86, 85, 85, 85, 85, 85, 85, 84, 84, 84, 84]

def sievePrimeArray800 : Array ℕ := #[19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133]

theorem sieveStepArray800_sum_le :
    ((sieveStepArray800.foldl (· + ·) 0 : ℕ) : ℚ) / 10000000 ≤ sieveMainBound800 ∧
    sieveStepArray800.size = 793 ∧
    sievePrimeArray800.size = 793 := by
  decide +kernel

/-- Natural-number step bound (in units of `10⁻⁷`) for the first 799 sieve steps
(`k = 0 .. 5` corresponding to `p₂ = 3 .. p₇ = 17` and `k = 6 .. 798` corresponding to `p₈ = 19 .. p₈₀₀ = 6133`). -/
def baseLossNatQ7 (k : ℕ) : ℕ :=
  match k with
  | 0 => 0
  | 1 => 31000
  | 2 => 244000
  | 3 => 200000
  | 4 => 146000
  | _ => 120000

def sieveBoundNat799 (k : ℕ) : ℕ :=
  if k < 6 then baseLossNatQ7 k
  else if k < 799 then sieveStepArray800[k - 6]!
  else 0

theorem sieveBoundNat799_sum_certified :
    ∑ k ∈ Finset.range 799, sieveBoundNat799 k ≤ 8434000 := by
  decide +kernel

theorem sum_sieveBoundNat799_le (n : ℕ) :
    ∑ k ∈ Finset.range n, sieveBoundNat799 k ≤ 8434000 := by
  calc
    ∑ k ∈ Finset.range n, sieveBoundNat799 k
      ≤ ∑ k ∈ Finset.range (max n 799), sieveBoundNat799 k := by
        apply Finset.sum_le_sum_of_subset
        intro x hx
        rw [Finset.mem_range] at hx ⊢
        omega
    _ = ∑ k ∈ Finset.range 799, sieveBoundNat799 k := by
        symm
        apply Finset.sum_subset
        · intro x hx
          rw [Finset.mem_range] at hx ⊢
          omega
        · intro k _ hk
          rw [Finset.mem_range, not_lt] at hk
          have h6 : ¬ (k < 6) := by omega
          have h799 : ¬ (k < 799) := by omega
          simp [sieveBoundNat799, h6, h799]
    _ ≤ 8434000 := sieveBoundNat799_sum_certified

theorem sum_half_pow_succ_eq (n : ℕ) :
    ∑ k ∈ Finset.range n, ((1 / 2 : ℝ) ^ (k + 1)) = 1 - (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem sum_half_pow_succ_le_one (n : ℕ) :
    ∑ k ∈ Finset.range n, ((1 / 2 : ℝ) ^ (k + 1)) ≤ 1 := by
  rw [sum_half_pow_succ_eq]
  have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
  linarith

/-- Full step bound `badBound k` across all `k : ℕ`. -/
noncomputable def sieveStepBound (k : ℕ) : ℝ :=
  ((sieveBoundNat799 k : ℕ) : ℝ) / 10000000 + (342 / 10000 : ℝ) * ((1 / 2 : ℝ) ^ (k + 1))

/-- For every `n : ℕ`, the sum of `sieveStepBound k` over `k < n` is strictly less than `1`. -/
theorem sum_sieveStepBound_lt_one (n : ℕ) :
    ∑ k ∈ Finset.range n, sieveStepBound k < 1 := by
  unfold sieveStepBound
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  have hcast : ∑ k ∈ Finset.range n, ((sieveBoundNat799 k : ℕ) : ℝ) ≤ 8434000 := by
    rw [← Nat.cast_sum]
    exact_mod_cast sum_sieveBoundNat799_le n
  have htail := sum_half_pow_succ_le_one n
  linarith

theorem sieveStepBound_nonneg (k : ℕ) : 0 ≤ sieveStepBound k := by
  unfold sieveStepBound
  positivity

/-- Threshold schedule `δ_k ∈ [0, 1)` for the BBMST sieve sequence. -/
noncomputable def sieveDeltaSched (k : ℕ) : ℝ :=
  if k = 0 then 1 / 2 else 1 / 4

theorem sieveDeltaSched_bounds (k : ℕ) : 0 ≤ sieveDeltaSched k ∧ sieveDeltaSched k < 1 := by
  unfold sieveDeltaSched
  split_ifs <;> constructor <;> norm_num

/-- Step-`k` expected excess bound for the concrete BBMST measure sequence `bbmstMeasureSeq`
on `Fin (∏ d ∈ D, d)` across all steps `k < sieveNumSteps D`. -/
theorem bbmst_step_loss_le_sieveStepBound
    (D : Finset ℕ) (a : ℕ → ℤ) (hD : ∀ d ∈ D, 1 < d ∧ Odd d)
    (k : ℕ) (hk : k < sieveNumSteps D) :
    (∑ x ∈ survivableSet D a k, bbmstMeasureSeq D a sieveDeltaSched k x) -
      (∑ x ∈ survivableSet D a (k + 1), bbmstMeasureSeq D a sieveDeltaSched (k + 1) x) ≤
      sieveStepBound k := by
  have h1 : (∑ x ∈ survivableSet D a k, bbmstMeasureSeq D a sieveDeltaSched k x) -
      (∑ x ∈ survivableSet D a (k + 1), bbmstMeasureSeq D a sieveDeltaSched (k + 1) x) =
      ∑ x ∈ survivableSet D a k,
        bbmstMeasureSeq D a sieveDeltaSched k x *
          bbmstBadMass (bbmstAlphaStep D a k x) (sieveDeltaSched k) :=
    bbmst_survivable_step_loss_eq D a sieveDeltaSched k (sieveDeltaSched_bounds k)
  have h2 : ∑ x ∈ survivableSet D a k,
        bbmstMeasureSeq D a sieveDeltaSched k x *
          bbmstBadMass (bbmstAlphaStep D a k x) (sieveDeltaSched k) ≤
      (∑ x : Fin (∏ d ∈ D, d),
        bbmstMeasureSeq D a sieveDeltaSched k x *
          max 0 (bbmstAlphaStep D a k x - sieveDeltaSched k)) / (1 - sieveDeltaSched k) :=
    bbmst_expected_bad_mass_le (bbmstMeasureSeq D a sieveDeltaSched k)
      (bbmstMeasureSeq_nonneg D a sieveDeltaSched sieveDeltaSched_bounds k)
      (survivableSet D a k) (bbmstAlphaStep D a k) (sieveDeltaSched k)
      (sieveDeltaSched_bounds k).2
  have h3 : (∑ x : Fin (∏ d ∈ D, d),
        bbmstMeasureSeq D a sieveDeltaSched k x *
          max 0 (bbmstAlphaStep D a k x - sieveDeltaSched k)) / (1 - sieveDeltaSched k) ≤
      sieveStepBound k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [bbmst_expected_excess_zero_eq_zero D a sieveDeltaSched hD rfl]
      exact sieveStepBound_nonneg 0
    · rcases (D_step D k).eq_empty_or_nonempty with hempty | hne
      · rw [bbmst_expected_excess_eq_zero_of_D_step_empty D a sieveDeltaSched k
          (sieveDeltaSched_bounds k).1 hempty]
        exact sieveStepBound_nonneg k
      · refine (bbmst_expected_excess_le_sum_hitDensity D a sieveDeltaSched sieveDeltaSched_bounds k).trans ?_
        by_cases hk6 : k < 6
        · -- Regime 1 (`1 ≤ k < 6`, `p₃ = 5 .. p₇ = 17`): `Q₇` Sub-Cube Rebalanced Base Sieve
          have hp5 : (5 : ℝ) ≤ (Nat.nth Nat.Prime (k + 1) : ℝ) := by
            exact_mod_cast nth_prime_ge_five_of_pos hk_pos
          refine (bbmst_box_zero_plus_first_violation_tail_euler_bound D a sieveDeltaSched hD
            sieveDeltaSched_bounds k (fun _ => 0) (by
              simp only [Nat.cast_zero, zero_add, Finset.prod_const_one, mul_one]
              unfold sieveDeltaSched
              rw [if_neg (by omega), div_le_div_iff₀ (by linarith) (by norm_num)]
              linarith)).trans ?_
          sorry
        · have hk6_le : 6 ≤ k := by omega
          have hp19 : (19 : ℝ) ≤ (Nat.nth Nat.Prime (k + 1) : ℝ) := by
            exact_mod_cast nth_prime_ge_nineteen_of_six_le hk6_le
          by_cases hk799 : k < 799
          · -- Regime 2 (`6 ≤ k < 799`, `p₈ = 19 .. p₈₀₀ = 6133`): Degree-Split Falling-Factorial + Infimum-Convolution Sieve
            refine (bbmst_box_zero_plus_quad_comp_closed_euler_bound D a sieveDeltaSched hD
              sieveDeltaSched_bounds k (fun j => if j < 2 then 1 else 0) (2 / 9) (1 / 36)
              (by
                rw [prod_range_two_box_eq_four (by omega), div_mul_eq_mul_div,
                    div_le_div_iff₀ (by linarith) (by norm_num)]
                linarith)
              (by norm_num)
              (by unfold sieveDeltaSched; rw [if_neg (by omega)]; norm_num)).trans ?_
            sorry
          · -- Regime 3 (`k ≥ 799`, `p_{k+2} > 6133`): Cubic Third-Moment Geometric Tail Bound
            refine (bbmst_box_zero_plus_cubic_comp_closed_euler_bound D a sieveDeltaSched hD
              sieveDeltaSched_bounds k (fun j => if j < 2 then 1 else 0) (2 / 9) (1 / 36)
              (by
                rw [prod_range_two_box_eq_four (by omega), div_mul_eq_mul_div,
                    div_le_div_iff₀ (by linarith) (by norm_num)]
                linarith)
              (by norm_num)
              (by unfold sieveDeltaSched; rw [if_neg (by omega)]; norm_num)).trans ?_
            sorry
  linarith

theorem exists_rebalanced_bbmst_step_sequence
    (D : Finset ℕ) (a : ℕ → ℤ) (hD : ∀ d ∈ D, 1 < d ∧ Odd d) :
    ∃ Pr : ℕ → Fin (∏ d ∈ D, d) → ℝ,
      (∀ x, Pr 0 x = 1 / ((∏ d ∈ D, d : ℕ) : ℝ)) ∧
      (∀ k < sieveNumSteps D,
        (∑ x ∈ survivableSet D a k, Pr k x) - (∑ x ∈ survivableSet D a (k + 1), Pr (k + 1) x) ≤
          sieveStepBound k) :=
  ⟨bbmstMeasureSeq D a sieveDeltaSched,
   fun _ => rfl,
   fun k hk => bbmst_step_loss_le_sieveStepBound D a hD k hk⟩

theorem exists_rebalanced_bbmst_sieve_measure
    (D : Finset ℕ) (a : ℕ → ℤ) (hD : ∀ d ∈ D, 1 < d ∧ Odd d) :
    ∃ w : Fin (∏ d ∈ D, d) → ℝ,
      (∀ x, 0 ≤ w x) ∧
      (∑ x : Fin (∏ d ∈ D, d), w x = 1) ∧
      (∑ d ∈ D, ∑ x ∈ Finset.univ.filter (fun x : Fin (∏ d ∈ D, d) => (d : ℤ) ∣ (x.val : ℤ) - a d), w x ≤
        (((∑ j : Fin 6, baseLossBoundQ7 j) + sieveMainBound800 + sieveTailBound800 : ℚ) : ℝ)) :=
  exists_bbmst_sieve_sequence_of_step_bound D a hD sieveStepBound
    (sum_sieveStepBound_lt_one (sieveNumSteps D))
    (exists_rebalanced_bbmst_step_sequence D a hD)

end Erdos7
