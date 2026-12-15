import Submission.AgentAK_LimStages

/-!
# Coherence of the real-log digit tower

The radix-block words really are prefixes of the same fractional real
logarithm at every stage.  This is necessary for controlling mixed-stage
collisions; it is not a collision-count estimate.
-/

open AgentAK

namespace AgentAKLim

noncomputable section

/-- The product of the first `t` reversed radices is the low-bit modulus
corresponding to the final `t` blocks. -/
theorem reversedRealRadix_weight (j t : ℕ) (ht : t ≤ j) :
    AgentP.sourceWeight (reversedRealRadix j) t =
      2^(precisionExponent j-precisionExponent (j-t)) := by
  induction t with
  | zero => simp [AgentP.sourceWeight]
  | succ t ih =>
    have ht0 : t ≤ j := by omega
    have hts : t+1 ≤ j := by omega
    have hprev := ih ht0
    have hidx : j-1-t = j-(t+1) := by omega
    have hab : j-(t+1)+1 = j-t := by omega
    have ha : j-t ≤ j := Nat.sub_le _ _
    have hb : j-(t+1) ≤ j-t := by omega
    have ha2 := precisionExponent_strictMono.monotone ha
    have hb2 := precisionExponent_strictMono.monotone hb
    have hsuba := Nat.sub_add_cancel ha2
    have hsubb : precisionExponent j - precisionExponent (j-(t+1)) +
        precisionExponent (j-(t+1)) = precisionExponent j :=
      Nat.sub_add_cancel (hb2.trans ha2)
    have hexp : precisionExponent j-precisionExponent (j-(t+1)) =
        (precisionExponent j-precisionExponent (j-t)) +
          (precisionExponent (j-t)-precisionExponent (j-(t+1))) := by omega
    rw [AgentP.sourceWeight, Finset.prod_range_succ]
    change AgentP.sourceWeight (reversedRealRadix j) t *
      realRadix (j-1-t) = 2^(precisionExponent j-precisionExponent (j-(t+1)))
    rw [hprev, hidx]
    unfold realRadix realWidth
    rw [hab, ← pow_add, hexp]

/-- Each digit of a long word depends only on the common real prefix at
that digit's precision, not on the long word's stage index. -/
theorem realLogDigit_eq_common_prefix (α : ℝ) (j p t : ℕ) (ht : t < j) :
    realLogDigit α j p t = circularLogPrefix (realPrecision (t+1)) α p % realRadix t := by
  have hidx : j-(j-1-t) = t+1 := by omega
  have hidx' : j-1-(j-1-t) = t := by omega
  have hw := reversedRealRadix_weight j (j-1-t) (by omega)
  rw [hidx] at hw
  have hpow_le : precisionExponent (t+1) ≤ precisionExponent j :=
    precisionExponent_strictMono.monotone (by omega)
  have hsub : precisionExponent j-precisionExponent (t+1)+precisionExponent (t+1) =
      precisionExponent j := Nat.sub_add_cancel hpow_le
  let D := 2^(precisionExponent j-precisionExponent (t+1))
  have hD : D ≠ 0 := by dsimp [D]; positivity
  have hprec : realPrecision j = realPrecision (t+1) * D := by
    dsimp [realPrecision, D]
    rw [← pow_add]
    congr 1
    omega
  have hprefix : circularLogPrefix (realPrecision j) α p / D =
      circularLogPrefix (realPrecision (t+1)) α p := by
    unfold circularLogPrefix
    rw [hprec]
    simp only [Nat.cast_mul]
    have hf : (realPrecision (t+1) : ℝ) * (D : ℝ) *
        Int.fract (α * Real.log p) =
        ((realPrecision (t+1) : ℝ) * Int.fract (α * Real.log p)) * D := by ring
    rw [hf]
    exact Nat.mul_cast_floor_div_cancel hD _
  unfold realLogDigit
  rw [if_pos ht]
  unfold AgentP.sourceDigit
  rw [hw]
  simp only [reversedRealRadix, hidx']
  change circularLogPrefix (realPrecision j) α p / D % realRadix t = _
  rw [hprefix]

/-- All shared digit blocks are *literally equal* at all stages using the
same slope and prime label. -/
theorem realLogDigit_coherent (α : ℝ) (i j p t : ℕ)
    (ht : t < i) (hij : i ≤ j) :
    realLogDigit α i p t = realLogDigit α j p t := by
  rw [realLogDigit_eq_common_prefix α i p t ht,
    realLogDigit_eq_common_prefix α j p t (by omega)]

/-- A mixed two-sum equality forces every active low block sum to match,
and forces each high-only suffix digit to match. -/
theorem realLog_mixed_digit_reflection (α : ℝ) (i j p q r s : ℕ) (hij : i < j)
    (heq : AgentP.markedCode realRadix (realLogDigit α j p) j +
        AgentP.markedCode realRadix (realLogDigit α i r) i =
      AgentP.markedCode realRadix (realLogDigit α j q) j +
        AgentP.markedCode realRadix (realLogDigit α i s) i) :
    (∀ t < i, realLogDigit α j p t + realLogDigit α i r t =
      realLogDigit α j q t + realLogDigit α i s t) ∧
    (∀ t, i ≤ t → t < j → realLogDigit α j p t = realLogDigit α j q t) := by
  let B := realRadix
  let qrad : ℕ → ℕ := fun t => 2*B t
  let wp := AgentP.markedWord B (realLogDigit α j p) j
  let wq := AgentP.markedWord B (realLogDigit α j q) j
  let wr := AgentP.markedWord B (realLogDigit α i r) i
  let ws := AgentP.markedWord B (realLogDigit α i s) i
  have hB (t : ℕ) : 0 < B t := by unfold B realRadix; positivity
  have hpad (d : ℕ → ℕ) : AgentM.guardPack j qrad (AgentP.markedWord B d i) =
      AgentP.markedCode B d i := by
    unfold AgentP.markedCode
    apply AgentP.guardPack_trailing_zero j i _ _ (le_of_lt hij)
    intro t ht
    simp [AgentP.markedWord, AgentP.markedDigit, Nat.not_lt_of_ge ht]
  have hfull : AgentM.guardPack j qrad wp + AgentM.guardPack j qrad wr =
      AgentM.guardPack j qrad wq + AgentM.guardPack j qrad ws := by
    change AgentP.markedCode B (realLogDigit α j p) j +
        AgentM.guardPack j qrad (AgentP.markedWord B (realLogDigit α i r) i) =
      AgentP.markedCode B (realLogDigit α j q) j +
        AgentM.guardPack j qrad (AgentP.markedWord B (realLogDigit α i s) i)
    rw [hpad, hpad]
    exact heq
  have hword (k x t : ℕ) : AgentP.markedWord B (realLogDigit α k x) k t < qrad t := by
    exact AgentP.markedWord_lt B (realLogDigit α k x) k t (hB t) (realLogDigit_lt α k x t)
  have hdigit := AgentM.guardPack_sum_reflects j qrad wp wr wq ws
    (by intro t ht; dsimp [qrad]; have := hB t; omega)
    (by intro t ht; exact hword j p t)
    (by intro t ht; exact hword i r t)
    (by intro t ht; exact hword j q t)
    (by intro t ht; exact hword i s t) hfull
  constructor
  · intro t ht
    have hjt : t < j := by omega
    have hh := hdigit t hjt
    simp only [wp, wr, wq, ws, AgentP.markedWord, AgentP.markedDigit,
      ht, hjt, decide_true, ↓reduceIte] at hh
    omega
  · intro t hit htj
    have hti : ¬t < i := by omega
    have hh := hdigit t htj
    simp only [wp, wr, wq, ws, AgentP.markedWord, AgentP.markedDigit,
      hti, htj, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, add_zero] at hh
    omega

/-- A mixed collision has an exact two-sum collision between the four
*lower-precision* ordinary circular log prefixes. -/
theorem realLog_mixed_prefix_reflection (α : ℝ) (i j p q r s : ℕ) (hij : i < j)
    (heq : AgentP.markedCode realRadix (realLogDigit α j p) j +
        AgentP.markedCode realRadix (realLogDigit α i r) i =
      AgentP.markedCode realRadix (realLogDigit α j q) j +
        AgentP.markedCode realRadix (realLogDigit α i s) i) :
    circularLogPrefix (realPrecision i) α p + circularLogPrefix (realPrecision i) α r =
      circularLogPrefix (realPrecision i) α q + circularLogPrefix (realPrecision i) α s := by
  have hd := (realLog_mixed_digit_reflection α i j p q r s hij heq).1
  have hsum : (∑ t ∈ Finset.range i, realLogWeight i t * realLogDigit α i p t) +
      (∑ t ∈ Finset.range i, realLogWeight i t * realLogDigit α i r t) =
    (∑ t ∈ Finset.range i, realLogWeight i t * realLogDigit α i q t) +
      (∑ t ∈ Finset.range i, realLogWeight i t * realLogDigit α i s t) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    have ht' := Finset.mem_range.mp ht
    have hp := realLogDigit_coherent α i j p t ht' (le_of_lt hij)
    have hq := realLogDigit_coherent α i j q t ht' (le_of_lt hij)
    have hh := hd t ht'
    rw [← hp, ← hq] at hh
    nlinarith
  simpa only [realLogDigit_reconstruct] using hsum

/-- The tail modulus is the ratio of long to short real-log precision. -/
def realTailModulus (i j : ℕ) : ℕ := 2^(precisionExponent j-precisionExponent i)

theorem realPrecision_mul_tail (i j : ℕ) (hij : i ≤ j) :
    realPrecision j = realPrecision i * realTailModulus i j := by
  have hpow := precisionExponent_strictMono.monotone hij
  have hsub : precisionExponent j-precisionExponent i+precisionExponent i =
      precisionExponent j := Nat.sub_add_cancel hpow
  unfold realPrecision realTailModulus
  rw [← pow_add]
  congr 1
  omega

/-- Equal high-only marked blocks imply equality of the low-order tail
residues of the full rounded high-stage log prefixes. -/
theorem realLog_mixed_suffix_remainder (α : ℝ) (i j p q r s : ℕ) (hij : i < j)
    (heq : AgentP.markedCode realRadix (realLogDigit α j p) j +
        AgentP.markedCode realRadix (realLogDigit α i r) i =
      AgentP.markedCode realRadix (realLogDigit α j q) j +
        AgentP.markedCode realRadix (realLogDigit α i s) i) :
    circularLogPrefix (realPrecision j) α p % realTailModulus i j =
      circularLogPrefix (realPrecision j) α q % realTailModulus i j := by
  let B := reversedRealRadix j
  let x := circularLogPrefix (realPrecision j) α p
  let y := circularLogPrefix (realPrecision j) α q
  have hd := (realLog_mixed_digit_reflection α i j p q r s hij heq).2
  have heach : ∀ t < j-i, AgentP.sourceDigit B x t = AgentP.sourceDigit B y t := by
    intro t ht
    let u := j-1-t
    have huj : u < j := by dsimp [u]; omega
    have hui : i ≤ u := by dsimp [u]; omega
    have hrefl : j-1-u = t := by dsimp [u]; omega
    have hh := hd u hui huj
    simp only [realLogDigit, if_pos huj, hrefl] at hh
    exact hh
  have hsum : (∑ t ∈ Finset.range (j-i), AgentP.sourceWeight B t * AgentP.sourceDigit B x t) =
      (∑ t ∈ Finset.range (j-i), AgentP.sourceWeight B t * AgentP.sourceDigit B y t) := by
    apply Finset.sum_congr rfl
    intro t ht
    rw [heach t (Finset.mem_range.mp ht)]
  rw [AgentP.sourceDigit_reconstruct, AgentP.sourceDigit_reconstruct] at hsum
  have hjsub : j-(j-i) = i := by omega
  have hweight := reversedRealRadix_weight j (j-i) (by omega)
  rw [hjsub] at hweight
  change AgentP.sourceWeight B (j-i) = realTailModulus i j at hweight
  rw [hweight] at hsum
  exact hsum

/-- If two rounded real numbers have the same remainder modulo `D`, their
underlying values differ by an integer up to `1/D`. -/
theorem equal_floor_remainders_near_integer (T D : ℕ) (u v : ℝ)
    (hD : 0 < D) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hrem : ⌊((T*D : ℕ) : ℝ)*u⌋₊ % D = ⌊((T*D : ℕ) : ℝ)*v⌋₊ % D) :
    ∃ k : ℤ, |(T : ℝ)*(u-v) - (k : ℝ)| < 1/(D : ℝ) := by
  let x : ℕ := ⌊((T*D : ℕ) : ℝ)*u⌋₊
  let y : ℕ := ⌊((T*D : ℕ) : ℝ)*v⌋₊
  let k : ℤ := (x/D : ℕ) - (y/D : ℕ)
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hXu : 0 ≤ ((T*D : ℕ) : ℝ)*u := by positivity
  have hYv : 0 ≤ ((T*D : ℕ) : ℝ)*v := by positivity
  have hxlo : (x : ℝ) ≤ ((T*D : ℕ) : ℝ)*u := Nat.floor_le hXu
  have hylo : (y : ℝ) ≤ ((T*D : ℕ) : ℝ)*v := Nat.floor_le hYv
  have hxhi : ((T*D : ℕ) : ℝ)*u < (x : ℝ)+1 := Nat.lt_floor_add_one _
  have hyhi : ((T*D : ℕ) : ℝ)*v < (y : ℝ)+1 := Nat.lt_floor_add_one _
  have hxid : (x : ℝ) = (x/D : ℕ)*(D : ℝ) + (x%D : ℕ) := by
    have hh : x = (x/D)*D+x%D := by
      simpa only [Nat.mul_comm, Nat.add_comm] using (Nat.mod_add_div x D).symm
    exact_mod_cast hh
  have hyid : (y : ℝ) = (y/D : ℕ)*(D : ℝ) + (y%D : ℕ) := by
    have hh : y = (y/D)*D+y%D := by
      simpa only [Nat.mul_comm, Nat.add_comm] using (Nat.mod_add_div y D).symm
    exact_mod_cast hh
  have hremR : ((x%D : ℕ) : ℝ) = (y%D : ℕ) := by exact_mod_cast hrem
  have herr : -1 < ((T : ℝ)*(D : ℝ))*(u-v)-((x : ℝ)-(y : ℝ)) ∧
      ((T : ℝ)*(D : ℝ))*(u-v)-((x : ℝ)-(y : ℝ)) < 1 := by
    push_cast at hxlo hylo hxhi hyhi
    constructor <;> nlinarith only [hxlo,hylo,hxhi,hyhi]
  have hrewrite : (D : ℝ)*((T : ℝ)*(u-v)-(k : ℝ)) =
      ((T : ℝ)*(D : ℝ))*(u-v)-((x : ℝ)-(y : ℝ)) := by
    simp only [k, Int.cast_sub, Int.cast_natCast]
    nlinarith only [hxid, hyid, hremR]
  refine ⟨k, abs_lt.mpr ⟨?_, ?_⟩⟩
  · have hh : -(1 : ℝ)/(D : ℝ) < (T : ℝ)*(u-v)-(k : ℝ) :=
      (div_lt_iff₀ hDr).2 (by rw [← hrewrite] at herr; nlinarith only [herr.1])
    simpa only [neg_div] using hh
  · exact (lt_div_iff₀ hDr).2 (by rw [← hrewrite] at herr; nlinarith only [herr.2])

/-- The second necessary mixed-collision certificate: the scaled high-log
difference lies within one tail cell of an integer. -/
theorem realLog_mixed_suffix_near_integer (α : ℝ) (i j p q r s : ℕ) (hij : i < j)
    (heq : AgentP.markedCode realRadix (realLogDigit α j p) j +
        AgentP.markedCode realRadix (realLogDigit α i r) i =
      AgentP.markedCode realRadix (realLogDigit α j q) j +
        AgentP.markedCode realRadix (realLogDigit α i s) i) :
    ∃ k : ℤ, |(realPrecision i : ℝ)*α*(Real.log (p : ℝ)-Real.log (q : ℝ)) - k| <
      1/(realTailModulus i j : ℝ) := by
  let T := realPrecision i
  let D := realTailModulus i j
  let u := Int.fract (α * Real.log (p : ℝ))
  let v := Int.fract (α * Real.log (q : ℝ))
  have hD : 0 < D := by dsimp [D, realTailModulus]; positivity
  have htj : realPrecision j = T*D := realPrecision_mul_tail i j (le_of_lt hij)
  have hrem := realLog_mixed_suffix_remainder α i j p q r s hij heq
  rw [htj] at hrem
  change ⌊((T*D : ℕ) : ℝ)*u⌋₊ % D = ⌊((T*D : ℕ) : ℝ)*v⌋₊ % D at hrem
  obtain ⟨k, hk⟩ := equal_floor_remainders_near_integer T D u v hD
    (Int.fract_nonneg _) (Int.fract_nonneg _) hrem
  let K : ℤ := k + (T : ℤ) * (⌊α * Real.log (p : ℝ)⌋ - ⌊α * Real.log (q : ℝ)⌋)
  refine ⟨K, ?_⟩
  have hre : (T : ℝ)*α*(Real.log (p : ℝ)-Real.log (q : ℝ)) - (K : ℝ) =
      (T : ℝ)*(u-v)-(k : ℝ) := by
    simp only [K, u, v, Int.fract, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
    ring
  rw [hre]
  exact hk

#print axioms reversedRealRadix_weight
#print axioms realLogDigit_eq_common_prefix
#print axioms realLogDigit_coherent
#print axioms realLog_mixed_digit_reflection
#print axioms realLog_mixed_prefix_reflection
#print axioms realPrecision_mul_tail
#print axioms realLog_mixed_suffix_remainder
#print axioms equal_floor_remainders_near_integer
#print axioms realLog_mixed_suffix_near_integer

end

end AgentAKLim
