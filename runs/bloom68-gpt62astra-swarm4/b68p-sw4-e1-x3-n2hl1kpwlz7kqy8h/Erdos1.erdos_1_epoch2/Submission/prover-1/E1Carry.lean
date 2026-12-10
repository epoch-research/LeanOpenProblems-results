import Submission.E1Defs

/-!
# Uniqueness from the cyclic carry equation

The Horner tails of the differences `U (j+1) - V j` give integer carries.
Radix separation kills all but the initial carry, and contraction around the
cycle kills that one as well.
-/

namespace SumDistinctCycle
open Finset

/-- The next `n` differences, starting at `j`, in Horner form. -/
private def horner (R : ℕ → ℕ) (D : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | n+1, j => D j + (R (j+1) : ℤ) * horner R D n (j+1)

/-- Scaled tails telescope against the summands of the original equation. -/
private theorem radix_tails (m : ℕ) (R : ℕ → ℕ) (U V : ℕ → ℤ) :
    ∃ T : ℕ → ℤ, T m = 0 ∧
      (∀ j < m, T j = U (j+1) - V j + (R (j+1) : ℤ) * T (j+1)) ∧
      (∑ j ∈ range m, ((scale R j : ℤ) * U j - (scale R (j+1) : ℤ) * V j)) +
        (scale R m : ℤ) * U m = U 0 + (R 0 : ℤ) * T 0 := by
  let T (j : ℕ) := horner R (fun i => U (i+1) - V i) (m-j) j
  have hend : T m = 0 := by simp [T, horner]
  have hrec (j : ℕ) (hj : j < m) : T j = U (j+1) - V j + (R (j+1) : ℤ) * T (j+1) := by
    dsimp only [T]
    rw [show m-j = (m-(j+1))+1 by omega, horner]
  have hsum (j : ℕ) (hj : j ≤ m) :
      (∑ i ∈ range j, ((scale R i : ℤ) * U i - (scale R (i+1) : ℤ) * V i)) +
        (scale R j : ℤ) * U j + (scale R (j+1) : ℤ) * T j = U 0 + (R 0 : ℤ) * T 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← ih (by omega), hrec j (by omega), sum_range_succ, scale_succ R (j+1), Nat.cast_mul]
      ring
  refine ⟨T, hend, hrec, ?_⟩
  simpa only [hend, mul_zero, add_zero] using hsum m le_rfl

private theorem carry_abs {M R : ℕ} (hM : 2 ≤ M) {u v h : ℤ}
    (he : u + ((M : ℤ) - 1) * v = (R : ℤ) * h) :
    (R : ℤ) * |h| ≤ |u| + (M : ℤ) * |v| := by
  have hK : 0 ≤ (M : ℤ) - 1 := by omega
  calc
    (R : ℤ) * |h| = |(R : ℤ) * h| := by rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg R)]
    _ = |u + ((M : ℤ) - 1) * v| := by rw [he]
    _ ≤ |u| + |((M : ℤ) - 1) * v| := abs_add_le ..
    _ ≤ |u| + (M : ℤ) * |v| := by
      rw [abs_mul, abs_of_nonneg hK]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by omega) (abs_nonneg v)) _

/-- A coarse bound suffices to fit the first carry inside the next radix. -/
private theorem initial_carry_bound {M : ℕ} (p : Params M) {h u v : ℤ}
    (hu : |u| < (2 : ℤ)^(p.L 0)) (hv : |v| < (2 : ℤ)^(p.L p.m))
    (ha : (p.R 0 : ℤ) * |h| ≤ |u| + (M : ℤ) * |v|) :
    |h| ≤ ((M : ℤ) + 1) * (2 : ℤ)^(p.L 0) := by
  let B := (2 : ℤ)^(p.L 0)
  have hB : 0 < B := by dsimp [B]; positivity
  have he : (2 : ℤ)^(p.L p.m) ≤ B^2 := by dsimp only [B]; exact_mod_cast p.hend
  have hR : 3*B + (M : ℤ) ≤ p.R 0 := by dsimp only [B]; exact_mod_cast p.hfirst
  have hBR : B ≤ (p.R 0 : ℤ) := by omega
  apply (mul_le_mul_iff_right₀ hB).mp
  calc
    B * |h| ≤ (p.R 0 : ℤ) * |h| := mul_le_mul_of_nonneg_right hBR (abs_nonneg h)
    _ ≤ |u| + (M : ℤ) * |v| := ha
    _ ≤ B + (M : ℤ) * B^2 := add_le_add hu.le
      (mul_le_mul_of_nonneg_left (hv.le.trans he) (Int.natCast_nonneg M))
    _ ≤ B * (((M : ℤ) + 1) * B) := by
      nlinarith only [mul_nonneg hB.le (show 0 ≤ B-1 by omega)]

/-- A nonzero integer multiple of `r` cannot have magnitude less than `r`. -/
private theorem small_multiple {r : ℕ} {z : ℤ} (hlt : |(r : ℤ) * z| < r) : z = 0 := by
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg r)] at hlt
  by_contra hn
  have hpos := abs_pos.mpr hn
  have hone : (1 : ℤ) ≤ |z| := by omega
  linarith only [hlt, mul_le_mul_of_nonneg_left hone (Int.natCast_nonneg r)]

private theorem decode_carry {M : ℕ} (hM : 2 ≤ M) (p : Params M) (U V : ℕ → ℤ)
    (hb : ∀ j ≤ p.m, |U j| < (2 : ℤ)^(p.L j) ∧ |V j| < (2 : ℤ)^(p.L j))
    (heq : (∑ j ∈ range p.m, ((scale p.R j : ℤ)*U j - (scale p.R (j+1) : ℤ)*V j)) +
      (scale p.R p.m : ℤ)*U p.m + ((M : ℤ)-1)*V p.m = 0) :
    ∃ h : ℤ, U 0 + ((M : ℤ)-1)*V p.m = (p.R 0 : ℤ)*h ∧
      ∀ j < p.m, U (j+1) = V j - (if j = 0 then h else 0) := by
  obtain ⟨T, hend, hrec, hsum⟩ := radix_tails p.m p.R U V
  rw [hsum] at heq
  have hinit : U 0 + ((M : ℤ)-1)*V p.m = (p.R 0 : ℤ)*(-T 0) := by linarith only [heq]
  let B (j : ℕ) := (2 : ℤ)^(p.L j)
  have hc : |T 0| ≤ ((M : ℤ)+1)*B 0 := by
    simpa only [abs_neg] using initial_carry_bound p (hb 0 (Nat.zero_le _)).1 (hb p.m le_rfl).2
      (carry_abs hM hinit)
  have hz (j : ℕ) (hj : j ≤ p.m) (hp : 0 < j) : T j = 0 := by
    induction j with
    | zero => omega
    | succ j ih =>
      rcases lt_or_eq_of_le hj with hlt | he
      · have hprev : |T j| ≤ ((M : ℤ)+1)*B 0 := by
          rcases j.eq_zero_or_pos with rfl | hpos
          · exact hc
          · rw [ih (by omega) hpos, abs_zero]
            dsimp [B]; positivity
        have hrad : B (j+1) + B j + ((M : ℤ)+2)*B 0 + 1 ≤ (p.R (j+1) : ℤ) := by
          have hr := p.hother (j+1) (Nat.succ_pos _) hlt
          rw [Nat.add_one_sub_one] at hr
          dsimp only [B]
          exact_mod_cast hr
        have hdiff : (p.R (j+1) : ℤ)*T (j+1) = T j - (U (j+1) - V j) := by
          linarith only [hrec j (by omega)]
        apply small_multiple (r := p.R (j+1))
        rw [hdiff]
        calc
          _ ≤ |T j| + |U (j+1) - V j| := abs_sub ..
          _ ≤ |T j| + (|U (j+1)| + |V j|) := add_le_add_right (abs_sub ..) _
          _ < (p.R (j+1) : ℤ) := by
            have hu : |U (j+1)| < B (j+1) := (hb _ hj).1
            have hv : |V j| < B j := (hb _ (by omega)).2
            have hB : 0 ≤ B 0 := by dsimp [B]; positivity
            linarith only [hprev, hrad, hu, hv, hB]
      · rw [he, hend]
  refine ⟨-T 0, hinit, ?_⟩
  intro j hj
  have ht := hrec j hj
  rw [hz (j+1) (by omega) (Nat.succ_pos _), mul_zero, add_zero] at ht
  rcases j.eq_zero_or_pos with rfl | hpos
  · rw [if_pos rfl, sub_neg_eq_add]
    linarith only [ht]
  · rw [if_neg (Nat.ne_of_gt hpos), sub_zero]
    rw [hz j hj.le hpos] at ht
    linarith only [ht]

/-- The exceptional first carry costs at most `|h|` over the entire iteration;
subsequent transitions merely contract and add the local approximation error. -/
private theorem contract_cycle {m : ℕ} {U V : ℕ → ℤ} {h : ℤ} {q E : ℝ}
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hE : 0 ≤ E)
    (ha : ∀ j ≤ m, |(V j : ℝ) - q * (U j : ℝ)| ≤ E)
    (hd : ∀ j < m, U (j+1) = V j - (if j = 0 then h else 0)) :
    |(V m : ℝ)| ≤ q^m * |(U 0 : ℝ)| + |(h : ℝ)| + ((m : ℝ)+1)*E := by
  have hv (j : ℕ) (hj : j ≤ m) : |(V j : ℝ)| ≤ q * |(U j : ℝ)| + E := by
    have ht := abs_sub_abs_le_abs_sub (V j : ℝ) (q * (U j : ℝ))
    rw [abs_mul, abs_of_nonneg hq] at ht
    linarith only [ht, ha j hj]
  have hu (j : ℕ) (hj : j ≤ m) :
      |(U j : ℝ)| ≤ q^j * |(U 0 : ℝ)| + |(h : ℝ)| + (j : ℝ)*E := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hdj := hd j (by omega)
      rcases eq_or_ne j 0 with rfl | hn
      · rw [if_pos rfl] at hdj
        rw [hdj, Int.cast_sub]
        simpa using calc
          |(V 0 : ℝ) - (h : ℝ)| ≤ |(V 0 : ℝ)| + |(h : ℝ)| := abs_sub ..
          _ ≤ q * |(U 0 : ℝ)| + |(h : ℝ)| + E := by linarith only [hv 0 (Nat.zero_le _)]
      · rw [if_neg hn, sub_zero] at hdj
        rw [hdj, pow_succ, Nat.cast_succ]
        have hscaled := mul_le_mul_of_nonneg_left (ih (by omega)) hq
        have herr := mul_le_of_le_one_left (show 0 ≤ |(h : ℝ)| + (j : ℝ)*E by positivity) hq1
        linarith only [hscaled, herr, hv j (by omega)]
  linarith only [hv m le_rfl, hu m le_rfl, mul_le_of_le_one_left (abs_nonneg (U m : ℝ)) hq1]

/-- Feeding the tail bound back into the first radix equation leaves no room
for even a unit carry. -/
private theorem initial_carry_zero {M : ℕ} (hM : 2 ≤ M) (p : Params M) {U V : ℕ → ℤ} {h : ℤ}
    (hu : |U 0| < (2 : ℤ)^(p.L 0))
    (ha : ∀ j ≤ p.m, |(V j : ℝ) - rate M * (U j : ℝ)| ≤ (p.E : ℝ))
    (he : U 0 + ((M : ℤ)-1)*V p.m = (p.R 0 : ℤ)*h)
    (hd : ∀ j < p.m, U (j+1) = V j - (if j = 0 then h else 0)) : h = 0 := by
  have htwo : (M : ℝ) < 2^M := by exact_mod_cast (Nat.lt_two_pow_self (n := M))
  have hq : 0 < rate M := sub_pos.mpr ((div_lt_one (by positivity)).mpr htwo)
  have hq1 : rate M ≤ 1 := sub_le_self _ (div_nonneg (Nat.cast_nonneg M) (by positivity))
  have hv := contract_cycle hq.le hq1 (Nat.cast_nonneg p.E) ha hd
  have hrh : (p.R 0 : ℝ)*|(h : ℝ)| ≤ |(U 0 : ℝ)| + (M : ℝ)*|(V p.m : ℝ)| := by
    exact_mod_cast carry_abs hM he
  let B := (2 : ℝ)^(p.L 0)
  have huB : |(U 0 : ℝ)| ≤ B := by dsimp only [B]; exact_mod_cast hu.le
  have hmain : (M : ℝ) * rate M ^ p.m * |(U 0 : ℝ)| ≤ B := calc
    _ ≤ 1 * |(U 0 : ℝ)| := mul_le_mul_of_nonneg_right p.hrate (abs_nonneg _)
    _ ≤ B := by simpa only [one_mul] using huB
  have herr : (M : ℝ) * ((p.m : ℝ)+1) * (p.E : ℝ) < B := by
    dsimp only [B]; exact_mod_cast p.herr
  have hsmall : ((p.R 0 : ℝ) - M) * |(h : ℝ)| < 3*B := by
    linarith only [hrh, mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg M), huB, hmain, herr]
  have hfirst : 3*B + (M : ℝ) ≤ (p.R 0 : ℝ) := by dsimp only [B]; exact_mod_cast p.hfirst
  have hcoef : 0 ≤ (p.R 0 : ℝ) - M := by
    have hB : 0 ≤ B := by dsimp only [B]; positivity
    linarith only [hfirst, hB]
  by_contra hn
  have hpos := abs_pos.mpr hn
  have hunit : (1 : ℤ) ≤ |h| := by omega
  have hreal : (1 : ℝ) ≤ |(h : ℝ)| := by exact_mod_cast hunit
  linarith only [hfirst, hsmall, mul_le_mul_of_nonneg_left hreal hcoef]

/-- The size, approximation and sign conditions force a zero block at every index. -/
theorem carry_unique {M : ℕ} (hM : 2 ≤ M) (p : Params M) (U V : ℕ → ℤ)
    (hb : ∀ j ≤ p.m, |U j| < (2:ℤ)^(p.L j) ∧ |V j| < (2:ℤ)^(p.L j))
    (ha : ∀ j ≤ p.m, |(V j : ℝ) - rate M * (U j : ℝ)| ≤ (p.E : ℝ))
    (hs : ∀ j ≤ p.m, (0 ≤ U j → 0 ≤ V j) ∧ (U j ≤ 0 → V j ≤ 0))
    (heq : (∑ j ∈ Finset.range p.m, ((scale p.R j : ℤ)*U j - (scale p.R (j+1) : ℤ)*V j)) +
      (scale p.R p.m : ℤ)*U p.m + ((M:ℤ)-1)*V p.m = 0) : ∀ j ≤ p.m, U j = 0 := by
  obtain ⟨h, he, hd⟩ := decode_carry hM p U V hb heq
  have hh := initial_carry_zero hM p (hb 0 (Nat.zero_le _)).1 ha he hd
  subst h
  simp only [ite_self, sub_zero] at hd
  rw [mul_zero] at he
  have hsign (j : ℕ) (hj : j ≤ p.m) :
      (0 ≤ U 0 → 0 ≤ U j) ∧ (U 0 ≤ 0 → U j ≤ 0) := by
    induction j with
    | zero => exact ⟨id, id⟩
    | succ j ih =>
      have hpre := ih (by omega)
      have hV := hs j (by omega)
      rw [hd j (by omega)]
      exact ⟨fun hp => hV.1 (hpre.1 hp), fun hn => hV.2 (hpre.2 hn)⟩
  have hz : U 0 = 0 := by
    have hK : 0 ≤ (M : ℤ)-1 := by omega
    rcases le_total (0 : ℤ) (U 0) with hp | hn
    · have hv := (hs p.m le_rfl).1 ((hsign p.m le_rfl).1 hp)
      linarith only [he, hp, mul_nonneg hK hv]
    · have hv := (hs p.m le_rfl).2 ((hsign p.m le_rfl).2 hn)
      linarith only [he, hn, mul_nonpos_of_nonneg_of_nonpos hK hv]
  intro j hj
  exact le_antisymm ((hsign j hj).2 hz.le) ((hsign j hj).1 hz.ge)

end SumDistinctCycle
