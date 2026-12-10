import Submission.E1Defs

/-!
# Parameters for the block construction

The block sizes grow by a fixed power of two. The radices are rounded up to
one modulo `M`; the spacing absorbs the resulting overhead at every block.
-/

namespace SumDistinctCycle
open Finset

private theorem choose_count {M : ℕ} (hM : 2 ≤ M) :
    ∃ m : ℕ, 1 ≤ m ∧ (M : ℝ) * rate M ^ m ≤ 1 := by
  have hpos : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have htwo : (M : ℝ) < 2 ^ M := by exact_mod_cast (Nat.lt_two_pow_self (n := M))
  have hrpos : 0 < rate M := sub_pos.mpr ((div_lt_one (by positivity)).mpr htwo)
  have hrlt : rate M < 1 := sub_lt_self _ (div_pos hpos (by positivity))
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hpos) hrlt
  refine ⟨k + 1, by omega, ?_⟩
  have hpow : rate M ^ (k + 1) ≤ rate M ^ k := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hrpos.le k) hrlt.le
  calc
    (M : ℝ) * rate M ^ (k + 1) ≤ M * rate M ^ k := mul_le_mul_of_nonneg_left hpow hpos.le
    _ ≤ 1 := by simpa only [mul_comm] using ((lt_div_iff₀ hpos).mp hk).le

/-- Choose the common growth factor and an even initial length `2*p`. -/
private theorem choose_lengths (M m : ℕ) :
    ∃ (L : ℕ → ℕ) (G : ℕ), Monotone L ∧
      2 ^ (L m) ≤ (2 ^ (L 0) : ℕ) ^ 2 ∧
      M * (m + 1) * ((M + 1) * L m) < 2 ^ (L 0) ∧
      2 * M + 2 ≤ 2 ^ (L 0) ∧ 2 ≤ G ∧ 2 * m * (M + 4) ≤ G ∧
      ∀ j, 2 ^ (L (j + 1)) = 2 ^ (L j) * G := by
  let t := 2 * m * (M + 4) + 2
  let A := M * (m + 1) * (M + 1)
  let p := 2 * A + m * t + (2 * M + 2)
  let L (j : ℕ) := 2 * p + j * t
  have hL : Monotone L := fun _ _ hij => Nat.add_le_add_left (Nat.mul_le_mul_right t hij) _
  have hL0 : L 0 = 2 * p := by simp [L]
  have hmt : m * t ≤ p := by dsimp only [p]; omega
  have hcoef : 2 * A ≤ p := by dsimp only [p]; omega
  have hinit : 2 * M + 2 ≤ p := by dsimp only [p]; omega
  have hLm : L m ≤ 4 * p := by dsimp only [L]; omega
  have hend : 2 ^ (L m) ≤ (2 ^ (L 0) : ℕ) ^ 2 := calc
    _ ≤ (2 : ℕ) ^ (L 0 * 2) := Nat.pow_le_pow_right (by decide) (by rw [hL0]; omega)
    _ = _ := pow_mul _ _ _
  have herr : M * (m + 1) * ((M + 1) * L m) < 2 ^ (L 0) := calc
    _ = A * L m := by simp only [A, Nat.mul_assoc]
    _ ≤ A * (4 * p) := Nat.mul_le_mul_left A hLm
    _ ≤ 2 * p ^ 2 := by nlinarith only [Nat.mul_le_mul_right p hcoef]
    _ < 2 ^ (L 0) := by rw [hL0]; exact Nat.two_mul_sq_add_one_le_two_pow_two_mul p
  have ht : t < 2 ^ t := Nat.lt_two_pow_self
  refine ⟨L, 2 ^ t, hL, hend, herr, ?_, ?_, ?_, ?_⟩
  · rw [hL0]
    have hp : 2 * p < 2 ^ (2 * p) := Nat.lt_two_pow_self
    omega
  · have : 2 ≤ t := by dsimp only [t]; omega
    omega
  · have : 2 * m * (M + 4) ≤ t := by dsimp only [t]; omega
    omega
  · intro j
    have he : L (j + 1) = L j + t := by dsimp only [L]; ring
    rw [he, pow_add]

private def roundUp (M n : ℕ) : ℕ := M * (n / M + 1) + 1

private theorem le_roundUp {M : ℕ} (hM : 0 < M) (n : ℕ) : n ≤ roundUp M n := by
  have h := Nat.mod_add_div n M
  have hrem := Nat.mod_lt n hM
  simp only [roundUp, Nat.mul_add, Nat.mul_one]
  omega

private theorem roundUp_le (M n : ℕ) : roundUp M n ≤ n + M + 1 := by
  have h := Nat.mul_div_le n M
  simp only [roundUp, Nat.mul_add, Nat.mul_one]
  omega

private theorem roundUp_mod (M n : ℕ) : (M : ℤ) ∣ (roundUp M n : ℤ) - 1 := by
  exact ⟨((n / M + 1 : ℕ) : ℤ), by simp [roundUp]⟩

private def threshold (M : ℕ) (K : ℕ → ℕ) : ℕ → ℕ
  | 0 => 3 * K 0 + M
  | i + 1 => K (i + 1) + K i + (M + 2) * K 0 + 1

/-- At a later block the relative excess of its radix is at most `1 / (m + i + 1)`. -/
private theorem radix_step {M m G : ℕ} {K : ℕ → ℕ}
    (hK : Monotone K) (hK0 : 2 * M + 2 ≤ K 0) (hG : 2 * m * (M + 4) ≤ G)
    (hstep : ∀ j, K (j + 1) = K j * G) (i : ℕ) (hi : i + 1 < m) :
    (m + (i + 1)) * roundUp M (threshold M K (i + 1)) ≤ (m + (i + 1) + 1) * K (i + 1) := by
  let a := m + (i + 1)
  have hk : K 0 ≤ K i := hK (Nat.zero_le i)
  have hsmall : M + 2 ≤ K i := by omega
  have hr : roundUp M (threshold M K (i + 1)) ≤ K (i + 1) + (M + 4) * K i := calc
    _ ≤ threshold M K (i + 1) + M + 1 := roundUp_le _ _
    _ ≤ _ := by
      simp only [threshold]
      nlinarith only [Nat.mul_le_mul_left (M + 2) hk, hsmall]
  have ha : a ≤ 2 * m := by dsimp only [a]; omega
  have hcoef := (Nat.mul_le_mul_right (M + 4) ha).trans hG
  change a * _ ≤ (a + 1) * K (i + 1)
  calc
    _ ≤ a * (K (i + 1) + (M + 4) * K i) := Nat.mul_le_mul_left _ hr
    _ = a * K (i + 1) + (a * (M + 4)) * K i := by ring
    _ ≤ a * K (i + 1) + G * K i := Nat.add_le_add_left (Nat.mul_le_mul_right _ hcoef) _
    _ = _ := by rw [hstep i]; ring

/-- Telescope the relative excesses using the integral weight `m + j`. -/
private theorem scale_bound {m : ℕ} {R K : ℕ → ℕ} (hm : 1 ≤ m) (h0 : R 0 ≤ 4 * K 0)
    (hstep : ∀ j, 0 < j → j < m → (m + j) * R j ≤ (m + j + 1) * K j) :
    scale R m ≤ 8 * scale K m := by
  have h : ∀ j, 0 < j → j ≤ m → (m + 1) * scale R j ≤ 4 * (m + j) * scale K j := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      intro _ hj
      rcases j.eq_zero_or_pos with rfl | hjpos
      · simpa [scale, mul_left_comm, mul_comm, mul_assoc] using Nat.mul_le_mul_left (m + 1) h0
      · have hp := ih hjpos (by omega)
        have hs := hstep j hjpos (by omega)
        rw [scale_succ R j, scale_succ K j, ← Nat.mul_assoc]
        calc
          _ ≤ (4 * (m + j) * scale K j) * R j := Nat.mul_le_mul_right _ hp
          _ = (4 * scale K j) * ((m + j) * R j) := by ring
          _ ≤ (4 * scale K j) * ((m + j + 1) * K j) := Nat.mul_le_mul_left _ hs
          _ = _ := by ring
  refine Nat.le_of_mul_le_mul_left (c := m + 1) ?_ (Nat.succ_pos m)
  calc
    _ ≤ 4 * (m + m) * scale K m := h m hm le_rfl
    _ ≤ _ := by nlinarith only [Nat.zero_le (scale K m)]

/-- By doubling, the sum of the sizes before the last block is at most its size. -/
private theorem span_bound {M m : ℕ} (R K : ℕ → ℕ) (hm : 1 ≤ m)
    (hpos : ∀ j, 1 ≤ R j) (hM : M ≤ R 0) (hdouble : ∀ j, 2 * K j ≤ K (j + 1))
    (hprod : scale R m ≤ 8 * scale K m) :
    (∑ j ∈ range (m + 1), scale R j * K j) +
        (∑ j ∈ range m, scale R (j + 1) * K j) + M * K m ≤ 32 * scale K (m + 1) := by
  have hscale : Monotone (scale R) := monotone_nat_of_le_succ fun j => by
    rw [scale_succ]
    exact Nat.le_mul_of_pos_right _ (hpos j)
  have hM' : M ≤ scale R m := calc
    _ ≤ R 0 := hM
    _ = scale R 1 := by simp [scale]
    _ ≤ _ := hscale hm
  have hsum (j : ℕ) : (∑ i ∈ range j, K i) ≤ K j := by
    induction j with
    | zero => simp
    | succ j ih => rw [sum_range_succ]; have hd := hdouble j; omega
  have bound (f : ℕ → ℕ) (hf : ∀ j < m, f j ≤ scale R m) :
      (∑ j ∈ range m, f j * K j) ≤ scale R m * K m := calc
    _ ≤ ∑ j ∈ range m, scale R m * K j :=
      sum_le_sum fun j hj => Nat.mul_le_mul_right (K j) (hf j (mem_range.mp hj))
    _ = scale R m * ∑ j ∈ range m, K j := (mul_sum ..).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (hsum m)
  have hs₁ := bound (scale R) fun j hj => hscale hj.le
  have hs₂ := bound (fun j => scale R (j + 1)) fun j hj => hscale hj
  have hs₃ := Nat.mul_le_mul_right (K m) hM'
  have htop : scale R m * K m ≤ 8 * scale K (m + 1) := by
    rw [scale_succ, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hprod
  rw [sum_range_succ]
  omega

/-- The block parameters can be chosen for every modulus at least two. -/
theorem params_exist {M : ℕ} (hM : 2 ≤ M) : Nonempty (Params M) := by
  obtain ⟨m, hm, hrate⟩ := choose_count hM
  obtain ⟨L, G, hL, hend, herr, hK0, hG2, hG, hstep⟩ := choose_lengths M m
  let K (j : ℕ) : ℕ := 2 ^ (L j)
  let R (j : ℕ) := roundUp M (threshold M K j)
  have hK : Monotone K := fun _ _ hij => Nat.pow_le_pow_right (by decide) (hL hij)
  have hMpos : 0 < M := by omega
  have hr0 : 3 * K 0 + M ≤ R 0 := le_roundUp hMpos (threshold M K 0)
  have h0 : R 0 ≤ 4 * K 0 := calc
    _ ≤ 3 * K 0 + M + M + 1 := roundUp_le M (threshold M K 0)
    _ ≤ _ := by change 2 * M + 2 ≤ K 0 at hK0; omega
  have hR (j : ℕ) : 1 ≤ R j := Nat.succ_le_succ (Nat.zero_le _)
  have hrel (j : ℕ) (hj : 0 < j) (hlt : j < m) : (m + j) * R j ≤ (m + j + 1) * K j := by
    cases j with
    | zero => omega
    | succ i => exact radix_step hK hK0 hG hstep i hlt
  have hdouble (j : ℕ) : 2 * K j ≤ K (j + 1) := calc
    _ ≤ G * K j := Nat.mul_le_mul_right _ hG2
    _ = K j * G := Nat.mul_comm _ _
    _ = _ := (hstep j).symm
  have hs := span_bound R K hm hR (show M ≤ R 0 by omega) hdouble (scale_bound hm h0 hrel)
  have htotal : scale K (m + 1) = 2 ^ (∑ j ∈ range (m + 1), L j) := prod_pow_eq_pow_sum _ _ _
  rw [htotal] at hs
  refine ⟨{
    m := m
    hm := hm
    L := L
    R := R
    E := (M + 1) * L m
    hE := fun j hj => Nat.mul_le_mul_left _ (hL hj)
    hend := hend
    hfirst := hr0
    hother := ?_
    herr := herr
    hrate := hrate
    hmod := fun j _ => roundUp_mod M (threshold M K j)
    hspan := hs }⟩
  intro j hj _
  cases j with
  | zero => omega
  | succ i => exact le_roundUp hMpos (threshold M K (i + 1))

end SumDistinctCycle
