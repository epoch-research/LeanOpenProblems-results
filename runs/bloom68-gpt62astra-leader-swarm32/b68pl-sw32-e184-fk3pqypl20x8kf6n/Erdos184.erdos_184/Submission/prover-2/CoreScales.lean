import FormalConjecturesUtil

/-! # Density parameters for a filtration by cores -/

namespace Erdos184.Scale

/-- Logarithm with a shift to be positive even for small `n`. -/
def logbase (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- `i`th denominator in the density-core filtration. Its successor is its `K`th power. -/
def coreDenom (n B K i : ℕ) : ℕ := (logbase n ^ B) ^ (K ^ i)

@[simp] theorem coreDenom_zero (n B K : ℕ) : coreDenom n B K 0 = logbase n ^ B := by
  simp [coreDenom]

@[simp] theorem coreDenom_succ (n B K i : ℕ) :
    coreDenom n B K (i+1) = coreDenom n B K i ^ K := by
  simp only [coreDenom, pow_succ K i, pow_mul]

theorem coreDenom_mono {n B K : ℕ} (hK : 0 < K) :
    Monotone (coreDenom n B K) := by
  intro i j hij
  delta coreDenom
  unfold logbase
  exact Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right hK hij)

/-- Interval of indices long enough to force comparably sized consecutive nested cores,
 while every density denominator on the interval is still subpolynomial. -/
theorem exists_coreScale_interval (B K D T : ℕ) (hB : 0 < B) (hK : 2 ≤ K) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ j : ℕ,
      1 ≤ j ∧ T ≤ coreDenom n B K 0 ∧
      T * coreDenom n B K 0 ≤ (K ^ (6 * B + 1)) ^ j ∧
      coreDenom n B K j ^ D ≤ n := by
  let p := 6*K*B*D + T + 2
  refine ⟨2 ^ (K ^ (3*p)), fun n hn ↦ ?_⟩
  have hn0 : n ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity) hn)
  let l := Nat.log 2 n
  have hL : K ^ (3*p) ≤ l := (Nat.le_log_iff_pow_le (b := 2) (by decide) hn0).mpr hn
  have hl0 : 0 < l := lt_of_lt_of_le (by positivity) hL
  let x := Nat.log K l
  let j := x / 3
  have hx : 3*p ≤ x := (Nat.le_log_iff_pow_le (by omega) hl0.ne').mpr hL
  have hpj : p ≤ j := by dsimp only [j]; omega
  have hj : 1 ≤ j := by dsimp only [p] at hpj; omega
  have hk0 : 0 < K := by omega
  have hk1 : 1 < K := by omega
  have hje : j ≤ K ^ j := (@Nat.lt_two_pow_self j).le.trans <| Nat.pow_le_pow_left hK j
  have hel : (K ^ j) ^ 3 ≤ l := by
    rw [← pow_mul]
    apply (Nat.le_log_iff_pow_le hk1 hl0.ne').mp
    change j * 3 ≤ x
    dsimp only [j]; omega
  have hel' : K ^ j ≤ l := (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans hel
  have hEl : logbase n ≤ K ^ (6*j) := by
    change l + 1 ≤ K ^ (6*j)
    apply (Nat.log_lt_iff_lt_pow hk1 hl0.ne').mp
    change x < 6 * j
    dsimp only [j] at *; omega
  have hTl : T ≤ l := by
    calc T ≤ p := by dsimp only [p]; omega
         _ ≤ j := hpj
         _ ≤ _ := hje
         _ ≤ _ := hel'
  refine ⟨j, hj, ?_, ?_, ?_⟩
  · rw [coreDenom_zero]; exact (hTl.trans (Nat.le_succ l)).trans (Nat.le_self_pow hB.ne' _)
  · calc T * (coreDenom n B K 0) = T * (logbase n) ^ B := by simp
         _ ≤ K ^ j * (K ^ (6*j)) ^ B := Nat.mul_le_mul (show T ≤ K^j from (show T ≤ p by dsimp [p]; omega).trans (hpj.trans hje)) (Nat.pow_le_pow_left hEl B)
         _ = (K ^ (6*B+1)) ^ j := by rw [← pow_mul, ← pow_add, ← pow_mul]; congr 1; ring
  · have hpE : 6*K*B*D ≤ K^j := (show 6*K*B*D ≤ p by dsimp only [p]; omega).trans (hpj.trans hje)
    have hExp : K * ((6*j) * (B * (K^j) * D)) ≤ l := by
      calc K * ((6*j) * (B * K^j * D)) = (6*K*B*D)*j*(K^j) := by ring
           _ ≤ ((K^j)*(K^j))*(K^j) := Nat.mul_le_mul_right _ (Nat.mul_le_mul hpE hje)
           _ = (K^j)^3 := by ring
           _ ≤ l := hel
    calc coreDenom n B K j ^ D = (logbase n) ^ (B * K^j * D) := by simp [coreDenom, pow_mul]
         _ ≤ (K ^ (6*j)) ^ (B * K^j * D) := Nat.pow_le_pow_left hEl _
         _ = K ^ ((6*j) * (B * K^j * D)) := (pow_mul ..).symm
         _ ≤ (2 ^ K) ^ ((6*j) * (B * K^j * D)) := Nat.pow_le_pow_left (@Nat.lt_two_pow_self K).le _
         _ = 2 ^ (K * ((6*j) * (B * K^j * D))) := (pow_mul ..).symm
         _ ≤ 2 ^ l := Nat.pow_le_pow_right (by decide) hExp
         _ ≤ n := (Nat.le_log_iff_pow_le (by decide) hn0).mp le_rfl

/-- A finite bounded-growth pigeonhole principle. -/
theorem exists_slow_step {j M n a : ℕ} {c : ℕ → ℕ} (hj : 1 ≤ j)
    (ha : 0 < a) (han : a ≤ n) (hM : 2 * a ≤ M ^ j)
    (hbase : n / a ≤ c 0) (hbound : c j ≤ n) :
    ∃ i < j, c (i+1) ≤ M * c i := by
  by_contra! h
  have hg : ∀ i, i ≤ j → M ^ i * c 0 ≤ c i := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      calc M ^ (i+1) * c 0 = M * (M ^ i * c 0) := by rw [pow_succ]; ring
           _ ≤ M * c i := Nat.mul_le_mul_left _ (ih (by omega))
           _ ≤ c (i+1) := (h i (by omega)).le
  have hstrict : M ^ j * c 0 < c j := by
    obtain ⟨i,he⟩ : ∃ i, j = i+1 := ⟨j-1, by omega⟩
    calc M ^ j * c 0 = M * (M ^ i * c 0) := by rw [he, pow_succ]; ring
         _ ≤ M * c i := Nat.mul_le_mul_left _ (hg i (by omega))
         _ < c j := he ▸ h i (by omega)
  have hrem : n % a < a := Nat.mod_lt _ ha
  have hau : a ≤ a * (n / a) := Nat.le_mul_of_pos_right _ (Nat.div_pos han ha)
  have hcover : n ≤ 2 * a * (n / a) := by
    have := Nat.mod_add_div n a
    rw [Nat.mul_assoc 2 a (n/a)]
    omega
  exact (Nat.not_lt_of_ge hbound) <| lt_of_le_of_lt (hcover.trans (Nat.mul_le_mul hM hbase)) hstrict

/-- Quantitative core gap: starting at `n / (log₂ n)^B` and lowering the threshold by
 powering its denominator, one gets bounded growth of the core order before even the
 *next* denominator exceeds `n^(1/D)`. The bound `K^(6B+1)` is independent of `n`. -/
theorem exists_comparable_core_size (B K D T : ℕ) (hB : 0 < B) (hK : 2 ≤ K) (hD : 0 < D) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ c : ℕ → ℕ, (∀ i, c i ≤ n) →
      n / (logbase n ^ B) ≤ c 0 → ∃ i : ℕ,
      T ≤ coreDenom n B K i ∧ coreDenom n B K (i+1) ^ D ≤ n ∧
      c (i+1) ≤ K ^ (6*B+1) * c i := by
  obtain ⟨N,hN⟩ := exists_coreScale_interval B K D (T+2) hB hK
  refine ⟨N, fun n hn c hc hb ↦ ?_⟩
  obtain ⟨j,hj,hT,hM,hnD⟩ := hN n hn
  have hmono := coreDenom_mono (B:=B) (n:=n) (show 0<K by omega)
  have han : coreDenom n B K 0 ≤ n :=
    (hmono (Nat.zero_le j)).trans ((Nat.le_self_pow hD.ne' _).trans hnD)
  obtain ⟨i,hi,hstep⟩ := exists_slow_step hj (by omega : 0 < coreDenom n B K 0)
    han ((Nat.mul_le_mul_right _ (show 2 ≤ T+2 by omega)).trans hM) (by simpa only [coreDenom_zero] using hb) (hc j)
  exact ⟨i,(show T ≤ coreDenom n B K 0 by omega).trans (hmono (Nat.zero_le i)),
    (Nat.pow_le_pow_left (hmono (by omega : i+1 ≤ j)) D).trans hnD, hstep⟩

end Erdos184.Scale
