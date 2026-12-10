import FormalConjecturesUtil

/-!
# Signs with small finite self-convolution

A fixed block of sixteen signs has the following property: at each residue modulo
sixteen, the absolute values of the two possible coefficients of its square add up
to at most eight. Iterating the block therefore gives the bound `8 ^ n` at length
`16 ^ n`. Appending a partial block costs only a constant in the recurrence.
-/

namespace Erdos66

open Finset Polynomial Filter

/-- The signed, ordered representation count of `H` on `[0,K)`. -/
def antiSum {K : ℕ} (eps : Fin K → ℤ) (H : ℕ) : ℤ :=
  ∑ i : Fin K, if h : i.val ≤ H ∧ H - i.val < K then
    eps i * eps ⟨H - i.val, h.2⟩ else 0

/-- Multiplication by a polynomial given by a finite coefficient vector. -/
private theorem coeff_vector_mul {K : ℕ} (v : Fin K → ℤ) (p : ℤ[X]) (H : ℕ) :
    ((ofFn K v) * p).coeff H =
      ∑ i : Fin K, if i.val ≤ H then v i * p.coeff (H-i.val) else 0 := by
  rw [ofFn_eq_sum_monomial, sum_mul, finsetSum_coeff]
  apply sum_congr rfl
  intro i _
  rw [← C_mul_X_pow_eq_monomial, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  by_cases h : i.val ≤ H <;> simp [h]

/-- Equivalently, `antiSum` is a coefficient of the squared sign polynomial. -/
theorem antiSum_eq_coeff {K : ℕ} (eps : Fin K → ℤ) (H : ℕ) :
    antiSum eps H = ((ofFn K eps)^2).coeff H := by
  rw [pow_two, coeff_vector_mul]
  apply sum_congr rfl
  intro i _
  by_cases h : i.val ≤ H
  · by_cases h' : H-i.val < K
    · simp [h, h']
    · simp [h, h', ofFn_coeff_eq_zero_of_ge eps (Nat.le_of_not_gt h')]
  · simp [h]

private def digitSign (i : Fin 16) : ℤ :=
  if i.val = 8 ∨ i.val = 9 ∨ i.val = 12 ∨ i.val = 14 then -1 else 1

private theorem digit_sign (i : Fin 16) : digitSign i = 1 ∨ digitSign i = -1 := by
  unfold digitSign; split <;> simp

private noncomputable abbrev seed : ℤ[X] := ofFn 16 digitSign

/-- The only finite search/check in the construction: sixteen explicit residue cases. -/
private theorem two_carries : ∀ i : Fin 16,
    |antiSum digitSign i.val| + |antiSum digitSign (16+i.val)| ≤ 8 := by
  decide

/-- The two possible low-digit sums in the square are `d` and `16 + d`. -/
private theorem seed_sq : seed^2 =
    ofFn 16 (fun i => antiSum digitSign i.val) +
    X^16 * ofFn 16 (fun i => antiSum digitSign (16+i.val)) := by
  ext H
  rw [← antiSum_eq_coeff, coeff_add, coeff_X_pow_mul']
  by_cases h : H < 16
  · simp [h, Nat.not_le_of_lt h]
  · have hh : 16 ≤ H := by omega
    rw [ofFn_coeff_eq_zero_of_ge _ hh, zero_add, if_pos hh]
    by_cases h' : H-16 < 16
    · rw [ofFn_coeff_eq_val_of_lt _ h']
      dsimp
      congr 1
      omega
    · rw [ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt h')]
      apply sum_eq_zero
      intro i _
      have hi := i.isLt
      have : ¬ H-i.val < 16 := by omega
      simp [this]

/-- Multiplication by a single digit block after dilation separates the low digit. -/
private theorem coeff_vector_expand (v : Fin 16 → ℤ) (p : ℤ[X]) (H : ℕ) :
    (ofFn 16 v * expand ℤ 16 p).coeff H =
      v ⟨H%16, by omega⟩ * p.coeff (H/16) := by
  rw [coeff_vector_mul]
  let d : Fin 16 := ⟨H%16, by omega⟩
  rw [sum_eq_single d]
  · have hd : d.val ≤ H := by dsimp [d]; omega
    have hdv : 16 ∣ H-d.val := by dsimp [d]; omega
    have hq : (H-d.val)/16 = H/16 := by dsimp [d]; omega
    simp [hd, coeff_expand (by decide : 0 < 16), hdv, hq, d]
  · intro j _ hj
    by_cases h : j.val ≤ H
    · have hnd : ¬ 16 ∣ H-j.val := by
        intro hdv
        apply hj
        apply Fin.ext
        have := j.isLt
        dsimp [d]; omega
      simp [h, coeff_expand (by decide : 0 < 16), hnd]
    · simp [h]
  · simp

/-- One tensor step increases the maximum absolute square coefficient by at most eight. -/
private theorem grow_square_bound (p : ℤ[X]) (M : ℤ)
    (hm : ∀ h, |(p^2).coeff h| ≤ M) (H : ℕ) :
    |((seed * expand ℤ 16 p)^2).coeff H| ≤ 8*M := by
  let d : Fin 16 := ⟨H%16, by omega⟩
  let t := if 16 ≤ H then (p^2).coeff ((H-16)/16) else 0
  have hM : 0 ≤ M := (abs_nonneg _).trans (hm 0)
  have ht : |t| ≤ M := by dsimp [t]; split <;> simp [hm, hM]
  have he : ((seed * expand ℤ 16 p)^2).coeff H =
      antiSum digitSign d.val * (p^2).coeff (H/16) + antiSum digitSign (16+d.val) * t := by
    rw [mul_pow, ← map_pow (expand ℤ 16) p 2, seed_sq, add_mul, mul_assoc, coeff_add, coeff_X_pow_mul',
      coeff_vector_expand]
    by_cases h : 16 ≤ H
    · rw [if_pos h, coeff_vector_expand]
      have : (H-16)%16 = H%16 := by omega
      simp [d,t,h,this]
    · simp [d,t,h]
  rw [he]
  calc
    _ ≤ |antiSum digitSign d.val| * |(p^2).coeff (H/16)| + |antiSum digitSign (16+d.val)| * |t| := by
      simpa only [abs_mul] using abs_add_le (antiSum digitSign d.val * (p^2).coeff (H/16))
        (antiSum digitSign (16+d.val) * t)
    _ ≤ |antiSum digitSign d.val| * M + |antiSum digitSign (16+d.val)| * M :=
      add_le_add (mul_le_mul_of_nonneg_left (hm _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left ht (abs_nonneg _))
    _ = _ := (add_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (two_carries d) hM

/-- All coefficients in the interval are signs, and all others vanish. -/
private structure SignWord (K : ℕ) (p : ℤ[X]) : Prop where
  sign : ∀ i, i < K → p.coeff i = 1 ∨ p.coeff i = -1
  zero : ∀ i, K ≤ i → p.coeff i = 0

private def GoodWord (K : ℕ) (M : ℤ) : Prop :=
  ∃ p : ℤ[X], SignWord K p ∧ ∀ H, |(p^2).coeff H| ≤ M

private theorem GoodWord.mono {K : ℕ} {M N : ℤ} (g : GoodWord K M) (h : M ≤ N) :
    GoodWord K N := by
  obtain ⟨p, hw, hb⟩ := g
  exact ⟨p, hw, fun H => (hb H).trans h⟩

private theorem GoodWord.toSigns {K : ℕ} {M : ℤ} (g : GoodWord K M) :
    ∃ eps : Fin K → ℤ, (∀ i, eps i = 1 ∨ eps i = -1) ∧
      ∀ H : ℕ, |antiSum eps H| ≤ M := by
  obtain ⟨p, hw, hb⟩ := g
  let eps (i : Fin K) := p.coeff i.val
  have he : ofFn K eps = p := by
    ext i
    by_cases h : i < K
    · rw [ofFn_coeff_eq_val_of_lt _ h]
    · rw [ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt h), hw.zero _ (Nat.le_of_not_gt h)]
  refine ⟨eps, fun i => hw.sign i.val i.isLt, fun H => ?_⟩
  simpa only [antiSum_eq_coeff, he] using hb H

private theorem good_zero : GoodWord 0 0 := by
  refine ⟨0, ⟨by simp, by simp⟩, ?_⟩
  simp

private theorem good_one : GoodWord 1 1 := by
  refine ⟨1, ⟨?_, ?_⟩, ?_⟩
  · simp
  · intro i hi
    simp [coeff_one, show i ≠ 0 by omega]
  · intro H
    rw [one_pow, coeff_one]; split <;> norm_num

private theorem GoodWord.grow {K : ℕ} {M : ℤ} (g : GoodWord K M) :
    GoodWord (K*16) (8*M) := by
  obtain ⟨p, hw, hb⟩ := g
  refine ⟨seed * expand ℤ 16 p, ⟨?_, ?_⟩, grow_square_bound p M hb⟩
  · intro i hi
    rw [coeff_vector_expand]
    rcases digit_sign ⟨i%16, by omega⟩ with hs | hs <;>
      rcases hw.sign (i/16) (by omega) with hp | hp <;> simp [hs, hp]
  · intro i hi
    rw [coeff_vector_expand, hw.zero _ (by omega), mul_zero]

/-- Appending a single `+1` introduces only two shifted copies of the old word
and a single monomial in the expansion of its square. -/
private theorem GoodWord.snoc {K : ℕ} {M : ℤ} (g : GoodWord K M) :
    GoodWord (K+1) (M+3) := by
  obtain ⟨p, hw, hb⟩ := g
  refine ⟨p+X^K, ⟨?_, ?_⟩, ?_⟩
  · intro i hi
    by_cases h : i = K
    · simp [h, hw.zero K le_rfl]
    · simpa [coeff_X_pow, h, Ne.symm h] using hw.sign i (by omega)
  · intro i hi
    simp [coeff_X_pow, hw.zero i (by omega), show i ≠ K by omega]
  · intro H
    have hp1 (i : ℕ) : |p.coeff i| ≤ 1 := by
      by_cases h : i < K
      · rcases hw.sign i h with he | he <;> simp [he]
      · simp [hw.zero _ (Nat.le_of_not_gt h)]
    have hx : |(p * X^K).coeff H| ≤ 1 := by
      rw [coeff_mul_X_pow']; split <;> simp [hp1]
    have hy : |((X:ℤ[X])^(K+K)).coeff H| ≤ 1 := by
      rw [coeff_X_pow]; split <;> norm_num
    have he : (p+X^K)^2 = p^2 + p*X^K + p*X^K + X^(K+K) := by rw [pow_add]; ring
    rw [he, coeff_add, coeff_add, coeff_add]
    have ht := hb H
    rw [abs_le] at hx hy ht ⊢
    omega

private theorem GoodWord.append {K : ℕ} {M : ℤ} (g : GoodWord K M) (r : ℕ) :
    GoodWord (K+r) (M + 3*(r:ℤ)) := by
  induction r with
  | zero => simpa using g
  | succ r ih =>
    convert ih.snoc using 1 <;> push_cast <;> ring

/-- At lengths `16 ^ n = 2 ^ (4*n)` the bound has constant one: the maximum
absolute self-convolution coefficient is at most `8 ^ n = (16 ^ n) ^ (3/4)`. -/
theorem exists_antiSigns_pow16 (n : ℕ) :
    ∃ eps : Fin (16 ^ n) → ℤ, (∀ i, eps i = 1 ∨ eps i = -1) ∧
      ∀ H : ℕ, |antiSum eps H| ≤ (8 : ℤ) ^ n := by
  apply GoodWord.toSigns
  induction n with
  | zero => simpa using good_one
  | succ n ih => simpa only [pow_succ, mul_comm (8 : ℤ) _] using ih.grow

/-- At arbitrary lengths, each radix step incurs an additive cost of at most 45. -/
private theorem good_lt_pow (n K : ℕ) (hK : K < 16^n) :
    GoodWord K (7*((8:ℤ)^n - 1)) := by
  induction n generalizing K with
  | zero =>
    have h : K = 0 := by simpa using hK
    simpa [h] using good_zero
  | succ n ih =>
    rw [pow_succ] at hK
    have hq : K/16 < 16^n := (Nat.div_lt_iff_lt_mul (by decide : 0<16)).2 hK
    have hg := ((ih (K/16) hq).grow).append (K%16)
    have he : K/16*16+K%16 = K := by omega
    rw [he] at hg
    apply hg.mono
    have hr : ((K%16 : ℕ) : ℤ) ≤ 15 := by exact_mod_cast (show K%16 ≤ 15 by omega)
    rw [pow_succ]
    linarith

/-- Arbitrary lengths, not just powers of two. The same sign vector works for
*all* targets `H`, including those outside the sumset. -/
theorem exists_antiSigns_rpow (K : ℕ) :
    ∃ eps : Fin K → ℤ, (∀ i, eps i = 1 ∨ eps i = -1) ∧
      ∀ H : ℕ, (|antiSum eps H| : ℝ) ≤ 56 * (K : ℝ) ^ (3/4 : ℝ) := by
  by_cases hK : K = 0
  · subst K
    obtain ⟨e, hs, he⟩ := good_zero.toSigns
    exact ⟨e, hs, fun H => (show (|antiSum e H| : ℝ) ≤ 0 by exact_mod_cast he H).trans
      (by positivity)⟩
  let n := Nat.log 16 K
  have hK' : K < 16^(n+1) := Nat.lt_pow_succ_log_self (by decide) K
  have hlo : (16:ℝ)^n ≤ (K:ℝ) := by exact_mod_cast Nat.pow_log_le_self 16 hK
  have h16 : (16:ℝ)^(3/4:ℝ) = 8 := by norm_num
  have hm : (8:ℝ)^n ≤ (K:ℝ)^(3/4:ℝ) := by
    rw [← h16, Real.rpow_pow_comm (by norm_num : (0:ℝ) ≤ 16)]
    exact Real.rpow_le_rpow (by positivity) hlo (by norm_num)
  obtain ⟨eps, hs, h⟩ := (good_lt_pow (n+1) K hK').toSigns
  refine ⟨eps, hs, fun H => ?_⟩
  have he : (|antiSum eps H| : ℝ) ≤ 7*((8:ℝ)^(n+1)-1) := by exact_mod_cast h H
  rw [pow_succ] at he
  linarith

/-- Uniform little-o form: for each prescribed `δ > 0`, every sufficiently large
length admits signs with absolute self-convolution at most `K * δ` everywhere. -/
theorem exists_antiSigns (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ K : ℕ in Filter.atTop, ∃ eps : Fin K → ℤ,
      (∀ i, eps i = 1 ∨ eps i = -1) ∧ ∀ H : ℕ, (|antiSum eps H| : ℝ) ≤ (K : ℝ) * δ := by
  have ht : Tendsto (fun K : ℕ => (K:ℝ)^(1/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (56/δ), eventually_gt_atTop (0:ℕ)] with K hK hpos
  obtain ⟨eps, hs, he⟩ := exists_antiSigns_rpow K
  refine ⟨eps, hs, fun H => (he H).trans ?_⟩
  have hp : (0:ℝ) < K := by exact_mod_cast hpos
  calc
    _ ≤ ((K:ℝ)^(1/4:ℝ)*δ) * (K:ℝ)^(3/4:ℝ) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).1 hK) (Real.rpow_nonneg hp.le _)
    _ = (K:ℝ)*δ := by
      rw [mul_right_comm, ← Real.rpow_add hp]
      norm_num

end Erdos66
