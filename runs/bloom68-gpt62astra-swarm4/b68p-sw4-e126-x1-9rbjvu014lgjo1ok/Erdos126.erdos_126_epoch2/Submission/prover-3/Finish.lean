import FormalConjecturesUtil

/-! From a polynomial cardinality bound for positive sets to the logarithmic limit. -/

open Filter

namespace Erdos126

def sumProd (A : Finset ℕ) : ℕ := ∏ ⟨a, b⟩ ∈ A.offDiag, (a+b)

lemma sumProd_ne_zero (A : Finset ℕ) : sumProd A ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro ⟨a,b⟩ hab
  have h := (Finset.mem_offDiag.mp hab).2.2
  dsimp at h ⊢
  omega

lemma primeFactors_add_subset {A : Finset ℕ} {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    (a+b).primeFactors ⊆ (sumProd A).primeFactors := by
  apply Nat.primeFactors_mono _ (sumProd_ne_zero A)
  exact Finset.dvd_prod_of_mem (fun z : ℕ×ℕ => z.1+z.2) ((Finset.mem_offDiag (x:=(a,b))).mpr ⟨ha,hb,hab⟩)

lemma realize_card_lower (f : ℕ → ℕ)
    (hf : ∀ n, IsGreatest { m | ∀ A : Finset ℕ, A.card = n → m ≤ (sumProd A).primeFactors.card } (f n))
    (n : ℕ) : ∃ A : Finset ℕ, A.card = n ∧ (sumProd A).primeFactors.card ≤ f n := by
  by_contra! hn
  have hh : f n + 1 ∈ { m | ∀ A : Finset ℕ, A.card = n → m ≤ (sumProd A).primeFactors.card } := by
    intro A hc
    exact hn A hc
  exact (Nat.not_succ_le_self _) ((hf n).2 hh)

lemma poly_log_limit {f : ℕ → ℕ} {D k : ℕ}
    (hD : ∀ᶠ n in atTop, n ≤ D * (f n + 1)^k) :
    Tendsto (fun n => f n / Real.log n) atTop atTop := by
  apply tendsto_atTop.2
  intro c
  let T : ℝ := (D+1 : ℝ) * (|c|+2)^k
  have hT : 0 < T := by dsimp [T]; positivity
  have hlog : ∀ᶠ n : ℕ in atTop, (Real.log n)^k ≤ (1 / (2*T)) * (n:ℝ) := by
    have h := (Real.isLittleO_pow_log_id_atTop (n:=k)).comp_tendsto tendsto_natCast_atTop_atTop
    have hb := h.bound (show 0 < 1/(2*T) by positivity)
    filter_upwards [hb] with n hn
    simpa [Function.comp_def, Real.norm_of_nonneg, abs_of_nonneg (Real.log_natCast_nonneg n)] using hn
  have hlogbig : ∀ᶠ n : ℕ in atTop, (1:ℝ) ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hD,hlog,hlogbig,eventually_ge_atTop 1] with n hn hsmall hbig h1
  have hpos : 0 < Real.log n := by linarith
  rw [le_div_iff₀ hpos]
  by_contra! hx
  have hcast : (n:ℝ) ≤ (D:ℝ) * ((f n:ℝ) + 1)^k := by exact_mod_cast hn
  have hcf : c ≤ |c| := le_abs_self _
  have hmul := mul_le_mul_of_nonneg_right hcf hpos.le
  have hbase : (f n:ℝ)+1 ≤ (|c|+2)*Real.log n := by linarith
  have hf := pow_le_pow_left₀ (show 0 ≤ (f n:ℝ)+1 by positivity) hbase k
  rw [mul_pow] at hf
  have hxT : (n:ℝ) ≤ T * (Real.log n)^k := by
    calc _ ≤ _ := hcast
         _ ≤ D * ((|c|+2)^k*(Real.log n)^k) := mul_le_mul_of_nonneg_left hf (by positivity)
         _ ≤ _ := by dsimp [T]; nlinarith [mul_nonneg (show 0 ≤ (|c|+2)^k by positivity) (pow_nonneg hpos.le k)]
  have hbad := mul_le_mul_of_nonneg_left hsmall hT.le
  field_simp [hT.ne'] at hbad
  have hnpos : (0:ℝ) < n := by exact_mod_cast h1
  nlinarith

lemma limit_of_polynomial_card_bound (D k : ℕ)
    (hbnd : ∀ (A S : Finset ℕ), (∀ a ∈ A, 0 < a) → 2 ≤ A.card →
      (∀ p ∈ S, Nat.Prime p) →
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a+b).primeFactors ⊆ S) →
      A.card ≤ D * (S.card + 1)^k)
    (f : ℕ → ℕ)
    (hf : ∀ n, IsGreatest { m | ∀ A : Finset ℕ, A.card = n → m ≤ (sumProd A).primeFactors.card } (f n)) :
    Tendsto (fun n => f n / Real.log n) atTop atTop := by
  apply poly_log_limit (D:=D+1) (k:=k)
  filter_upwards [eventually_ge_atTop 3] with n hn
  obtain ⟨A, hcard, hfA⟩ := realize_card_lower f hf n
  let B := A.erase 0
  have hsize : n ≤ B.card + 1 := by
    by_cases h0 : 0 ∈ A
    · simp [B, h0, hcard]; omega
    · simp [B, Finset.erase_eq_of_notMem h0, hcard]
  have hpos : ∀ a ∈ B, 0 < a := fun _ ha => Nat.pos_of_ne_zero (Finset.mem_erase.mp ha).1
  have hS := hbnd B (sumProd A).primeFactors hpos (by omega) (fun p hp => Nat.prime_of_mem_primeFactors hp)
    (fun _ ha _ hb hab => primeFactors_add_subset (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb) hab)
  have hh := Nat.pow_le_pow_left (Nat.add_le_add_right hfA 1) k
  have hk := Nat.mul_le_mul_left D hh
  have hh1 : 0 < (f n + 1)^k := pow_pos (by omega) _
  rw [Nat.add_mul, Nat.one_mul]
  omega

end Erdos126
