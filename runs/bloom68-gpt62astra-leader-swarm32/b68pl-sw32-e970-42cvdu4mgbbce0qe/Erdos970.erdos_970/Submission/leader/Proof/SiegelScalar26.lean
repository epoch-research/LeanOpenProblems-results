import Mathlib
import Submission.Proof.RhoUniform28

/-! Ineffective root selection for a family with polynomial hyperbola errors. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.SiegelScalar26

noncomputable section
open Real

/-- The explicit error made by evaluating the Mellin truncation at real `s < 1`
for a summatory error of exponent `7/8`. -/
def price (K : ℝ) (N : ℕ) (s : ℝ) : ℝ :=
  K * (N : ℝ) ^ (7 / 8 - s) * (1 + s / (s - 7 / 8))

/-- A fixed polynomial cutoff drives the error below a half, uniformly throughout the strip. -/
lemma error_small {q C : ℕ} (hq : 1 ≤ q) (hC : 1 ≤ C) {k : ℕ} {K s : ℝ}
    (hK : K ≤ (C : ℝ) * (q : ℝ) ^ k) (_hK0 : 0 ≤ K)
    (hs : 15 / 16 ≤ s) (hs' : s < 1) :
    price K ((34 * C * q) ^ (16 * (k+1))) s ≤ 1 / 2 := by
  let n := 34 * C * q
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos (by decide) hC) hq)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := zero_lt_one.trans_le hn'
  have hNC : 0 < s - 7 / 8 := by linarith
  have h17 : 1 + s / (s - 7/8) ≤ 17 := by
    have : s / (s - 7/8) ≤ 16 := (div_le_iff₀ hNC).mpr (by linarith)
    linarith
  have h17' : 0 ≤ 1 + s / (s - 7/8) := by positivity
  have he : 7 / 8 - s ≤ -(1/16 : ℝ) := by linarith
  have hz : ((n : ℝ) ^ (16*(k+1))) ^ (-(1/16):ℝ) = ((n:ℝ)^(k+1))⁻¹ := by
    rw [← Real.rpow_natCast_mul hn0.le, show (↑(16*(k+1)):ℝ)*(-(1/16)) = -(↑(k+1):ℝ) by push_cast; ring,
      Real.rpow_neg hn0.le, Real.rpow_natCast]
  have hb : 1 ≤ (n:ℝ)^(16*(k+1)) := one_le_pow₀ hn'
  have hq' : (q:ℝ) ≤ (n:ℝ) := by
    exact_mod_cast (show q ≤ n by dsimp [n]; nlinarith only [Nat.mul_le_mul_right q hC])
  have hmain : ((C:ℝ)*(q:ℝ)^k * ((n:ℝ)^(k+1))⁻¹) * 17 ≤ 1 / 2 := by
    have hC34 : 34*(C:ℝ) ≤ n := by
      dsimp [n]; push_cast
      exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hq)
    have : 34*((C:ℝ)*(q:ℝ)^k) ≤ (n:ℝ)^(k+1) := by
      rw [pow_succ, ← mul_assoc]
      calc 34 * (C:ℝ) * (q:ℝ)^k ≤ n*(n:ℝ)^k :=
            mul_le_mul hC34 (pow_le_pow_left₀ (by positivity) hq' _) (by positivity) hn0.le
        _ = _ := mul_comm _ _
    have hz' : 0 < (n:ℝ)^(k+1) := pow_pos hn0 _
    field_simp [hz'.ne']
    linarith
  unfold price
  change K*(↑(n^(16*(k+1))):ℝ)^(7/8-s)*(1+s/(s-7/8)) ≤ _
  push_cast
  calc
    _ ≤ ((C:ℝ)*(q:ℝ)^k*(((n:ℝ)^(16*(k+1)))^(-(1/16):ℝ)))*17 :=
      mul_le_mul (mul_le_mul hK (rpow_le_rpow_of_exponent_le hb he) (by positivity) (by positivity))
        h17 h17' (by positivity)
    _ ≤ _ := hz ▸ hmain

/-- Analytic inputs with a common fixed error exponent. `cross` is the fourfold residue;
its quotient by `value j` need only have sub-power growth, with the first character fixed. -/
structure Inputs (ι : Type*) where
  q : ι → ℕ
  q_pos (i : ι) : 0 < q i
  value : ι → ℝ
  value_pos (i : ι) : 0 < value i
  root : ι → ℝ → Prop
  cross : ι → ι → ℝ
  error₁ : ι → ℝ
  error₂ : ι → ι → ℝ
  error₁_nn (i : ι) : 0 ≤ error₁ i
  error₂_nn (i j : ι) : 0 ≤ error₂ i j
  polynomial : ∃ C k : ℕ, 1 ≤ C ∧
    (∀ i, error₁ i ≤ (C:ℝ)*(q i:ℝ)^k) ∧
    (∀ i j, error₂ i j ≤ (C:ℝ)*((q i*q j:ℕ):ℝ)^k)
  root_test (i : ι) {s : ℝ} {N : ℕ} (hs : 7 / 8 < s) (hs' : s < 1) (hN : 0 < N) :
    value i * (N:ℝ)^(1-s)/(1-s) + price (error₁ i) N s < 1 →
    ∃ β : ℝ, s < β ∧ β < 1 ∧ root i β
  cross_test {i j : ι} (hne : i ≠ j) {β : ℝ} {N : ℕ}
    (hβ : 7 / 8 < β) (hβ' : β < 1) (hN : 0 < N) (hz : root i β)
    (he : price (error₂ i j) N β ≤ 1/2) :
    (1-β)/(2*(N:ℝ)^(1-β)) ≤ cross i j
  cross_subpower (i : ι) {ε : ℝ} (hε : 0 < ε) : ∃ B : ℝ, 0 < B ∧
    ∀ j, i ≠ j → cross i j ≤ B*(q j:ℝ)^ε*value j

private lemma unprice {q t d : ℕ} {δ B η ε v : ℝ} (hq : 0 < q) (ht : 0 < t) (hδ : 0 < δ)
    (hB : 0 < B) (hε : (d:ℝ)*δ+η ≤ ε)
    (h : δ/(2*(((t*q)^d:ℕ):ℝ)^δ) ≤ B*(q:ℝ)^η*v) :
    δ / (2*B*(t:ℝ)^((d:ℝ)*δ)) * (q:ℝ)^(-ε) ≤ v := by
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast hq
  have ht0 : 0 < (t:ℝ) := by exact_mod_cast ht
  have hq1 : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hv := h
  push_cast at hv
  rw [←rpow_natCast_mul (mul_nonneg ht0.le hq0.le), mul_rpow ht0.le hq0.le] at hv
  have hv' := (div_le_iff₀ (by positivity)).mp hv
  calc
    _ ≤ δ/(2*B*(t:ℝ)^((d:ℝ)*δ)) * (q:ℝ)^(-((d:ℝ)*δ+η)) := by
      gcongr

    _ ≤ v := by
      rw [rpow_neg hq0.le, ←div_eq_mul_inv, div_div, rpow_add hq0]
      apply (div_le_iff₀ (by positivity)).mpr
      convert hv' using 1; ring

/-- Siegel's ineffective selection: the lower constant uses the first exceptional zero
if there is one, but the exponent is uniform across the family. -/
theorem Inputs.siegel {ι : Type*} (S : Inputs ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, c*(S.q i:ℝ)^(-ε) ≤ S.value i := by
  obtain ⟨C,k,hC,h₁,h₂⟩ := S.polynomial
  let A := 34*C
  let d := 16*(k+1)
  let δ := min (1/32 : ℝ) (ε/(2*(d:ℝ)))
  have hA : 0 < A := Nat.mul_pos (by decide) hC
  have hd : 0 < (d:ℝ) := by dsimp [d]; positivity
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hs : 15/16 ≤ (1-δ:ℝ) := by have := min_le_left (1/32 : ℝ) (ε/(2*(d:ℝ))); dsimp [δ]; linarith
  have hδε : (d:ℝ)*δ ≤ ε/2 := by
    have := (le_div_iff₀ (show 0 < 2*(d:ℝ) by positivity)).mp (min_le_right (1/32:ℝ) (ε/(2*(d:ℝ))))
    dsimp [δ]; linarith
  by_cases h : ∃ i β, 1 - δ < β ∧ β < 1 ∧ S.root i β
  · obtain ⟨i,β,hβ,hβ',hi⟩ := h
    obtain ⟨B,hB,hB'⟩ := S.cross_subpower i (show 0<ε/2 by positivity)
    let t := A*S.q i
    have ht : 0 < t := Nat.mul_pos hA (S.q_pos i)
    have hβδ : 0 < 1-β := sub_pos.mpr hβ'
    let c := (1-β) / (2*B*(t:ℝ)^((d:ℝ)*(1-β)))
    have hc : 0 < c := by dsimp [c]; positivity
    refine ⟨min c (S.value i),lt_min hc (S.value_pos i),fun j ↦ ?_⟩
    have hq : 0 < S.q j := S.q_pos j
    have hq1 : 1 ≤ (S.q j:ℝ) := by exact_mod_cast hq
    by_cases hne : i=j
    · subst j
      have hpow : (S.q i:ℝ)^(-ε) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hq1 (neg_nonpos.mpr hε.le)
      exact (mul_le_mul (min_le_right ..) hpow (by positivity) (S.value_pos i).le).trans (mul_one _).le
    · let N := (t * S.q j)^d
      have hqq : 0 < S.q i*S.q j := Nat.mul_pos (S.q_pos i) hq
      have hN : 0 < N := Nat.pow_pos (Nat.mul_pos ht hq)
      have he := error_small hqq hC (h₂ i j) (S.error₂_nn i j) (le_trans hs hβ.le) hβ'
      have he' : price (S.error₂ i j) N β ≤ 1/2 := by simpa only [N,t,A,d,Nat.mul_assoc] using he
      have hlo := (S.cross_test hne (by linarith) hβ' hN hi he').trans (hB' j hne)
      calc
        _ ≤ c*(S.q j:ℝ)^(-ε) := by gcongr; exact min_le_left ..
        _ ≤ S.value j := by
          have hβδ' : 1-β ≤ δ := by linarith
          exact unprice hq ht hβδ hB (by linarith [mul_le_mul_of_nonneg_left hβδ' hd.le]) hlo
  · let c := δ / (2*1*(A:ℝ)^((d:ℝ)*δ))
    have hc : 0 < c := by dsimp [c]; positivity
    refine ⟨c,hc,fun i ↦ ?_⟩
    have hq := S.q_pos i
    let N := (A * S.q i)^d
    have hN : 0 < N := Nat.pow_pos (Nat.mul_pos hA hq)
    have he : price (S.error₁ i) N (1-δ) ≤ 1/2 := error_small hq hC (h₁ i) (S.error₁_nn i) hs (by linarith)
    have hnon : 1 ≤ S.value i * (N:ℝ)^δ/δ + price (S.error₁ i) N (1-δ) := by
      by_contra! hh
      apply h
      exact ⟨i,S.root_test i (by linarith) (by linarith) hN (by simpa using hh)⟩
    have hib : 1/2 ≤ S.value i*(N:ℝ)^δ/δ := by linarith
    have hprod := (le_div_iff₀ hδ).mp hib
    apply unprice hq hA hδ zero_lt_one (show (d:ℝ)*δ+0 ≤ ε by linarith)
    simp only [rpow_zero, mul_one]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith

end
end Erdos970.SiegelScalar26
