import Submission.Necessary
import Submission.Trunc
import Submission.PrimesBlock

/-! # Sieve for the number of possible witnesses in any interval

For every `K ≥ 2` and `a ≥ 2` such that `2*K+2 ≤ 2^a`, among the
terms of any interval of length at least `threshold K a` lying above `2*K`,
at most one in `2^K` can satisfy the divisor bound. The threshold is
exponential in a polynomial in `K` when `a` is chosen minimally.

See also `power_bound`, specializing to `K = 2^m` and interval
length at least `2^(K^7)`.
-/

namespace Erdos647.Interval
open Finset
noncomputable section

variable {P : Finset ℕ} {n K a H b Z r : ℕ}

/-- Test only shifts in `[1, 2*K]`. -/
def Short (K n : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ 2*K → (n-k).divisors.card ≤ k+2

theorem short_of_fits (h : Fits n) (hn : 2*K < n) : Short K n :=
  fun k h₁ h₂ ↦ h k h₁ (h₂.trans_lt hn)

private lemma card_pf (n : ℕ) (hn : 0 < n) :
    2^n.primeFactors.card ≤ n.divisors.card := by
  rw [← card_powerset]
  apply card_le_card_of_injOn (fun s : Finset ℕ ↦ ∏ p ∈ s, p)
  · intro s hs
    exact Nat.mem_divisors.mpr ⟨(prod_dvd_prod_of_subset s n.primeFactors id
      (mem_powerset.mp hs)).trans (Nat.prod_primeFactors_dvd _),hn.ne'⟩
  · intro s hs s' hs' he
    have h (u : Finset ℕ) (hu : u ∈ n.primeFactors.powerset) :
        (∏ p ∈ u, p).primeFactors = u := Nat.primeFactors_prod fun _ hp ↦
          Nat.prime_of_mem_primeFactors (mem_powerset.mp hu hp)
    exact (h s hs).symm.trans ((congrArg Nat.primeFactors he).trans (h s' hs'))

private lemma hit_count (hp : ∀ p ∈ P, Nat.Prime p ∧ 2*K < p) (hn : 2*K < n)
    (hf : Short K n) (ha : 2*K+2 ≤ 2^a) :
    (P.filter fun p ↦ n%p ∈ Icc 1 (2*K)).card ≤ 2*K*a := by
  have hsub : (P.filter fun p ↦ n%p ∈ Icc 1 (2*K)) ⊆
      (Icc 1 (2*K)).biUnion fun k ↦ (n-k).primeFactors := by
    intro p h
    obtain ⟨hP,hk⟩ := mem_filter.mp h
    have hlt := (mem_Icc.mp hk).2.trans_lt hn
    refine mem_biUnion.mpr ⟨n%p,hk,Nat.mem_primeFactors.mpr ⟨(hp p hP).1,?_,by omega⟩⟩
    exact (Nat.modEq_iff_dvd' hlt.le).mp (by simp [Nat.ModEq])
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  have hc (k : ℕ) (hk : k ∈ Icc 1 (2*K)) : (n-k).primeFactors.card ≤ a := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hk
    have hu := hf k h₁ h₂
    have hx := (card_pf (n-k) (by omega)).trans (hu.trans ((Nat.add_le_add_right h₂ 2).trans ha))
    exact (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp hx
  simpa [Nat.card_Icc] using sum_le_sum hc

private lemma weight_lower (hp : ∀ p ∈ P, Nat.Prime p ∧ 2*K < p) (hn : 2*K < n)
    (hf : Short K n) (ha : 2*K+2 ≤ 2^a) :
    ((2:ℝ)^(2*K*a))⁻¹ ≤ ∏ p ∈ P, (1 - hit K n p) := by
  have he (p : ℕ) : 1 - hit K n p = if n%p ∈ Icc 1 (2*K) then (2:ℝ)⁻¹ else 1 := by
    unfold hit
    split <;> norm_num
  simp_rw [he]
  rw [← prod_filter, prod_const, inv_pow]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (hit_count hp hn hf ha))

private lemma main_upper (hp : ∀ p ∈ P, Nat.Prime p ∧ 2*K < p)
    (hP : (∏ p ∈ P, (1 - (p:ℝ)⁻¹)) ≤ ((2:ℝ)^(3*a))⁻¹) :
    (∏ p ∈ P, (1 - (K:ℝ)/p)) ≤ ((2:ℝ)^(3*K*a))⁻¹ := by
  have bound (p : ℕ) (hm : p ∈ P) : 0 ≤ 1 - (K:ℝ)/p := by
    have h := (hp p hm).2
    rw [sub_nonneg, div_le_one (by exact_mod_cast (hp p hm).1.pos : (0:ℝ)<p)]
    exact_mod_cast (show K ≤ p by omega)
  have mono (p : ℕ) (hm : p ∈ P) : 1 - (K:ℝ)/p ≤ (1 - (p:ℝ)⁻¹)^K := by
    have h : (p:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (hp p hm).1.one_le)
    simpa only [div_eq_mul_inv, mul_neg, sub_eq_add_neg] using
      (one_add_mul_le_pow (by linarith : -2 ≤ -(p:ℝ)⁻¹) K)
  apply (prod_le_prod bound mono).trans
  rw [prod_pow, show 3*K*a = 3*a*K by ring, pow_mul, ← inv_pow]
  exact pow_le_pow_left₀ (prod_nonneg fun p hm ↦ sub_nonneg.mpr
    (inv_le_one_of_one_le₀ (by exact_mod_cast (hp p hm).1.one_le))) hP _

private lemma tail_upper (hp : ∀ p ∈ P, Nat.Prime p ∧ 2*K < p)
    (hP : ((2:ℝ)*2^(3*a))⁻¹ ≤ ∏ p ∈ P, (1 - (p:ℝ)⁻¹)) (ha : 2 ≤ a) :
    (∏ p ∈ P, (1 + 2*((K:ℝ)/p))) / 2^(12*K*a) ≤ ((2:ℝ)^(3*K*a))⁻¹ := by
  have mono (p : ℕ) (hm : p ∈ P) : 1 + 2*((K:ℝ)/p) ≤ ((1 - (p:ℝ)⁻¹)⁻¹)^(2*K) := by
    have ho : (p:ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (hp p hm).1.one_lt)
    have hl : 1 + (p:ℝ)⁻¹ ≤ (1 - (p:ℝ)⁻¹)⁻¹ := by
      rw [← one_div (1 - (p:ℝ)⁻¹), le_div_iff₀ (by linarith)]
      nlinarith [sq_nonneg (p:ℝ)⁻¹]
    calc
      _ = 1 + ((2*K:ℕ):ℝ) * (p:ℝ)⁻¹ := by push_cast; ring
      _ ≤ (1 + (p:ℝ)⁻¹)^(2*K) := one_add_mul_le_pow (by linarith [show 0 ≤ (p:ℝ)⁻¹ by positivity]) _
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hl _
  have hu := prod_le_prod (fun p (_ : p ∈ P) ↦ by positivity) mono
  rw [prod_pow, prod_inv_distrib] at hu
  have hh := inv_anti₀ (by positivity) hP
  rw [inv_inv, ← pow_succ' (2:ℝ)] at hh
  have hb := hu.trans (pow_le_pow_left₀ (inv_nonneg.mpr ((by positivity : (0:ℝ) ≤
    ((2:ℝ)*2^(3*a))⁻¹).trans hP)) hh (2*K))
  rw [← pow_mul] at hb
  rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  refine (mul_le_mul_of_nonneg_right hb (by positivity : (0:ℝ) ≤ 2^(3*K*a))).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by nlinarith [Nat.mul_le_mul_left K ha])

/-- A sufficient length for a uniform `2^K` saving. -/
def threshold (K a : ℕ) : ℕ :=
  2^(3*K*a) * (2^(2*(2*K)*2^(3*a)))^(2*(12*K*a))

/-- Uniform count for the shifted divisor condition. No bound on the left
endpoint `b` is needed: `S` can be any selection of candidates above `2*K`
from the interval. -/
theorem uniform_short (hK : 2 ≤ K) (ha : 2 ≤ a) (hka : 2*K+2 ≤ 2^a)
    (hH : threshold K a ≤ H) {S : Finset ℕ} (hS : S ⊆ range H)
    (hs : ∀ i ∈ S, 2*K < b+i ∧ Short K (b+i)) :
    S.card * 2^K ≤ H := by
  let Z := 2^(2*(2*K)*2^(3*a))
  have ht : 1 < (2:ℕ)^(3*a) := one_lt_pow₀ (by decide) (by omega)
  obtain ⟨P,hp,h₁,h₂⟩ := prime_block (2*K) _ Z (by omega) ht rfl
  push_cast at h₁ h₂
  have hpr (p : ℕ) (hm : p ∈ P) := And.intro (hp p hm).1 (hp p hm).2.1
  have hmain := main_upper hpr h₂
  have htail := tail_upper hpr h₁ ha
  have hu := weight_sum hp (by exact Nat.one_le_pow _ _ (by decide))
    (show Even (12*K*a) from (Even.mul_right (Even.mul_right (by decide) K) a)) b H
  have hr : (Z:ℝ)^(2*(12*K*a)) ≤ H * ((2:ℝ)^(3*K*a))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact_mod_cast hH
  have hlo : (S.card:ℝ)*((2:ℝ)^(2*K*a))⁻¹ ≤
      ∑ i ∈ range H, ∏ p ∈ P, (1 - hit K (b+i) p) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum (s := S) fun i hi ↦ weight_lower (P := P) hpr
      (hs i hi).1 (hs i hi).2 hka).trans ?_
    exact sum_le_sum_of_subset_of_nonneg hS fun i _ _ ↦ prod_nonneg fun p _ ↦
      sub_nonneg.mpr (hit_mem _ _ _).2
  have hb : (S.card:ℝ)*((2:ℝ)^(2*K*a))⁻¹ ≤ 3 * (H * ((2:ℝ)^(3*K*a))⁻¹) := by
    have hx := mul_le_mul_of_nonneg_left (add_le_add hmain htail) (Nat.cast_nonneg (α := ℝ) H)
    linarith only [hlo.trans hu, hx, hr]
  rw [← mul_assoc, ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀
    (by positivity) (by positivity), show 3*K*a = K*a+2*K*a by ring,
    pow_add, ← mul_assoc, mul_le_mul_iff_of_pos_right (by positivity)] at hb
  have hb' : S.card * 2^(K*a) ≤ 3 * H := by exact_mod_cast hb
  have he : 2+K ≤ K*a := by nlinarith
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 3)
  calc
    3 * (S.card * 2^K) ≤ S.card * 2^(2+K) := by
      rw [pow_add, mul_left_comm S.card]
      exact Nat.mul_le_mul_right _ (by decide)
    _ ≤ S.card * 2^(K*a) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he)
    _ ≤ _ := hb'

theorem uniform (hK : 2 ≤ K) (ha : 2 ≤ a) (hka : 2*K+2 ≤ 2^a)
    (hH : threshold K a ≤ H) {S : Finset ℕ} (hS : S ⊆ range H)
    (hs : ∀ i ∈ S, 2*K < b+i ∧ Fits (b+i)) :
    S.card * 2^K ≤ H := by
  exact uniform_short (b := b) hK ha hka hH hS fun i hi ↦
    ⟨(hs i hi).1,short_of_fits (hs i hi).2 (hs i hi).1⟩

private lemma bound_threshold {m : ℕ} (hm : 14 ≤ m) :
    threshold (2^m) (m+2) ≤ 2^((2^m)^7) := by
  let K := 2^m
  have hk : 16384 ≤ K := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hm
  have hl : m+2 ≤ K := by
    unfold K
    clear hk
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih => rw [pow_succ]; omega
  have he : 2^(3*(m+2)) = K^3 * 64 := by
    rw [mul_comm 3, pow_mul, pow_add, mul_pow]; rfl
  rw [threshold, ← pow_mul, ← pow_add, he]
  apply Nat.pow_le_pow_right (by decide)
  change 3*K*(m+2) + 2*(2*K)*(K^3*64)*(2*(12*K*(m+2))) ≤ K^7
  calc
    _ = 3*K*(m+2)+6144*K^5*(m+2) := by ring
    _ ≤ 3*K*K + 6144*K^5*K := by gcongr
    _ ≤ 3*K^6+6144*K^6 := by
      have : K^2 ≤ K^6 := Nat.pow_le_pow_right (by omega) (by decide)
      nlinarith
    _ ≤ K^7 := by
      rw [← add_mul, pow_succ' K 6]
      exact Nat.mul_le_mul_right _ (by omega)

/-- In *every* interval of length at least `2^(K^7)` above `2*K`,
when `K = 2^m` and `m ≥ 14`, at most a fraction `2^(-K)` of all
integers can satisfy the conjectured inequality. -/
theorem power_bound_short {m : ℕ} (hm : 14 ≤ m) (hH : 2^((2^m)^7) ≤ H)
    {S : Finset ℕ} (hS : S ⊆ range H)
    (hs : ∀ i ∈ S, 2*2^m < b+i ∧ Short (2^m) (b+i)) :
    S.card * 2^(2^m) ≤ H := by
  have hk : 2 ≤ 2^m := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ m)
  exact uniform_short hk (by omega : 2 ≤ m+2) (by rw [pow_add]; omega)
    ((bound_threshold hm).trans hH) hS hs

theorem power_bound {m : ℕ} (hm : 14 ≤ m) (hH : 2^((2^m)^7) ≤ H)
    {S : Finset ℕ} (hS : S ⊆ range H)
    (hs : ∀ i ∈ S, 2*2^m < b+i ∧ Fits (b+i)) :
    S.card * 2^(2^m) ≤ H := by
  exact power_bound_short (b := b) hm hH hS fun i hi ↦
    ⟨(hs i hi).1,short_of_fits (hs i hi).2 (hs i hi).1⟩

end
end Erdos647.Interval
