import Submission.Proof.Supply126Count

/-! # A two-mark Chebyshev estimate before squarefree restriction -/
namespace Erdos970.Research.Supply126
open Finset
noncomputable section

private def hit (p n : ℕ) : ℝ := if p ∣ n then 1 else 0
private theorem sum_hit (A : Finset ℕ) (p : ℕ) : ∑ n ∈ A, hit p n = (mult A p).card := by
  simp only [hit,mult,natCast_card_filter]
private theorem sum_slots (S : Finset ℕ) (n : ℕ) : ∑ p ∈ S, hit p n = (marks S n).card := by
  simp only [hit,marks,natCast_card_filter]

/-- Distinct marked primes count multiples of their product, even when that
product exceeds the interval. The diagonal counts just one prime. -/
theorem pair_count (A : Finset ℕ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    ((mult A p).filter (q ∣ ·)).card = (mult A (if p=q then p else p*q)).card := by
  congr 1; ext n
  by_cases h : p=q
  · subst q; simp [mult]
  · have hc := (Nat.coprime_primes hp hq).mpr h
    simp only [if_neg h,mult,mem_filter,and_assoc]
    exact and_congr_right fun _ => ⟨fun ⟨h₁,h₂⟩ => hc.mul_dvd_of_dvd_of_dvd h₁ h₂, fun hh => ⟨(dvd_mul_right ..).trans hh,(dvd_mul_left ..).trans hh⟩⟩

private theorem first_lower (V : ℕ) (S : Finset ℕ) :
    V * recip S - S.card ≤ ∑ n ∈ dyad V, ((marks S n).card:ℝ) := by
  simp_rw [← sum_slots]; rw [sum_comm]; simp_rw [sum_hit]
  calc _ = ∑ p ∈ S, (V*(p:ℝ)⁻¹-1) := by simp [recip,mul_sum,sum_sub_distrib]
       _ ≤ _ := sum_le_sum fun p _ => (mult_bounds V p).1

private theorem pair_upper (V p q : ℕ) (hp : p.Prime) (hq : q.Prime) :
    (∑ n ∈ dyad V, hit p n * hit q n) ≤
      V*(p:ℝ)⁻¹*(q:ℝ)⁻¹ + (if p=q then V*(p:ℝ)⁻¹ else 0) + 1 := by
  have he : (∑ n ∈ dyad V, hit p n * hit q n) = (((mult (dyad V) p).filter (q ∣ ·)).card:ℝ) := by
    simp only [hit,ite_mul,one_mul,zero_mul,← sum_filter]
    simp only [mult,sum_const,nsmul_eq_mul,mul_one]
  rw [he, pair_count _ hp hq]
  split_ifs with h
  · exact (mult_bounds V p).2.trans (by
      have : 0 ≤ (V:ℝ)*(p:ℝ)⁻¹*(q:ℝ)⁻¹ := by positivity
      linarith only [this])
  · simpa [Nat.cast_mul,mul_inv_rev,mul_assoc,mul_comm,mul_left_comm] using (mult_bounds V (p*q)).2

/-- Unnormalised centered second moment; the explicit error is at most `3 #S²`.
No squarefree equidistribution, no hypothesis about the locations of the primes. -/
theorem slot_variance (V : ℕ) {S : Finset ℕ} (prime : ∀ p ∈ S, p.Prime) :
    (∑ n ∈ dyad V, (((marks S n).card:ℝ)-recip S)^2) ≤ V*recip S + 3*(S.card:ℝ)^2 := by
  let m := recip S
  have hm : 0 ≤ m := sum_nonneg fun p _ => inv_nonneg.mpr p.cast_nonneg
  have hbound : m ≤ S.card := calc
    _ ≤ ∑ _p ∈ S, (1:ℝ) := sum_le_sum fun p hp => inv_le_one_of_one_le₀ (by exact_mod_cast (prime p hp).pos)
    _ = _ := by simp
  have hm2 : (∑ n ∈ dyad V, ((marks S n).card:ℝ)^2) ≤ V*m*m + V*m + (S.card:ℝ)^2 := calc
    _ = ∑ p ∈ S, ∑ q ∈ S, ∑ n ∈ dyad V, hit p n*hit q n := by
      simp_rw [sq, ← sum_slots, sum_mul, mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro _ _; rw [sum_comm]
    _ ≤ ∑ p ∈ S, ∑ q ∈ S, (V*(p:ℝ)⁻¹*(q:ℝ)⁻¹ + (if p=q then V*(p:ℝ)⁻¹ else 0) + 1) :=
      sum_le_sum fun p hp => sum_le_sum fun q hq => pair_upper V p q (prime p hp) (prime q hq)
    _ = _ := by simp [m,recip,sum_add_distrib,← mul_sum,← sum_mul,sq]
  have h₁ := mul_le_mul_of_nonneg_left (first_lower V S) (show 0 ≤ 2*m by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hbound (Nat.cast_nonneg (α := ℝ) S.card)
  have he : (∑ n ∈ dyad V, (((marks S n).card:ℝ)-m)^2) =
      (∑ n ∈ dyad V, ((marks S n).card:ℝ)^2) - 2*m*(∑ n ∈ dyad V, ((marks S n).card:ℝ)) + V*m^2 := by
    simp_rw [show ∀ x:ℝ, (x-m)^2=x^2-2*m*x+m^2 by intro x; ring]
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum]; simp
  change _ ≤ (V:ℝ)*m+3*(S.card:ℝ)^2
  rw [he]; change 2*m*((V:ℝ)*m-S.card) ≤ _ at h₁
  linarith only [hm2,h₁,h₂]

/-- A lower margin `32r` is enough; the full small bank has limiting mass `40r`.
The constants, in particular the rejected fraction, do not grow with `r`. -/
theorem few_slots {V r : ℕ} {S : Finset ℕ} (prime : ∀ p ∈ S, p.Prime) (hr : 1 ≤ r)
    (mass : 32*(r:ℝ) ≤ recip S) (rounding : 3*(S.card:ℝ)^2 ≤ V) :
    (((dyad V).filter (fun n => (marks S n).card < r)).card:ℝ) ≤ V/28 := by
  let F := (dyad V).filter (fun n => (marks S n).card < r)
  let m := recip S
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hm : (32:ℝ) ≤ m := by dsimp [m]; linarith
  have hsq : 28*(m+1) ≤ (m-r)^2 := by
    have h₁ : 0 ≤ (m-32*r)*(m+30*r-28) := mul_nonneg (by linarith only [mass]) (by linarith only [hm,hr'])
    have h₂ : 0 ≤ ((r:ℝ)-1)*(961*r+65) := mul_nonneg (by linarith) (by positivity)
    nlinarith only [h₁,h₂,hr']
  have h : (F.card:ℝ)*(m-r)^2 ≤ (V:ℝ)*(m+1) := calc
    _ = ∑ _n ∈ F, (m-r)^2 := by simp
    _ ≤ ∑ n ∈ F, (((marks S n).card:ℝ)-m)^2 := by
      refine sum_le_sum fun n hn => ?_
      have hc : ((marks S n).card:ℝ) < r := by exact_mod_cast (mem_filter.mp hn).2
      nlinarith only [sq_nonneg ((r:ℝ)-(marks S n).card),
        mul_nonneg (sub_nonneg.mpr hc.le) (show 0 ≤ m-r by linarith only [mass,hr'])]
    _ ≤ ∑ n ∈ dyad V, (((marks S n).card:ℝ)-m)^2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => sq_nonneg _
    _ ≤ _ := (slot_variance V prime).trans (by change _ ≤ (V:ℝ)*(recip S+1); linarith only [rounding])
  have hh := (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℝ) F.card)).trans h
  have := (mul_le_mul_iff_left₀ (show 0 < m+1 by linarith)).mp
    (show 28*(F.card:ℝ)*(m+1) ≤ V*(m+1) by linarith only [hh])
  change (F.card:ℝ) ≤ _; linarith only [this]

end
end Erdos970.Research.Supply126
