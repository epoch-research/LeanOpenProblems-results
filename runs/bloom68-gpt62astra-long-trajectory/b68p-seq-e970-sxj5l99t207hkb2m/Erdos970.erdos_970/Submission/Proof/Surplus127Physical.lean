import Submission.Proof.Surplus127Conductors
import Submission.Proof.ClassSmooth126

/-! Window integration and exact cancellation of **all** zero modes, including
shared-prime monomials. The CRT lift is only used in physical offset coordinates. -/
namespace Erdos970.Research.Surplus127
open Finset Supply126 ClassSmooth126 Brun
noncomputable section

private theorem count_period {s M : ℕ} (hs : 0<s) (dv : s ∣ M) :
    ∑ n ∈ range M, hit n s = (M:ℝ)/s := by
  have h (n : ℕ) : s ∣ n ↔ n ≡ 0 [MOD s] := Nat.modEq_zero_iff_dvd.symm
  simp only [hit,h,sum_boole,← Nat.count_eq_card_filter_range,Nat.count_modEq_card _ hs,Nat.mod_eq_zero_of_dvd dv,
    Nat.zero_mod,lt_self_iff_false,if_false,add_zero,Nat.cast_div_charZero dv]

namespace Family
variable (F : Family)

theorem zero_sum : ∑ i ∈ F.indices, F.coeff i / cond i = phiMass F.J := by
  let M := denom F.primes
  have hsq := period_square (fun _ => 0) (fun j => F.sf (j:=j)) (fun j => F.support_sub (j:=j)) (fun _ => Nat.prime_of_mem_primesLE)
  have hx (n : ℕ) : (∑ j ∈ F.J, Xterm (fun a => n%a=(0:ℕ)%a) j)^2 = ∑ i ∈ F.indices, F.coeff i * hit n (cond i) := by
    simpa only [Nat.zero_mod,Nat.dvd_iff_mod_eq_zero] using F.expansion n
  change _ = (M:ℝ)*phiMass F.J at hsq
  have eqn : (M:ℝ)*(∑ i ∈ F.indices, F.coeff i / cond i) = M*phiMass F.J := calc
    _ = ∑ i ∈ F.indices, F.coeff i * (∑ n ∈ range M, hit n (cond i)) := by
        rw [mul_sum]; apply sum_congr rfl; intro i hi; rw [count_period (F.cond_pos hi) (F.cond_dvd hi)]; ring
    _ = ∑ n ∈ range M, ∑ i ∈ F.indices, F.coeff i * hit n (cond i) := by simp only [mul_sum]; rw [sum_comm]
    _ = _ := by simp_rw [← hx]; exact hsq
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr F.period_pos.ne') eqn

/-- Installed digits come from the same physical word. It suffices to
supply the lift on the owner and on primes that the score actually tests. -/
theorem energy_eq {p : ℕ} (hp : p.Prime) (above : F.cap < p) (N b k R : ℕ) (ρ : (s : ℕ) → ZMod s)
    (row : (R:ZMod p)=ρ p) (digits : ∀ j ∈ F.J, ∀ l ∈ j.primeFactors, (R:ZMod l)=ρ l) :
    energy N b k p F.J ρ = ∑ i ∈ F.indices, F.coeff i * cell N b k (R:ZMod (p*cond i)) := by
  apply energy_classes F.indices (fun i => p*cond i) (fun _ => (R:_))
  intro x _
  have sx : score F.J ρ x = ∑ j ∈ F.J, Xterm (· ∣ dist R x) j := by
    apply sum_congr rfl; intro j hj; apply prod_congr rfl; intro l hl
    have iff : (x:ZMod l)=ρ l ↔ l ∣ dist R x := by rw [← digits j hj l hl]; exact test_iff ..
    by_cases h : l ∣ dist R x <;> simp [iff,h]
  have tests (d : ℕ) : (if (x:ZMod d)=(R:ZMod d) then (1:ℝ) else 0) = hit (dist R x) d := by simp [test_iff,hit]
  simp_rw [tests]; rw [sx,F.expansion,← row]
  trans hit (dist R x) p * (∑ i ∈ F.indices, F.coeff i * hit (dist R x) (cond i))
  · by_cases h : (x:ZMod p)=(R:ZMod p)
    · simp [h,hit,(test_iff ..).mp h]
    · simp [h,hit,mt (test_iff ..).mpr h]
  rw [mul_sum]; apply sum_congr rfl; intro i hi
  have hc := Nat.Coprime.of_dvd_right (F.cond_dvd hi) (F.owner_coprime hp above)
  rw [← hc.lcm_eq_mul,← hit_lcm]; ring

/-- Actual raw surplus as the signed sum of *centered* real cell counts. -/
theorem centered_eq {p : ℕ} (hp : p.Prime) (above : F.cap < p) (N b k R : ℕ) (ρ : (s : ℕ) → ZMod s)
    (row : (R:ZMod p)=ρ p) (digits : ∀ j ∈ F.J, ∀ l ∈ j.primeFactors, (R:ZMod l)=ρ l) :
    energy N b k p F.J ρ - (width N b k:ℝ)/p * phiMass F.J =
    ∑ i ∈ F.indices, F.coeff i * (cell N b k (R:ZMod (p*cond i)) - (width N b k:ℝ)/(p*cond i)) := by
  rw [F.energy_eq hp above N b k R ρ row digits,← F.zero_sum,mul_sum,← sum_sub_distrib]; apply sum_congr rfl; intro i _; ring

end Family
end
end Erdos970.Research.Surplus127
