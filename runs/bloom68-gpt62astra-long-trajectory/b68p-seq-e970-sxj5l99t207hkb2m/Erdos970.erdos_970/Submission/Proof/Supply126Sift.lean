import Submission.Proof.Supply126Count

/-! # Elementary square and target sieve on a doubling interval

First discard multiples of four. Count each remaining *odd* square and target
only among the three surviving classes. This permits the full log-2 target
bank, not merely a narrowed bank. Defect primes incur no per-prime error.
-/
namespace Erdos970.Research.Supply126
open Finset
noncomputable section

def clean4 (V : ℕ) := (dyad V).filter fun n => ¬ 4 ∣ n
local instance (S : Finset ℕ) (n : ℕ) : Decidable (Free S n) := inferInstanceAs (Decidable (∀ p ∈ S, ¬ p ∣ n))
private theorem card_remove (A : Finset ℕ) (d : ℕ) :
    ((A.filter fun n => ¬ d ∣ n).card:ℝ) + (mult A d).card = A.card := by
  rw [add_comm]; exact_mod_cast @card_filter_add_card_filter_not ℕ A (d ∣ ·) _ _

theorem clean4_lower (V : ℕ) : 3/4*(V:ℝ)-1 ≤ (clean4 V).card := by
  have h := card_remove (dyad V) 4
  rw [card_dyad] at h
  have b := (mult_bounds V 4).2
  norm_num at b; change _ ≤ (((dyad V).filter _).card:ℝ); linarith only [b,h]

private theorem mult_clean4 (V d : ℕ) (h : d.Coprime 4) :
    ((mult (clean4 V) d).card:ℝ) ≤ 3/4*V*(d:ℝ)⁻¹+2 := by
  have hA : mult (clean4 V) d = (mult (dyad V) d).filter fun n => ¬ 4 ∣ n := by
    ext n; simp only [mult,clean4,mem_filter]; tauto
  have hB : mult (mult (dyad V) d) 4 = mult (dyad V) (d*4) := by
    ext n; simp only [mult,mem_filter,and_assoc]
    exact and_congr_right fun _ => ⟨fun ⟨h₁,h₂⟩ => h.mul_dvd_of_dvd_of_dvd h₁ h₂,
      fun hh => ⟨(dvd_mul_right ..).trans hh,(dvd_mul_left ..).trans hh⟩⟩
  have hc := card_remove (mult (dyad V) d) 4
  rw [hB,← hA] at hc
  have hlo := (mult_bounds V (d*4)).1
  simp only [Nat.cast_mul, Nat.cast_ofNat,mul_inv_rev] at hlo
  linarith only [hc,hlo,(mult_bounds V d).2]

/-- Odd primes at most the square-divisor cutoff. -/
def oddP (n : ℕ) := (Nat.primesLE n).erase 2
private lemma oddP_mem {n p : ℕ} : p ∈ oddP n ↔ p ≠ 2 ∧ p ≤ n ∧ p.Prime := by
  simp only [oddP,mem_erase,Nat.mem_primesLE]
private lemma cop4 {p : ℕ} (hp : p.Prime) (hne : p ≠ 2) : p.Coprime 4 :=
  ((Nat.coprime_primes hp Nat.prime_two).mpr hne).pow_right 2

/-- Explicit convergent square budget: primes through 30 evaluated exactly,
all remaining integers bounded by the telescoping `1/(p-1) - 1/p`. -/
theorem odd_square_budget (n : ℕ) : (∑ p ∈ oddP n, ((p:ℝ)^2)⁻¹) ≤ 23/100 := by
  let K := max n 31 + 1
  let F := oddP 30
  have cover : oddP n ⊆ F ∪ Ico 31 K := by
    intro p hp; obtain ⟨hne,hp₁,hp₂⟩ := oddP_mem.mp hp
    by_cases h : p ≤ 30
    · exact mem_union_left _ (oddP_mem.mpr ⟨hne,h,hp₂⟩)
    · exact mem_union_right _ (mem_Ico.mpr ⟨by omega,by dsimp [K]; omega⟩)
  have small : (∑ p ∈ F, ((p:ℝ)^2)⁻¹) + 1/30 ≤ 23/100 := by
    have he : F = {3,5,7,11,13,17,19,23,29} := by decide
    rw [he]; norm_num
  let g (p : ℕ) : ℝ := -((p:ℝ)-1)⁻¹
  have tail : (∑ p ∈ Ico 31 K, ((p:ℝ)^2)⁻¹) ≤ 1/30 := calc
    _ ≤ ∑ p ∈ Ico 31 K, (g (p+1) - g p) := by
      refine sum_le_sum fun p hp => ?_
      have h : (31:ℝ) ≤ p := by exact_mod_cast (mem_Ico.mp hp).1
      have h₀ : (0:ℝ) < p := by linarith
      have h₁ : (0:ℝ) < p-1 := by linarith
      simp only [g,Nat.cast_add_one,add_sub_cancel_right]
      field_simp; nlinarith
    _ = g K - g 31 := sum_Ico_sub g (by dsimp [K]; omega)
    _ ≤ _ := by
      have h : (31:ℝ) ≤ K := by exact_mod_cast (show 31 ≤ K by dsimp [K]; omega)
      have h' : 0 ≤ ((K:ℝ)-1)⁻¹ := inv_nonneg.mpr (by linarith)
      change -((K:ℝ)-1)⁻¹ - -((31:ℝ)-1)⁻¹ ≤ _
      norm_num only [Nat.reduceSub,show (31:ℝ)-1=30 by norm_num]; linarith only [h']
  calc _ ≤ ∑ p ∈ F ∪ Ico 31 K, ((p:ℝ)^2)⁻¹ := sum_le_sum_of_subset_of_nonneg cover fun _ _ _ => by positivity
       _ = (∑ p ∈ F, ((p:ℝ)^2)⁻¹) + ∑ p ∈ Ico 31 K, ((p:ℝ)^2)⁻¹ := by
         apply sum_union; exact disjoint_left.mpr fun p hp hI => by
           have := (oddP_mem.mp hp).2.1; have := (mem_Ico.mp hI).1; omega
       _ ≤ _ := by linarith only [small,tail]

private theorem oddP_card (n : ℕ) : (oddP n).card ≤ n := by
  simpa using card_le_card (show oddP n ⊆ Ioc 0 n from fun p hp =>
    mem_Ioc.mpr ⟨(oddP_mem.mp hp).2.2.pos,(oddP_mem.mp hp).2.1⟩)

/-- Bad squarefree loss on the already four-free population. -/
theorem odd_square_loss (V : ℕ) :
    (((clean4 V).filter fun n => ¬ Squarefree n).card:ℝ) ≤ 3/4*V*(23/100) + 2*(Nat.sqrt (2*V):ℝ) := by
  let P := oddP (Nat.sqrt (2*V))
  calc _ ≤ ∑ p ∈ P, ((mult (clean4 V) (p*p)).card:ℝ) := by
          apply card_union_charge
          intro n hn
          obtain ⟨hn,hbad⟩ := mem_filter.mp hn
          rw [Nat.squarefree_iff_prime_squarefree] at hbad
          push Not at hbad
          obtain ⟨p,hp,hd⟩ := hbad
          obtain ⟨hI,h4⟩ := mem_filter.mp hn
          obtain ⟨hV,hnV⟩ := mem_Ioc.mp hI
          exact ⟨p,oddP_mem.mpr ⟨fun he => h4 (by simpa [he] using hd),Nat.le_sqrt.mpr ((Nat.le_of_dvd (by omega) hd).trans hnV),hp⟩,
            mem_filter.mpr ⟨hn,hd⟩⟩
       _ ≤ ∑ p ∈ P, (3/4*V*((p:ℝ)^2)⁻¹+2) := by
          refine sum_le_sum fun p hp => ?_
          have hc := cop4 (oddP_mem.mp hp).2.2 (oddP_mem.mp hp).1
          simpa [sq] using mult_clean4 V (p*p) (hc.mul_left hc)
       _ = 3/4*V*(∑ p ∈ P, ((p:ℝ)^2)⁻¹) + 2*P.card := by rw [sum_add_distrib,← mul_sum]; simp [mul_comm]
       _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (odd_square_budget _) (by positivity))
          (mul_le_mul_of_nonneg_left (by exact_mod_cast oddP_card _) (by norm_num))

/-- The target exclusion is for the *whole* bank, irrespective of which
subset supplies the distinguished pole. -/
theorem target_loss (V : ℕ) {T : Finset ℕ} (odd : ∀ p ∈ T, p.Coprime 4) :
    (((clean4 V).filter fun n => ¬ Free T n).card:ℝ) ≤ 3/4*V*recip T + 2*T.card := calc
  _ ≤ ∑ p ∈ T, ((mult (clean4 V) p).card:ℝ) := by
    apply card_union_charge; intro n hn; obtain ⟨hn,h⟩ := mem_filter.mp hn
    unfold Free at h; push Not at h; obtain ⟨p,hp,hd⟩ := h; exact ⟨p,hp,mem_filter.mpr ⟨hn,hd⟩⟩
  _ ≤ ∑ p ∈ T, (3/4*V*(p:ℝ)⁻¹+2) := sum_le_sum fun p hp => mult_clean4 V p (odd p hp)
  _ = _ := by rw [sum_add_distrib,← mul_sum]; simp [recip,mul_comm]

/-- Applies to arbitrary defect banks, without any cardinality or maximum-
prime hypothesis. In particular it excludes the marked prime itself. -/
theorem defect_loss (V : ℕ) (D : Finset ℕ) :
    (((dyad V).filter fun n => ¬ Free D n).card:ℝ) ≤ 2*V*recip D := calc
  _ ≤ ∑ p ∈ D, ((mult (dyad V) p).card:ℝ) := by
    apply card_union_charge; intro n hn; obtain ⟨hn,h⟩ := mem_filter.mp hn
    unfold Free at h; push Not at h; obtain ⟨p,hp,hd⟩ := h; exact ⟨p,hp,mem_filter.mpr ⟨hn,hd⟩⟩
  _ ≤ ∑ p ∈ D, (2*V*(p:ℝ)⁻¹) := sum_le_sum fun p _ => mult_crude V p
  _ = _ := by rw [← mul_sum]; rfl

end
end Erdos970.Research.Supply126
