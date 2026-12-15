import FormalConjecturesUtil

/-! # An elementary second-moment estimate for the divisor count

A pair of divisors `d,e` can be encoded by three factors whose product
(their lcm) is a divisor. Summing the resulting bound over all multiples
costs only a cube of the harmonic sum.
-/

namespace Erdos647
open Finset

private def encode (t : ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let g := t.1.gcd t.2
  (g,t.1/g,t.2/g)

private def weight (u : ℕ × ℕ × ℕ) : ℕ := u.1 * u.2.1 * u.2.2

private lemma encode_mul (d e : ℕ) (hd : 0 < d) :
    weight (encode (d,e)) = d.lcm e := by
  have hg := Nat.gcd_pos_of_pos_left e hd
  apply Nat.eq_of_mul_eq_mul_left hg
  simp only [weight, encode]
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d e),Nat.gcd_mul_lcm,
    mul_left_comm,Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)]

private lemma pair_bound {m H : ℕ} (hm : m ≤ H) :
    (m.divisors.card:ℝ)^2 ≤
    ∑ t ∈ (Icc 1 H) ×ˢ (Icc 1 H) ×ˢ (Icc 1 H), if weight t ∣ m then (1:ℝ) else 0 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,sq,← Nat.cast_mul,← card_product]
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn encode
  · rintro ⟨d,e⟩ h
    obtain ⟨hd,he⟩ := mem_product.mp h
    have hd0 := Nat.pos_of_mem_divisors hd
    have he0 := Nat.pos_of_mem_divisors he
    have hd' := (Nat.divisor_le hd).trans hm
    have he' := (Nat.divisor_le he).trans hm
    have hg := Nat.gcd_pos_of_pos_left e hd0
    rw [Finset.mem_coe,mem_filter, encode_mul d e hd0]
    refine ⟨?_,Nat.lcm_dvd (Nat.dvd_of_mem_divisors hd) (Nat.dvd_of_mem_divisors he)⟩
    simp only [encode,mem_product,mem_Icc]
    exact ⟨⟨hg,(Nat.le_of_dvd hd0 (Nat.gcd_dvd_left d e)).trans hd'⟩,
      ⟨Nat.div_pos (Nat.le_of_dvd hd0 (Nat.gcd_dvd_left d e)) hg,(Nat.div_le_self _ _).trans hd'⟩,
      ⟨Nat.div_pos (Nat.le_of_dvd he0 (Nat.gcd_dvd_right d e)) hg,(Nat.div_le_self _ _).trans he'⟩⟩
  · have hinv : Function.LeftInverse (fun t : ℕ × ℕ × ℕ ↦ (t.1*t.2.1,t.1*t.2.2)) encode := by
      rintro ⟨d,e⟩
      simp only [encode, Nat.mul_div_cancel' (Nat.gcd_dvd_left d e),
        Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)]
    exact hinv.injective.injOn

private lemma multiples {d : ℕ} (hd : 0 < d) (H : ℕ) :
    (∑ m ∈ Icc 1 H, if d ∣ m then (1:ℝ) else 0) ≤ H * (d:ℝ)⁻¹ := by
  have h : ((Icc 1 H).filter fun m ↦ d ∣ m).card ≤ H / d := by
    rw [← show (Icc 1 (H/d)).card = H/d by simp [Nat.card_Icc]]
    apply card_le_card_of_injOn (fun m ↦ m/d)
    · intro m hm
      obtain ⟨ha,hb⟩ := mem_filter.mp hm
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp ha
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h₁ hb) hd,Nat.div_le_div_right h₂⟩
    · intro m hm n hn he
      exact (Nat.mul_div_cancel' (mem_filter.mp hm).2).symm.trans
        ((congrArg (d * ·) he).trans (Nat.mul_div_cancel' (mem_filter.mp hn).2))
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact_mod_cast (Nat.le_div_iff_mul_le hd).mp h

/-- Second moment over a prefix. -/
theorem divisor_moment (H : ℕ) :
    (∑ m ∈ Icc 1 H, (m.divisors.card:ℝ)^2) ≤ H * (harmonic H : ℝ)^3 := by
  refine (sum_le_sum fun m hm ↦ pair_bound (mem_Icc.mp hm).2).trans ?_
  rw [sum_comm]
  have hp (t : ℕ × ℕ × ℕ) (ht : t ∈ (Icc 1 H) ×ˢ (Icc 1 H) ×ˢ (Icc 1 H)) :
      0 < weight t := by
    simp only [mem_product,mem_Icc] at ht
    exact mul_pos (mul_pos ht.1.1 ht.2.1.1) ht.2.2.1
  refine (sum_le_sum fun t ht ↦ multiples (hp t ht) H).trans ?_
  rw [← mul_sum, harmonic_eq_sum_Icc, Rat.cast_sum,pow_succ,pow_two]
  simp only [sum_product,weight,Nat.cast_mul,mul_inv,Rat.cast_inv,Rat.cast_natCast,
    sum_mul,mul_sum,mul_assoc]
  refine sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦ le_of_eq ?_
  ring

end Erdos647
