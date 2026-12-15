import Submission.ProductStock
import Submission.FactorScales
import Submission.TypeII

/-!
# Existence of rough labels

Products of primes in the top quarter of a short interval supply both
labels with all the required support and mass properties. This gives
nonnegative weights, without any need to sieve the free factor.
-/

namespace Erdos1057
open Finset Filter

noncomputable def stockWeight (S : Finset ℕ) (x : ℕ) : ℂ :=
  if x ∈ S then (x:ℂ)/S.card else 0

private theorem stock_ok {n t l P : ℕ} (hn : 1 ≤ n) (ht : t ≤ 10*l) (hp : 4*P^200 ≤ n)
    (S : Finset ℕ) (h : (n : ℝ) ^ t ≤ (1 + Real.log n) ^ (3 * t) * (S.card : ℝ))
    (hs : ∀ z ∈ S, 0 < z ∧ z ≤ n ^ t ∧ n ^ t ≤ z * 4 ^ t ∧
        ∀ p : ℕ, p.Prime → p ∣ z → n < p * 4 ∧ p ≤ n) :
    LabelBound (n^t) 0 ((1+Real.log n)^(30*l)) (stockWeight S) ∧
    (∑ z ∈ Ico 1 (n^t+1), stockWeight S z / (z:ℂ)) = 1 ∧
    ∀ z : ℕ, stockWeight S z ≠ 0 → Rough (P^200) z ∧ n^t ≤ z * 4^t ∧
      ∀ p : ℕ, p.Prime → p ∣ z → p ≤ n := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hS : 0 < S.card := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, Nat.cast_zero, mul_zero] at h
    exact (by positivity : (0:ℝ) < (n:ℝ)^t).not_ge h
  have h1 : (1:ℝ) ≤ 1 + Real.log n := le_add_of_nonneg_right (Real.log_natCast_nonneg _)
  refine ⟨?_, ?_, ?_⟩
  · intro z _
    rw [pow_zero,mul_one,stockWeight]
    split
    next hz =>
      rw [norm_div, Complex.norm_natCast, Complex.norm_natCast,
        div_le_iff₀ (Nat.cast_pos.mpr hS)]
      have h' : (z : ℝ) ≤ (n:ℝ)^t := by exact_mod_cast (hs z hz).2.1
      exact h'.trans (h.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ h1 (by omega)) (by positivity)))
    next => rw [norm_zero]; positivity
  · have hsub : S ⊆ Ico 1 (n^t+1) := fun z hz => mem_Ico.mpr
      ⟨(hs z hz).1,Nat.lt_succ_iff.mpr (hs z hz).2.1⟩
    rw [← sum_subset hsub (by
      intro z _ hnot
      simp [stockWeight, hnot])]
    have hneq := Nat.cast_ne_zero (R := ℂ) |>.mpr hS.ne'
    calc
      _ = ∑ _z ∈ S, (S.card:ℂ)⁻¹ := by
        refine sum_congr rfl fun z hz => ?_
        have : (z:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hs z hz).1.ne'
        rw [stockWeight,if_pos hz,div_right_comm,div_self this,one_div]
      _ = 1 := by rw [sum_const,nsmul_eq_mul,mul_inv_cancel₀ hneq]
  · intro z hz
    have hzs : z ∈ S := by by_contra hh; simp [stockWeight,hh] at hz
    obtain ⟨hz₀,_,hl,hp'⟩ := hs z hzs
    refine ⟨⟨hz₀, fun p hq hd => ?_⟩,hl,fun p hq hd => (hp' p hq hd).2⟩
    have := (hp' p hq hd).1
    omega

set_option exponentiation.threshold 1024 in
private theorem exponent_size {n l P : ℕ} (hn : 4 ≤ n) (hl : 1 ≤ l) (hp : 0 < P)
    (hpn : P ^ 1000 ≤ n) :
    P^100 * (n * n^(10*l) * n^(10*l-4) + (n^l)^2) ≤ n^(20*l) := by
  have hn1 : 0 < n := by omega
  have h1 : P^100 ≤ n := (Nat.pow_le_pow_right hp (by decide : 100 ≤ 1000)).trans hpn
  have h2 : (n^l)^2 ≤ n^(20*l-3) := by
    rw [← pow_mul]; exact Nat.pow_le_pow_right hn1 (by omega)
  have h3 : n * n^(10*l) * n^(10*l-4) = n^(20*l-3) := by
    rw [← pow_succ',← pow_add,show 10*l+1+(10*l-4)=20*l-3 by omega]
  rw [h3]
  calc
    _ ≤ n * (n^(20*l-3) + n^(20*l-3)) := by gcongr
    _ ≤ n * (n * n^(20*l-3)) := by
      rw [← two_mul]
      gcongr; omega
    _ = n^(20*l-1) := by
      rw [← pow_succ',← pow_succ',show 20*l-3+1+1=20*l-1 by omega]
    _ ≤ _ := Nat.pow_le_pow_right hn1 (by omega)

set_option exponentiation.threshold 1024 in
/-- The size, normalization and support conditions at the Type II interface
are simultaneously realizable, with a constant-in-the-argument majorant. -/
theorem factor_labels_exist {l : ℕ} (hl : 1 ≤ l) :
    ∀ᶠ n in atTop,
    ∃ (P : ℕ) (C : ℝ) (v : FactorLabels ((n^l)^2) (n^(20*l)) (n^5) P 0 C),
      P^1000 ≤ n ∧ P^100 * (n*v.A*v.J + (n^l)^2) ≤ n^(20*l) ∧
      ∃ S T : Finset ℕ, v.f = stockWeight S ∧ v.u = stockWeight T := by
  filter_upwards [eventually_ge_atTop 4, factor_scales l hl, product_stock (10*l),
    product_stock (10*l-4)] with n hn h hS hT
  obtain ⟨P,hP,h4,h4',hpn,hpp,hbits,hlog,hC⟩ := h
  obtain ⟨S,hS,hS'⟩ := hS
  obtain ⟨T,hT,hT'⟩ := hT
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hf,hf1,hfs⟩ := stock_ok hn1 le_rfl hpp S hS hS'
  obtain ⟨hu,hu1,hus⟩ := stock_ok hn1 (Nat.sub_le ..) hpp T hT hT'
  let A := n^(10*l)
  let B := 4^(10*l)*A
  have h4A : 4^(10*l) ≤ A := Nat.pow_le_pow_left hn _
  have hAB : A ≤ B := Nat.le_mul_of_pos_left _ (by positivity)
  have hAD : ((n^l)^2)^4 ≤ A := by
    unfold A; rw [← pow_mul, ← pow_mul]; exact Nat.pow_le_pow_right hn1 (by omega)
  have hAX : A*A = n^(20*l) := by
    unfold A; rw [← pow_add,show 10*l+10*l=20*l by omega]
  have hBX : B ≤ n^(20*l) := (Nat.mul_le_mul_right _ h4A).trans_eq hAX
  have haB : A*B ≤ n^(20*l)*P := by
    calc
      _ = A*A*4^(10*l) := by unfold B; ring
      _ ≤ _ := by rw [hAX]; gcongr
  have h5 : n ≤ n^5 := Nat.le_self_pow (by decide) _
  have hF : ∀ a ∈ Ico 1 (A+1), stockWeight S a ≠ 0 → Rough (P^200) a ∧
      n^(20*l) ≤ a*B ∧ ∀ p : ℕ, p.Prime → p ∣ a → p ≤ n^5 := by
    intro a _ hf
    have h := hfs a hf
    refine ⟨h.1,?_,fun p hq hd => (h.2.2 p hq hd).trans h5⟩
    rw [← hAX]; unfold B; rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ h.2.1
  have hFg : ∀ a ∈ Ico 1 (A+1), stockWeight S a ≠ 0 →
      ∀ e ∈ Ico 1 (n^(10*l-4)+1), stockWeight T e ≠ 0 → n^(20*l) ≤ a * e * n^5 := by
    intro a _ hsa e _ hte
    have h4'': 4^(10*l) * 4^(10*l-4) ≤ n := by
      rw [← pow_add]
      exact (Nat.pow_le_pow_right (by decide : 0 < 4) (show 10*l + (10*l-4) ≤ 20*l by omega)).trans h4
    calc
      _ = n^(10*l) * n^(10*l-4) * n^4 := by
        rw [← pow_add,← pow_add,show 10*l+(10*l-4)+4=20*l by omega]
      _ ≤ (a*4^(10*l)) * (e*4^(10*l-4)) * n^4 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (hfs a hsa).2.1 (hus e hte).2.1)
      _ = a * e * (4^(10*l)*4^(10*l-4)) * n^4 := by ring
      _ ≤ a * e * n * n^4 := by gcongr
      _ = _ := by rw [mul_assoc (a*e),← pow_succ']
  refine ⟨P,(1+Real.log n)^(30*l),
    ⟨A,B,n^(10*l-4),stockWeight S,stockWeight T,by positivity,?_,hAD,hAD.trans hAB,
      hAB.trans hBX,hBX,?_,haB,by positivity,hlog,hbits,hP,hC,hf,hu,hf1,hu1,hF,?_,hFg⟩,
    hpn,exponent_size hn hl (by omega) hpn,S,T,rfl,rfl⟩
  · rw [← pow_mul]; exact Nat.pow_le_pow_right hn1 (by omega)
  · exact Nat.pow_le_pow_right hn1 (by omega)
  · intro e _ he
    exact ⟨(hus e he).1,fun p hq hd => ((hus e he).2.2 p hq hd).trans h5⟩

end Erdos1057
