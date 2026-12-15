import Submission.PrimeBand

/-! An elementary lower estimate for the harmonic mass on *wide* log bands. -/

noncomputable section
namespace Erdos972.Spectral
open Finset ArithmeticFunction Erdos972.Analytic

variable {N b X : ℕ}

private def total (N : ℕ) := ∑ p ∈ Ioc 0 N, vonMangoldt p / p

private lemma log_factorial (N : ℕ) :
    ∑ n ∈ Ioc 0 N, Real.log n = ∑ d ∈ Ioc 0 N, (↑(N/d:ℕ):ℝ) * vonMangoldt d := by
  have he (n : ℕ) (hn : n ∈ Ioc 0 N) :
      Real.log n = ∑ d ∈ Ioc 0 N, if d ∣ n then vonMangoldt d else 0 := by
    have h : n.divisors = (Ioc 0 N).filter (· ∣ n) := by
      ext d
      rw [mem_filter, mem_Ioc]
      refine ⟨fun hd => ⟨⟨Nat.pos_of_mem_divisors hd,(Nat.divisor_le hd).trans (mem_Ioc.mp hn).2⟩,
        (Nat.mem_divisors.mp hd).1⟩,fun hd => Nat.mem_divisors.mpr ⟨hd.2,(mem_Ioc.mp hn).1.ne'⟩⟩
    rw [← sum_filter,← h,vonMangoldt_sum]
  rw [sum_congr rfl he,sum_comm]
  exact sum_congr rfl fun d _ => by rw [← sum_filter,sum_const,Nat.Ioc_filter_dvd_card_eq_div,nsmul_eq_mul]

private lemma lower (hN : 0 < N) : Real.log N - 1 ≤ total N := by
  have ht : (N:ℝ) * (Real.log N - 1) ≤ ∑ n ∈ Ioc 0 N, Real.log n := by
    rw [← Icc_add_one_left_eq_Ioc]
    induction N, hN using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      have hn₀ : 0 < (n:ℝ) := by positivity
      have h := Real.log_le_sub_one_of_pos (show 0 < (n+1:ℝ)/n by positivity)
      rw [Real.log_div (by positivity) hn₀.ne'] at h
      have h' := mul_le_mul_of_nonneg_right h hn₀.le
      rw [sub_mul,sub_mul,div_mul_cancel₀ _ hn₀.ne'] at h'
      rw [sum_Icc_succ_top (by omega : 0+1 ≤ n+1),Nat.cast_succ]
      linarith only [ih,h']
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (N:ℝ))
  rw [log_factorial] at ht
  refine ht.trans ?_
  rw [total,mul_sum]
  refine sum_le_sum fun d hd => ?_
  have hd' := (mem_Ioc.mp hd).1
  have hu : (↑(N/d:ℕ):ℝ) ≤ N/(d:ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self _ _
  rw [← mul_div_assoc,mul_comm (N:ℝ),mul_div_assoc,mul_comm (vonMangoldt d)]
  exact mul_le_mul_of_nonneg_right hu vonMangoldt_nonneg

private lemma upper (hN : 0 < N) : total N ≤ Real.log N + (Real.log 4 + 4) := by
  have he := Chebyshev.psi_le_const_mul_self (show 0 ≤ (N:ℝ) by positivity)
  rw [Chebyshev.psi,Nat.floor_natCast] at he
  have hu : (∑ n ∈ Ioc 0 N, Real.log n) ≤ ∑ _n ∈ Ioc 0 N, Real.log N := by
    refine sum_le_sum fun n hn => ?_
    exact Real.log_le_log (by exact_mod_cast (mem_Ioc.mp hn).1) (by exact_mod_cast (mem_Ioc.mp hn).2)
  rw [log_factorial,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero] at hu
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (N:ℝ))
  rw [mul_add,mul_comm (N:ℝ) (Real.log 4+4)]
  refine le_trans ?_ (add_le_add hu he)
  rw [total,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  have hd' := (mem_Ioc.mp hd).1
  have hu : N/(d:ℝ) ≤ (↑(N/d:ℕ):ℝ)+1 := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ N hd').le
  have h := mul_le_mul_of_nonneg_right hu (vonMangoldt_nonneg (n := d))
  rw [add_mul,one_mul,div_mul_eq_mul_div,mul_div_assoc] at h
  exact h

private def loss (n : ℕ) := if n.Prime then (0:ℝ) else vonMangoldt n/n

def logLoss := 1+(Real.log 4 + 4)+(∑' n, loss n)

private lemma sum_loss (s : Finset ℕ) : ∑ n ∈ s, loss n ≤ ∑' n, loss n := by
  have h : vonMangoldt.residueClass (1 : ZMod 1) = fun n => vonMangoldt n := by
    ext n
    rw [vonMangoldt.residueClass,Set.indicator_of_mem]
    exact Subsingleton.elim (α := ZMod 1) _ _
  have h₁ := vonMangoldt.summable_residueClass_non_primes_div (1 : ZMod 1)
  rw [h] at h₁
  have hs : Summable loss := by unfold loss; simpa [ite_div] using h₁
  apply hs.sum_le_tsum
  intro i _
  unfold loss
  split
  · exact le_rfl
  exact div_nonneg vonMangoldt_nonneg (by positivity)

lemma band_lower (hb : 1 ≤ b) (hx : 0 < X) :
    Real.log b - logLoss ≤ ∑ p ∈ band b X, w p := by
  have hx' : X ≤ b*X := Nat.le_mul_of_pos_left X hb
  have h₀ : total (b*X) ≤ total X + ∑ p ∈ Icc X (b*X), vonMangoldt p / p := by
    unfold total
    have hs : Ioc 0 (b*X) = Ioc 0 X ∪ Ioc X (b*X) := by
      ext n; simp only [mem_Ioc,mem_union]; omega
    rw [hs,sum_union (by rw [disjoint_left]; simp only [mem_Ioc]; intros; omega)]
    exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg Ioc_subset_Icc_self
      (fun _ _ _ => div_nonneg vonMangoldt_nonneg (by positivity)))
  have he : (∑ p ∈ Icc X (b*X), vonMangoldt p / p) =
      (∑ p ∈ band b X, w p) + ∑ n ∈ Icc X (b*X), loss n := by
    rw [band,sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : p.Prime
    · simp [hp,w,coeff,loss,vonMangoldt_apply_prime hp]
    · simp [hp,loss]
  have hh := lower (hx.trans_le hx')
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)] at hh
  unfold logLoss
  linarith only [hh,h₀,upper hx,he,sum_loss (Icc X (b*X))]

end Erdos972.Spectral
