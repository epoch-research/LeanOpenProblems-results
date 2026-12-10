import Submission.Proof.SmallAP128Subone

/-! Truncating one more periodic factor in a convolution on `uv ≤ X`.
Error budget propagated by width exponents (not by a contour shift). -/
namespace Erdos970.Research.SmallAP128
open Real Finset Filter
open scoped Classical
noncomputable section

def pweight (s : ℝ) (i : ℕ) := (i:ℝ)^(-s)
def periodTerm {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℝ) (i : ℕ) : ℂ := pweight s i • χ i

theorem period_norm {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℝ) (i : ℕ) : ‖periodTerm χ s i‖  ≤  pweight s i := by
  rw [periodTerm,norm_smul,Real.norm_of_nonneg (show 0  ≤  pweight s i from rpow_nonneg (Nat.cast_nonneg i) _)]; exact mul_le_of_le_one_right (by dsimp [pweight]; positivity) (χ.norm_le_one _)

/-- The ordered hyperbola sum, with no multiplicativity or size requirement on the two input sequences. -/
def hyper (f g : ℕ → ℂ) (X : ℕ) := ∑ i∈Ioc 0 X, f i * ∑ j∈Ioc 0 (X/i),g j

theorem hyper_symm (f g : ℕ → ℂ) (X : ℕ) : hyper f g X=hyper g f X := by
  have expand (h : ℕ → ℂ) (i : ℕ) (ip : 0 < i) : (∑ j∈Ioc 0 (X/i),h j)=∑ j∈Ioc 0 X, if i*j ≤ X then h j else 0 := by
    rw [←sum_filter]; congr 1; ext j; simp only [mem_Ioc,mem_filter,Nat.le_div_iff_mul_le ip,mul_comm j i]
    constructor
    · rintro ⟨a,b⟩; exact ⟨⟨a,(Nat.le_div_iff_mul_le ip).mpr (by simpa [mul_comm] using b) |>.trans (Nat.div_le_self ..)⟩,b⟩
    · tauto
  have id (h k : ℕ → ℂ) : hyper h k X=∑ i∈Ioc 0 X,∑ j∈Ioc 0 X, if i*j ≤ X then h i*k j else 0 := by
    unfold hyper; apply sum_congr rfl; intro i hi; rw [expand k i (mem_Ioc.mp hi).1,mul_sum]; apply sum_congr rfl; intro j _; split_ifs <;> simp
  rw [id,id,sum_comm]; refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_; simp [mul_comm]

theorem scalar_upper {d : ℝ} (dp : 0 < d) {n : ℕ} (np : 0 < n) : scalarSum (1-d) n  ≤  (n:ℝ)^d*(1+log n) := by
  have row (k : ℕ) (hk : k∈Ioc 0 n) : (k:ℝ)^(-(1-d))  ≤  n^d*(k:ℝ)⁻¹ := by
    rw [show -(1-d)=d-1 by ring,rpow_sub_one (Nat.cast_ne_zero.mpr (mem_Ioc.mp hk).1.ne'),div_eq_mul_inv]
    gcongr; exact Nat.cast_le.mpr (mem_Ioc.mp hk).2
  refine (sum_le_sum row).trans ?_; rw [←mul_sum]
  have hs : ∑ k∈Ioc 0 n,(k:ℝ)⁻¹=(harmonic n:ℝ) := by simp [harmonic_eq_sum_Icc,←Icc_add_one_left_eq_Ioc]
  rw [hs]; exact mul_le_mul_of_nonneg_left (harmonic_le_one_add_log _) (by positivity)

theorem scalar_unit_upper {s : ℝ} (sp : 0 < s) (n : ℕ) : scalarSum s n  ≤  n := by
  calc _  ≤  ∑ _k∈Ioc 0 n,(1:ℝ) := sum_le_sum fun _ hk => rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr (mem_Ioc.mp hk).1) (neg_nonpos.mpr sp.le)
       _ = _ := by simp

/-- Truncate the character coordinate at M BEFORE replacing the other
prefixes by an asymptotic. All the remaining factors may have arbitrary signs. -/
theorem hyper_trim {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (nt : χ≠1) {s : ℝ} (sp : 0 < s) (g : ℕ → ℂ) {X M : ℕ} (mx : M ≤ X) {B : ℝ}
    (normBill : ∑ j∈Ioc 0 X, ‖g j‖ ≤ B) :
    ‖hyper (periodTerm χ s) g X - ∑ i∈Ioc 0 M, periodTerm χ s i * ∑ j∈Ioc 0 (X/i),g j‖  ≤  B*(((M+1:ℕ):ℝ)^(-s)*(2*q)) := by
  let f := periodTerm χ s; let h := fun i => if i ≤ M then f i else 0
  have cut : hyper h g X=∑ i∈Ioc 0 M, f i*∑ j∈Ioc 0 (X/i),g j := by
    rw [hyper,←sum_Ioc_consecutive _ (Nat.zero_le M) mx]
    have e : ∑ i∈Ioc M X,h i * ∑ j∈Ioc 0 (X/i),g j = 0 := sum_eq_zero fun i hi => by simp [h,not_le.mpr (mem_Ioc.mp hi).1]
    rw [e,add_zero]; exact sum_congr rfl fun i hi => by simp [h,(mem_Ioc.mp hi).2]
  have pref (n : ℕ) : ‖(∑ i∈Ioc 0 n,f i)-(∑ i∈Ioc 0 n,h i)‖  ≤  ((M+1:ℕ):ℝ)^(-s)*(2*q) := by
    by_cases big : M ≤ n
    · rw [←sum_Ioc_consecutive h (Nat.zero_le M) big, sum_eq_zero (s:=Ioc M n) (fun i hi => if_neg (not_le.mpr (mem_Ioc.mp hi).1)),add_zero]
      rw [show ∑ i∈Ioc 0 M,h i=∑ i∈Ioc 0 M,f i by apply sum_congr rfl; intro i hi; exact if_pos (mem_Ioc.mp hi).2]; exact subone_tail χ nt sp big
    · rw [show ∑ i∈Ioc 0 n,h i=∑ i∈Ioc 0 n,f i by apply sum_congr rfl; intro i hi; exact if_pos ((mem_Ioc.mp hi).2.trans (by omega)),sub_self,norm_zero]; positivity
  change ‖hyper f g X-_‖ ≤ _; rw [←cut,hyper_symm f,hyper_symm h,hyper,hyper,←sum_sub_distrib]
  simp_rw [←mul_sub]; apply (norm_sum_le_of_le _ (n:=fun j => ‖g j‖*(((M+1:ℕ):ℝ)^(-s)*(2*q))) (fun j _ => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (pref _) (norm_nonneg _))).trans
  rw [←sum_mul]; gcongr

/-- At an integral power-scale cut a nonintegral quotient costs at most one
first-derivative error. Valid even when i does not divide X. -/
theorem quotient_main {d : ℝ} (dp : 0 < d) (du : d ≤ 1) {X i : ℕ} (ip : 0 < i) (ix : i ≤ X) :
    |((X/i:ℕ):ℝ)^d-((X:ℝ)/i)^d|  ≤  d*((X/i:ℕ):ℝ)^(d-1) := by
  let y : ℝ := (X/i:ℕ); let z : ℝ := (X:ℝ)/i
  have yp : 0 < y := Nat.cast_pos.mpr (Nat.div_pos ix ip)
  have ir : (0:ℝ) < i := Nat.cast_pos.mpr ip
  have yz : y ≤ z := (le_div_iff₀ ir).mpr (by dsimp only [y]; exact_mod_cast Nat.div_mul_le_self X i)
  have zy : z ≤ y+1 := (div_le_iff₀ ir).mpr (by dsimp only [y]; exact_mod_cast ((Nat.div_lt_iff_lt_mul ip).mp (Nat.lt_succ_self (X/i))).le)
  have P : AntitoneOn (fun x : ℝ => x^(d-1)) (Set.Icc y z) := fun _ ha _ _ cmp => rpow_le_rpow_of_nonpos (yp.trans_le ha.1) cmp (by linarith)
  have ub := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) (f:=fun x => x^(d-1)) yz (by apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le yz]; exact fun x hx => (continuousAt_rpow_const _ _ (.inl (yp.trans_le hx.1).ne')).continuousWithinAt) intervalIntegrable_const (fun x hx => P ⟨le_rfl,yz⟩ hx hx.1)
  rw [integral_rpow (.inl (by linarith)),sub_add_cancel,intervalIntegral.integral_const,smul_eq_mul] at ub
  change |y^d-z^d| ≤ _; rw [abs_of_nonpos (sub_nonpos.mpr (rpow_le_rpow yp.le yz dp.le))]
  have bl := (div_le_iff₀ dp).mp ub
  nlinarith only [bl,mul_le_mul_of_nonneg_right (show z-y ≤ 1 by linarith only [zy]) (rpow_nonneg yp.le (d-1)) |>.trans_eq (one_mul _),mul_le_mul_of_nonneg_right (show (z-y)*y^(d-1) ≤ y^(d-1) by nlinarith only [mul_le_mul_of_nonneg_right (show z-y ≤ 1 by linarith only [zy]) (rpow_nonneg yp.le (d-1))]) dp.le]

end
end Erdos970.Research.SmallAP128
