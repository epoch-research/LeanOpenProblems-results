import Submission.Proof.AbelResidue19

/-! # Explicit Dirichlet truncation at complex arguments to the left of 1 -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


open Complex Set MeasureTheory
namespace Erdos970.AbelResidue19
noncomputable section

def CW (f : ℕ → ℝ) (A : ℝ) (s : ℂ) (t : ℝ) : ℂ :=
  ((S f t-A*t:ℝ):ℂ)* (t:ℂ)^(-s-1)

def polynomial (f : ℕ → ℝ) (N : ℕ) (s : ℂ) : ℂ := ∑ k ∈ Finset.Icc 1 N, (k:ℂ)^(-s)*(f k:ℂ)

private lemma power_int {a b : ℝ} (ha : 0<a) (z : ℂ) : IntegrableOn (fun x : ℝ ↦ (x:ℂ)^z) (Icc a b) := by
  apply ContinuousOn.integrableOn_Icc
  exact continuousOn_of_forall_continuousAt fun t ht ↦ continuousAt_ofReal_cpow_const _ _ (.inr (ha.trans_le ht.1).ne')

private lemma Xpower {t : ℝ} (ht : 0 < t) (s : ℂ) : (t:ℂ)*(t:ℂ)^(-s-1) = (t:ℂ)^(-s) := by
  have he := Complex.cpow_add (x:=(t:ℂ)) 1 (-s-1) (by exact_mod_cast ht.ne')
  simpa only [Complex.cpow_one,show 1+(-s-1)=-s by ring] using he.symm

lemma polynomial_eq (f : ℕ → ℝ) (hf0 : f 0 = 0) {s : ℂ} (hs : 0 < s.re) (N : ℕ) :
    polynomial f N s = (N:ℂ)^(-s)*(S f N:ℂ)+ s*(∫ t in Ioc (1:ℝ) N, (t:ℂ)^(-s-1)*(S f t:ℂ)) := by
  have hns : -s ≠ 0 := neg_ne_zero.mpr <| ne_zero_of_re_pos hs
  have hd : ∀ t ∈ Icc 1 (N:ℝ), DifferentiableAt ℝ (fun t : ℝ ↦ (t:ℂ)^(-s)) t :=
    fun t ht ↦ differentiableAt_id.ofReal_cpow_const (zero_lt_one.trans_le ht.1).ne' hns
  have hi := (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi <|
    integrableOn_Ioi_deriv_ofReal_cpow zero_lt_one (show (-s).re < 0 by simpa)).mono_set
      (Set.Icc_subset_Ici_self (a:=(N:ℝ)))
  have hz0 : ∀ (g : ℕ → ℂ), g 0=0 → ∀ n : ℕ,
      ∑ k ∈ Finset.Icc 0 n, g k = ∑ k ∈ Finset.Icc 1 n, g k := by
    intro g hg n
    rw [← Finset.insert_Icc_add_one_left_eq_Icc n.zero_le,Finset.sum_insert (by simp),hg,zero_add,zero_add]
  have he := sum_mul_eq_sub_integral_mul₀' (fun k ↦ (f k:ℂ)) (by simp [hf0]) N hd hi
  simp only [Complex.ofReal_natCast] at he
  rw [hz0 (fun k ↦ (k:ℂ)^(-s)*(f k:ℂ)) (by simp [hf0])] at he
  simp only [hz0 (fun k ↦ (f k:ℂ)) (by simp [hf0]),← Complex.ofReal_sum] at he
  have hInt : (∫ t in Ioc 1 (N:ℝ), deriv (fun t : ℝ ↦ (t:ℂ)^(-s)) t * (S f t:ℂ)) =
      ∫ t in Ioc 1 (N:ℝ), -s*((t:ℂ)^(-s-1)*(S f t:ℂ)) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [deriv_ofReal_cpow_const (zero_lt_one.trans ht.1).ne' hns,mul_assoc]
  unfold polynomial
  change _ = (N:ℂ)^(-s)*((∑ k ∈ Finset.Icc 1 N,f k):ℝ) -
      ∫ t in Ioc 1 (N:ℝ), deriv (fun t : ℝ ↦ (t:ℂ)^(-s)) t*(S f t:ℂ) at he
  rw [hInt,integral_const_mul] at he
  simpa [S,Nat.floor_natCast] using he

private lemma complex_split (f : ℕ → ℝ) (A : ℝ) (s : ℂ) {T : ℝ} (hT : 1 ≤ T) (hs1 : s ≠ 1) :
    (∫ t in Ioc (1:ℝ) T, CW f A s t) = (∫ t in Ioc (1:ℝ) T, (t:ℂ)^(-s-1)*(S f t:ℂ)) - A*((T:ℂ)^(1-s)-1)/(1-s) := by
  have hij : IntegrableOn (fun t : ℝ ↦ (t:ℂ)^(-s-1)*(S f t:ℂ)) (Ioc 1 T) := by
    have hi := (integrableOn_mul_sum_Icc (m:=1) (fun n ↦ (f n:ℂ)) zero_le_one <|
      power_int (b:=T) zero_lt_one (-s-1)).mono_set Ioc_subset_Icc_self
    simpa only [← Complex.ofReal_sum,S] using hi
  have hj := ((power_int (b:=T) zero_lt_one (-s)).mono_set Ioc_subset_Icc_self).const_mul (A:ℂ)
  have hp : (∫ t in Ioc 1 T, (t:ℂ)^(-s)) = ((T:ℂ)^(1-s)-1)/(1-s) := by
    rw [← intervalIntegral.integral_of_le hT,integral_cpow (.inr ⟨by simpa using hs1,?_⟩),
      Complex.ofReal_one,Complex.one_cpow,show -s+1=1-s by ring]
    rw [Set.uIcc_of_le hT]
    simp
  rw [← mul_div_assoc', ← hp, ← integral_const_mul, ← integral_sub hij hj]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  simp only [CW,Complex.ofReal_sub,Complex.ofReal_mul]
  rw [← Xpower (zero_lt_one.trans ht.1)]; ring

/-- Exact formula at a complex argument. The cutoff `N` is an integer. -/
theorem complex_cutoff {f : ℕ → ℝ} (hf0 : f 0=0) {A K θ : ℝ} (h : ErrorBound f A K θ)
    (hK : 0 ≤ K) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (g : ℂ → ℂ) (hg : Differentiable ℂ g)
    (hsum : ∀ z : ℂ, 1 < z.re → LSeriesSummable (fun n ↦ (f n:ℂ)) z)
    (hc : ∀ z : ℂ, 1 < z.re → riemannZeta z * g z = LSeries (fun n ↦ (f n:ℂ)) z)
    {s : ℂ} (hs : θ < s.re) (hs1 : s ≠ 1) {N : ℕ} (hN : 1 ≤ N) :
    riemannZeta s*g s - polynomial f N s - A*(N:ℂ)^(1-s)/(s-1) =
      -(N:ℂ)^(-s)*((S f N-A*N:ℝ):ℂ) + s*(∫ t in Ioi (N:ℝ), CW f A s t) := by
  have hNe : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hNp : N ≠ 0 := Nat.ne_zero_of_lt hN
  have he := regularize h hK hθ hθ' g hg hsum hc hs hs1
  rw [mellin_eq_tail] at he
  have hi : IntegrableOn (CW f A s) (Ioi 1) := tail_integrable h hK hθ hs
  have hsplit := setIntegral_union (s:=Ioc (1:ℝ) N) (t:=Ioi (N:ℝ)) (f:=CW f A s)
    (Set.disjoint_left.mpr fun _ ht ht' ↦ ht'.not_ge ht.2) measurableSet_Ioi
    (hi.mono_set fun _ ht ↦ ht.1) (hi.mono_set <| Ioi_subset_Ioi hNe)
  rw [show Ioc (1:ℝ) N ∪ Ioi (N:ℝ) = Ioi 1 by simpa [min_eq_left hNe] using
    (Ioc_union_Ioi (a:=1) (b:=(N:ℝ)) (c:=(N:ℝ)) (le_max_right ..)),complex_split f A s hNe hs1] at hsplit
  change riemannZeta s * g s = s*((∫ t in Ioi 1, CW f A s t)+A/(s-1)) at he
  rw [he,hsplit,polynomial_eq f hf0 (hθ.trans_lt hs)]
  push_cast
  have hpow : (N:ℂ)^(1-s) = N*(N:ℂ)^(-s) := by
    rw [sub_eq_add_neg,Complex.cpow_add 1 (-s) (by exact_mod_cast hNp),Complex.cpow_one]
  rw [hpow]
  field_simp [sub_ne_zero.mpr hs1,sub_ne_zero.mpr hs1.symm]; ring

lemma complex_tail_bound {f : ℕ → ℝ} {A K θ T : ℝ} {s : ℂ} (h : ErrorBound f A K θ)
    (hs : θ < s.re) (hT : 1 ≤ T) :
    ‖∫ t in Ioi T, CW f A s t‖ ≤ K*T^(θ-s.re)/(s.re-θ) := by
  have ht0 : 0 < T := by linarith
  have hj : θ-s.re-1 < -1 := by linarith
  have hh := norm_integral_le_of_norm_le ((integrableOn_Ioi_rpow_of_lt hj ht0).const_mul K)
    (f:=CW f A s) ?_
  · rw [integral_const_mul, integral_Ioi_rpow_of_lt hj ht0, sub_add_cancel] at hh
    have hi : -(θ-s.re) = s.re-θ := by ring
    calc
      _ ≤ _ := hh
      _ = _ := by rw [← hi, div_neg, ← neg_div]; ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0<t := ht0.trans ht
    rw [CW, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos ht',
      Complex.sub_re,Complex.neg_re,Complex.one_re, show θ-s.re-1 = θ+(-s.re-1) by ring,
      Real.rpow_add ht', ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h t (hT.trans ht.le)) (Real.rpow_nonneg ht'.le _)

/-- Truncation in the complex half-plane beyond absolute convergence. -/
theorem complex_truncation {f : ℕ → ℝ} (hf0 : f 0=0) {A K θ : ℝ} (h : ErrorBound f A K θ)
    (hK : 0 ≤ K) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (g : ℂ → ℂ) (hg : Differentiable ℂ g)
    (hsum : ∀ z : ℂ, 1 < z.re → LSeriesSummable (fun n ↦ (f n:ℂ)) z)
    (hc : ∀ z : ℂ, 1 < z.re → riemannZeta z * g z = LSeries (fun n ↦ (f n:ℂ)) z)
    {s : ℂ} (hs : θ < s.re) (hs1 : s ≠ 1) {N : ℕ} (hN : 1 ≤ N) :
    ‖riemannZeta s*g s - polynomial f N s - A*(N:ℂ)^(1-s)/(s-1)‖ ≤
      K*(N:ℝ)^(θ-s.re)*(1+‖s‖/(s.re-θ)) := by
  have hNe : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hNp : 0 < (N:ℝ) := zero_lt_one.trans_le hNe
  have hpow : (N:ℝ)^θ*(N:ℝ)^(-s.re) = (N:ℝ)^(θ-s.re) := by rw [← Real.rpow_add hNp,sub_eq_add_neg]
  rw [complex_cutoff hf0 h hK hθ hθ' g hg hsum hc hs hs1 hN]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul, norm_neg, Complex.norm_natCast_cpow_of_pos hN, Complex.neg_re, Complex.norm_real, Real.norm_eq_abs, norm_mul]
  calc
    _ ≤ (N:ℝ)^(-s.re)*(K*(N:ℝ)^θ) + ‖s‖*(K*(N:ℝ)^(θ-s.re)/(s.re-θ)) := by
      gcongr
      · exact h _ hNe
      · exact complex_tail_bound h hs hNe
    _ = _ := by rw [← hpow]; ring

/-- The explicit Riemann zeta cutoff used on a thin vertical strip. -/
theorem zeta_cutoff (N : ℕ) (hN : 0<N) (s : ℂ) (hs : 0<s.re) (hs1 : s≠1) :
    ‖riemannZeta s - (∑ n ∈ Finset.Icc 1 N, (n:ℂ)^(-s)) - (N:ℂ)^(1-s)/(s-1)‖ ≤
      (1+‖s‖/s.re)*(N:ℝ)^(-s.re) := by
  let f : ℕ → ℝ := fun n ↦ if n=0 then 0 else 1
  have hf : f 0=0 := by simp [f]
  have hS : ∀ x : ℝ, S f x = ⌊x⌋₊ := by
    intro x
    have hsum : S f x = ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (1:ℝ) := Finset.sum_congr rfl fun k hk ↦
      if_neg (Nat.ne_zero_of_lt (Finset.mem_Icc.mp hk).1)
    simp [hsum,Nat.card_Icc]
  have he : ErrorBound f 1 1 0 := by
    intro x hx
    rw [hS,one_mul,Real.rpow_zero,one_mul,abs_of_nonpos <| sub_nonpos.mpr (Nat.floor_le (by linarith))]
    linarith [Nat.lt_floor_add_one x]
  have hi : ∀ z : ℂ, 1 < z.re → LSeriesSummable (fun n ↦ (f n:ℂ)) z := by
    intro z hz
    exact LSeriesSummable_of_bounded_of_one_lt_re (m:=1) (fun n _ ↦ by simp [f]; split <;> norm_num) hz
  have hc : ∀ z : ℂ, 1 < z.re → riemannZeta z * (fun _ : ℂ ↦ 1) z = LSeries (fun n ↦ (f n:ℂ)) z := by
    intro z hz
    rw [LSeries_congr (g:=fun _ ↦ 1) (fun hn ↦ by simp [f,hn]),mul_one,zeta_eq_tsum_one_div_nat_cpow hz,LSeries]
    congr 1 with n
    rw [LSeries.term_of_ne_zero' (Complex.ne_zero_of_one_lt_re hz)]
  have hp : polynomial f N s = ∑ n ∈ Finset.Icc 1 N, (n:ℂ)^(-s) :=
    Finset.sum_congr rfl fun n hn ↦ by simp [f, Nat.ne_zero_of_lt (Finset.mem_Icc.mp hn).1]
  have hfini := complex_truncation hf he zero_le_one le_rfl zero_le_one (fun _ ↦ 1)
    (differentiable_const _) hi hc hs hs1 hN
  simpa only [hp,mul_one,Complex.ofReal_one,one_mul,zero_sub,sub_zero,mul_comm (1+‖s‖/s.re)] using hfini

end
end Erdos970.AbelResidue19
