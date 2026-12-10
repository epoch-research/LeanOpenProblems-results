import FormalConjecturesUtil
import Submission.Proof.ComplexCut19

/-! # Quantitative L-series truncation for periodic coefficients and archimedean twists -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Twist11
noncomputable section
open Complex Finset Filter MeasureTheory
open scoped LSeries.notation Asymptotics Topology

private theorem tail_int {f : ℕ → ℂ} {s : ℂ} {N : ℕ} {B : ℝ}
    (hs : 1 ≤ s.re) (hN : 1 ≤ N) (hB : 0 ≤ B)
    (hvan : ∀ n ≤ N, f n = 0) (hsm : LSeriesSummable f s)
    (hpre : ∀ n : ℕ, ‖∑ k ∈ Icc 1 n, f k‖ ≤ B*(n:ℝ)^(1/2:ℝ)) :
    ‖LSeries f s‖ ≤ 2 * ‖s‖ * B * (N:ℝ)^(-(1/2:ℝ)) := by
  let F (t : ℝ) := (∑ k ∈ Icc 1 ⌊t⌋₊, f k) * (t:ℂ)^(-(s+1))
  have hpre' : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, f k) =O[atTop] (fun n : ℕ ↦ (n:ℝ)^(1/2:ℝ)) := by
    refine Asymptotics.isBigO_of_le' _ (c:=B) fun n ↦ ?_
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using hpre n
  rw [LSeries_eq_mul_integral _ (by norm_num : 0≤(1/2:ℝ)) (by linarith) hsm hpre',norm_mul]
  change ‖s‖ * ‖∫ t in Set.Ioi (1:ℝ), F t‖ ≤ _
  have hNr : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have he (t : ℝ) (ht : t ≤ N) : F t = 0 := by
    have htN : ⌊t⌋₊ ≤ N := by simpa using Nat.floor_le_floor ht
    simp [F,sum_eq_zero (fun k (hk : k∈Icc 1 ⌊t⌋₊) ↦ hvan k ((mem_Icc.1 hk).2.trans htN))]
  have hinteq : ∫ t in Set.Ioi (1:ℝ), F t = ∫ t in Set.Ioi (N:ℝ), F t := by
    have eq : F = (Set.Ioi (N:ℝ)).indicator F := by
      ext t; by_cases h : (N:ℝ)<t
      · exact (Set.indicator_of_mem h _).symm
      · rw [Set.indicator_of_notMem (show t ∉ Set.Ioi (N:ℝ) from h), he t (le_of_not_gt h)]
    conv_lhs => rw [eq, integral_indicator measurableSet_Ioi, Measure.restrict_restrict_of_subset (Set.Ioi_subset_Ioi hNr)]
  rw [hinteq]
  have hint := (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3/2:ℝ)< -1) (by linarith : 0<(N:ℝ))).const_mul B
  have hnorm : ‖∫ t in Set.Ioi (N:ℝ), F t‖ ≤ ∫ t in Set.Ioi (N:ℝ), B*t^(-(3/2:ℝ)) := by
    apply norm_integral_le_of_norm_le hint
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(N:ℝ)))] with t ht
    have ht1 : 1 ≤ t := hNr.trans (Set.mem_Ioi.1 ht).le
    have ht0 : 0 < t := by linarith
    simp only [F,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos ht0, neg_re,add_re,one_re]
    have hfloor := Nat.floor_le ht0.le
    calc _ ≤ (B*t^(1/2:ℝ))*t^(-(s.re+1)) := by
           gcongr
           exact (hpre _).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hfloor (by positivity)) hB)
         _ = B*t^(1/2-(s.re+1)) := by rw [mul_assoc,←Real.rpow_add ht0,sub_eq_add_neg]
         _ ≤ B*t^(-(3/2:ℝ)) := by gcongr; linarith
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : -(3/2:ℝ)< -1) (by linarith : 0<(N:ℝ))] at hnorm
  calc _ ≤ _ := mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
       _ = _ := by norm_num; ring

/-- Truncate an absolutely convergent L-series with a square-root envelope
for the *signed* coefficient prefixes.  The tail estimate is uniform on `re(s)≥1`. -/
theorem lseries_tail (f : ℕ → ℂ) {s : ℂ} {N : ℕ} {B : ℝ}
    (hs : 1 ≤ s.re) (hN : 1≤N) (hB : 0≤B) (hsm : LSeriesSummable f s)
    (hpre : ∀ n : ℕ, ‖∑ k ∈ Icc 1 n, f k‖ ≤ B*(n:ℝ)^(1/2:ℝ)) :
    ‖LSeries f s - ∑ n ∈ range (N+1), LSeries.term f s n‖ ≤ 4*‖s‖*B*(N:ℝ)^(-(1/2:ℝ)) := by
  classical
  let g (n : ℕ) := if N<n then f n else 0
  have hterm (n : ℕ) : LSeries.term g s n = if N<n then LSeries.term f s n else 0 := by
    by_cases h : N<n <;> simp [LSeries.term_def,g,h]
  have hsmg : LSeriesSummable g s := by
    suffices hh : Summable ((Set.Ioi N).indicator (LSeries.term f s)) by
      apply hh.congr
      intro n
      simp [hterm,Set.indicator]
    exact hsm.indicator _
  have hsg (n : ℕ) : ∑ k ∈ Icc 1 n, g k = ∑ k ∈ Ico (N+1) (n+1), f k := by
    simp only [g, ← sum_filter]; congr 1; ext i; simp; omega
  have hpre_g (n : ℕ) : ‖∑ k ∈ Icc 1 n, g k‖ ≤ (2*B)*(n:ℝ)^(1/2:ℝ) := by
    rw [hsg]
    by_cases h : n≤N
    · rw [Ico_eq_empty_of_le (by omega),sum_empty,norm_zero]; positivity
    have hh : ∑ k ∈ Ico (N+1) (n+1), f k = (∑ k ∈ Icc 1 n, f k) - ∑ k ∈ Icc 1 N, f k := by
      rw [← Ico_add_one_right_eq_Icc,← Ico_add_one_right_eq_Icc, sum_Ico_eq_sub f (by omega : 1≤n+1),
        sum_Ico_eq_sub f (by omega : 1≤N+1), sum_Ico_eq_sub f (by omega : N+1≤n+1)]; abel
    rw [hh]
    apply (norm_sub_le ..).trans
    have hn := hpre n
    have hN' := (hpre N).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (le_of_not_ge h : N≤n) : (N:ℝ)≤n) (by positivity)) hB)
    linarith
  have htail := tail_int hs hN (show 0≤2*B by positivity) (fun n hn ↦ if_neg (not_lt_of_ge hn)) hsmg hpre_g
  have eq : LSeries f s = (∑ n ∈ range (N+1), LSeries.term f s n) + LSeries g s := by
    let a (n : ℕ) := if n∈range (N+1) then LSeries.term f s n else 0
    have h1 (n : ℕ) : LSeries.term f s n = a n + LSeries.term g s n := by rw [hterm]; dsimp [a]; by_cases h : N<n <;> simp [h,show (n<N+1)↔¬N<n by omega]
    change ∑' n, LSeries.term f s n = _
    rw [tsum_congr h1]
    rw [Summable.tsum_add (summable_of_ne_finset_zero (s:=range (N+1)) (fun n hn ↦ if_neg hn)) hsmg]
    rw [tsum_eq_sum (s:=range (N+1)) (fun n hn ↦ if_neg hn)]
    congr 1
    exact sum_congr rfl fun i hi ↦ if_pos hi
  rw [eq,add_sub_cancel_left]
  convert htail using 1; ring


/-- Complete periods vanish, so a nonprincipal character has bounded partial sums. -/
theorem char_prefix {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ≠1) (n : ℕ) :
    ‖∑ k ∈ range n, χ (k:ZMod q)‖ ≤ q := by
  have hz : ∑ k ∈ range q, χ (k:ZMod q) = 0 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
    rw [← Fin.sum_univ_eq_sum_range]
    convert χ.sum_eq_zero_of_ne_one hχ using 1
    exact sum_congr rfl fun i hi ↦ congrArg χ (ZMod.natCast_zmod_val (n:=j+1) (show ZMod (j+1) from i))
  have hz' (d : ℕ) : ∑ k ∈ range (q*d), χ (k:ZMod q)=0 := by
    induction d with
    | zero => simp
    | succ d ih => rw [Nat.mul_succ,sum_range_add,ih,zero_add]; simpa using hz
  have hmod : ((n % q:ℕ):ℝ) ≤ q := by exact_mod_cast (Nat.mod_lt n (Nat.pos_of_ne_zero (NeZero.ne q))).le
  conv_lhs => rw [←Nat.div_add_mod n q, sum_range_add, hz' (n/q), zero_add]
  calc _ ≤ ∑ _k ∈ range (n%q), (1:ℝ) := (norm_sum_le ..).trans (sum_le_sum fun i _ ↦ χ.norm_le_one _)
       _ ≤ _ := by simpa using hmod

private theorem log_prefix (f : ℕ → ℂ) {Q : ℝ}
    (h : ∀ n, ‖∑ k ∈ range n, f k‖ ≤ Q) (n : ℕ) :
    ‖∑ k ∈ range (n+1), (Real.log (k:ℝ)) • f k‖ ≤ (2*Q)*Real.log n := by
  have hg (i : ℕ) : 0 ≤ Real.log (i:ℝ) := by cases i with | zero => simp | succ i => apply Real.log_nonneg; exact_mod_cast Nat.succ_pos i
  have hd (i : ℕ) : 0 ≤ Real.log (i+1:ℕ) - Real.log (i:ℝ) := by
    cases i with
    | zero => simp
    | succ i => apply sub_nonneg.2; apply Real.log_le_log (by positivity); exact_mod_cast Nat.le_succ _
  rw [sum_range_by_parts, Nat.add_sub_cancel]
  apply (norm_sub_le ..).trans
  calc _ ≤ Real.log n * Q + ∑ i ∈ range n, (Real.log ((i+1:ℕ):ℝ)-Real.log (i:ℝ))*Q := by
           apply add_le_add
           · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hg _)]
             exact mul_le_mul_of_nonneg_left (h _) (hg _)
           · refine (norm_sum_le ..).trans (sum_le_sum fun i hi ↦ ?_)
             rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hd i)]
             exact mul_le_mul_of_nonneg_left (h _) (hd i)
       _ = _ := by rw [←sum_mul, Finset.sum_range_sub (fun i : ℕ ↦ Real.log (i:ℝ)) n]; simp; ring


private lemma range_split (f : ℕ → ℂ) (n : ℕ) : ∑ i ∈ range (n+1), f i = f 0 + ∑ i ∈ Icc 1 n, f i := by
  rw [Nat.range_succ_eq_Icc_zero, ←insert_Icc_add_one_left_eq_Icc (Nat.zero_le n),sum_insert (by simp)]
  rfl

private lemma head_bound {f : ℕ → ℂ} {s : ℂ} {N : ℕ} {B : ℝ}
    (hs : 1 ≤ s.re) (hB : 0≤B) (hf : ∀ n ∈ Icc 1 N, ‖f n‖ ≤ B) :
    ‖∑ n ∈ range (N+1), LSeries.term f s n‖ ≤ B * (1+Real.log N) := by
  rw [range_split,LSeries.term_zero,zero_add]
  have hsum : ∑ i ∈ Icc 1 N, ((i:ℝ)⁻¹) = (harmonic N:ℝ) := by rw [harmonic_eq_sum_Icc]; push_cast; rfl
  calc _ ≤ ∑ i ∈ Icc 1 N, B*(i:ℝ)⁻¹ := (norm_sum_le ..).trans <| sum_le_sum fun n hn ↦ by
           have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast (mem_Icc.1 hn).1
           rw [LSeries.term_def, if_neg (by have := (mem_Icc.1 hn).1; omega), norm_div,
             norm_natCast_cpow_of_re_ne_zero _ (by linarith),div_eq_mul_inv]
           apply mul_le_mul (hf n hn) _ (by positivity) hB
           apply inv_anti₀ (by linarith)
           simpa using (Real.rpow_le_rpow_of_exponent_le h1 hs)
       _ ≤ _ := by rw [←mul_sum, hsum]; exact mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) hB

/-- Explicit bounds at `N`; one can take `N ≍ (q+|s|+2)^4` in the closed right half-plane,
working initially with `1 < Re(s)`, to get O(log(q+|s|)) for the function and O(log²) for its derivative. -/
theorem char_trunc {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ≠1)
    {s : ℂ} (hs : 1 < s.re) {N : ℕ} (hN : 1≤N) :
    ‖χ.LFunction s‖ ≤ (1+Real.log N)+4*‖s‖*(q+1:ℝ)*(N:ℝ)^(-(1/2:ℝ)) ∧
    ‖deriv χ.LFunction s‖ ≤ Real.log N*(1+Real.log N)+4*‖s‖*(4*q:ℝ)*(N:ℝ)^(-(1/2:ℝ)) := by
  let f : ℕ → ℂ := fun i ↦ χ (i:ZMod q)
  have hpre := char_prefix χ hχ
  have hnow (n : ℕ) : ‖∑ k ∈ Icc 1 n, f k‖ ≤ (q+1:ℝ)*(n:ℝ)^(1/2:ℝ) := by
    by_cases hn : n=0
    · simp [hn]
    have h₁ : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    calc _ = ‖(∑ k ∈ range (n+1),f k) - f 0‖ := by rw [range_split,add_sub_cancel_left]
         _ ≤ _ := (norm_sub_le ..).trans (add_le_add (hpre _) (χ.norm_le_one _))
         _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_rpow h₁ (by positivity))
  have hg (n : ℕ) : LSeries.logMul f n = (Real.log (n:ℝ)) • f n := by
    simp [LSeries.logMul,Complex.real_smul,ofReal_log (Nat.cast_nonneg n)]
  have hlogsum (n : ℕ) : ‖∑ k ∈ Icc 1 n, LSeries.logMul f k‖ ≤ (4*q:ℝ)*(n:ℝ)^(1/2:ℝ) := by
    have h := log_prefix f hpre n
    simp_rw [← hg] at h
    rw [range_split, show LSeries.logMul f 0 = 0 by simp [hg],zero_add] at h
    have hh := Real.log_le_rpow_div (Nat.cast_nonneg n) (by positivity : 0<(1/2:ℝ))
    have hm := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*(q:ℝ) by positivity)
    linarith
  have hconv : LSeries.abscissaOfAbsConv f < (s.re : EReal) := by
    apply lt_of_le_of_lt _ (EReal.coe_lt_coe_iff.mpr hs)
    apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    exact fun y hy ↦ χ.LSeriesSummable_of_one_lt_re (by simpa using hy)
  have hsm := χ.LSeriesSummable_of_one_lt_re hs
  have h1 := lseries_tail f hs.le hN (by positivity : 0≤(q+1:ℝ)) hsm hnow
  have h2 := lseries_tail _ hs.le hN (by positivity : 0≤(4*q:ℝ)) (LSeriesSummable_logMul_of_lt_re hconv) hlogsum
  have hN' : 1≤(N:ℝ) := by exact_mod_cast hN
  have hbd := head_bound (s:=s) (N:=N) (f:=f) hs.le zero_le_one (fun n _ ↦ χ.norm_le_one _)
  rw [one_mul] at hbd
  have hbd' := head_bound (s:=s) (N:=N) (f:=LSeries.logMul f) hs.le (Real.log_nonneg hN') (fun n hn ↦ by
    rw [hg,norm_smul,Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast (mem_Icc.1 hn).1))]
    apply (mul_le_of_le_one_right (Real.log_nonneg (by exact_mod_cast (mem_Icc.1 hn).1)) (χ.norm_le_one _)).trans
    exact Real.log_le_log (by exact_mod_cast (mem_Icc.1 hn).1) (by exact_mod_cast (mem_Icc.1 hn).2))
  rw [χ.LFunction_eq_LSeries hs,χ.deriv_LFunction_eq_deriv_LSeries hs,LSeries_deriv hconv,norm_neg]
  constructor
  · linarith [norm_le_norm_sub_add (LSeries f s) (∑ n ∈ range (N+1), LSeries.term f s n)]
  · linarith [norm_le_norm_sub_add (LSeries (LSeries.logMul f) s) (∑ n ∈ range (N+1), LSeries.term (LSeries.logMul f) s n)]
private theorem mono_weight_prefix (f : ℕ → ℂ) (w : ℕ → ℝ) (hw : Monotone w)
    (hw0 : 0≤w 0) {B Q : ℝ} (hQ : 0≤Q) (h : ∀ n, ‖∑ k ∈ range n, f k‖ ≤ Q)
    (hB : ‖f 0‖ ≤ B) (n : ℕ) :
    ‖∑ k ∈ Icc 1 n, w k • f k‖ ≤ (2*Q+B)*w n := by
  have hpos (i : ℕ) : 0 ≤ w i := hw0.trans (hw (Nat.zero_le i))
  have hsub (i : ℕ) : 0 ≤ w (i+1) - w i := sub_nonneg.2 (hw (Nat.le_succ i))
  have hR : ‖∑ k ∈ range (n+1), w k • f k‖ ≤ 2*Q*w n := by
    rw [sum_range_by_parts,Nat.add_sub_cancel]
    apply (norm_sub_le ..).trans
    calc _ ≤ w n * Q + ∑ i ∈ range n, (w (i+1)-w i)*Q := by
             apply add_le_add
             · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hpos n)]
               exact mul_le_mul_of_nonneg_left (h _) (hpos n)
             · apply (norm_sum_le ..).trans <| sum_le_sum fun i hi ↦ ?_
               rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hsub i)]
               exact mul_le_mul_of_nonneg_left (h _) (hsub i)
         _ ≤ _ := by rw [←sum_mul,sum_range_sub]; nlinarith [mul_nonneg hQ hw0]
  have h0 : ‖w 0 • f 0‖ ≤ w n * B := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw0]
    exact mul_le_mul (hw (Nat.zero_le n)) hB (norm_nonneg _) (hpos n)
  have he : ∑ k ∈ Icc 1 n, w k • f k = (∑ k ∈ range (n+1), w k • f k) - w 0 • f 0 := by
    rw [range_split,add_sub_cancel_left]
  rw [he]
  apply (norm_sub_le _ _).trans
  linarith

private lemma powlog (n j : ℕ) (hn : 1≤n) :
    Real.log (n:ℝ)^j ≤ (2*((j:ℝ)+1))^j * (n:ℝ)^(1/2:ℝ) := by
  let d : ℝ := 2*((j:ℝ)+1)
  have hd : 0<d := by dsimp [d]; positivity
  have h1 : 1≤(n:ℝ) := by exact_mod_cast hn
  have hh := Real.log_le_rpow_div (Nat.cast_nonneg n) (inv_pos.2 hd)
  rw [div_inv_eq_mul] at hh
  calc _ ≤ ((n:ℝ)^d⁻¹*d)^j := pow_le_pow_left₀ (Real.log_nonneg h1) hh j
       _ = d^j*(n:ℝ)^(d⁻¹*(j:ℝ)) := by rw [mul_pow,Real.rpow_mul_natCast (by positivity)]; ring
       _ ≤ _ := by
         gcongr
         rw [inv_mul_eq_div]
         apply (div_le_iff₀ hd).2
         dsimp [d]; linarith

/-- Logarithmic moment of the coefficients (`log(0)` is zero, and the L-term at zero vanishes). -/
def moment (f : ℕ → ℂ) (j : ℕ) (s : ℂ) : ℂ := LSeries (LSeries.logMul^[j] f) s

private lemma iter_log (f : ℕ → ℂ) (j n : ℕ) :
    (LSeries.logMul^[j] f) n = (Real.log (n:ℝ)^j) • f n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply',LSeries.logMul,ih,pow_succ,Complex.real_smul,Complex.real_smul,
      ofReal_mul,ofReal_log (Nat.cast_nonneg n),ofReal_natCast]; ring

private theorem cutoff_pow {M : ℕ} (hM : 1≤M) :
    ((M^4:ℕ):ℝ)^(-(1/2:ℝ)) = ((M:ℝ)^2)⁻¹ := by
  have h : 0≤(M:ℝ) := by positivity
  rw [Nat.cast_pow,Real.rpow_neg (by positivity),← Real.rpow_natCast_mul h]
  norm_num

/-- Uniform bound for any fixed moment, using only bounded signed coefficient prefixes,
unit-modulus coefficients and absolute convergence in the right half-plane. -/
theorem bounded_moment (f : ℕ → ℂ) {Q : ℝ} (j : ℕ) (hQ : 0≤Q)
    (h : ∀ n, ‖∑ k ∈ range n, f k‖ ≤ Q) (hf : ∀ n, ‖f n‖ ≤ 1)
    (hh : ∀ z : ℂ, 1<z.re → LSeriesSummable f z)
    {s : ℂ} (hs : 1<s.re) {M : ℕ} (hM : 1≤M) (hMQ : Q+1≤M) (hMs : ‖s‖≤M) :
    ‖moment f j s‖ ≤ (1+4*Real.log (M:ℝ))^(j+1)+12*(2*((j:ℝ)+1))^j := by
  let w (n:ℕ) := Real.log (n:ℝ)^j
  have hlog0 (i : ℕ) : 0≤Real.log (i:ℝ) := by cases i with
    | zero => simp
    | succ i => apply Real.log_nonneg; exact_mod_cast Nat.succ_pos i
  have hw : Monotone w := by
    intro a b hab
    apply pow_le_pow_left₀ (hlog0 a) _ j
    rcases eq_zero_or_pos a with rfl|ha
    · simpa using hlog0 b
    exact Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast hab)
  have hw0 (n) : 0≤w n := pow_nonneg (hlog0 n) _
  have hpre (n : ℕ) : ‖∑ k ∈ Icc 1 n, (LSeries.logMul^[j] f) k‖ ≤
      (3*(Q+1)*(2*((j:ℝ)+1))^j)*(n:ℝ)^(1/2:ℝ) := by
    rcases eq_zero_or_pos n with rfl|hn
    · simp
    simp_rw [iter_log]
    calc _ ≤ (2*Q+1)*w n := mono_weight_prefix _ _ hw (hw0 0) hQ h (hf 0) _
         _ ≤ (3*(Q+1))*((2*((j:ℝ)+1))^j*(n:ℝ)^(1/2:ℝ)) := by
           exact mul_le_mul (by linarith) (powlog n j hn) (hw0 n) (by positivity)
         _ = _ := by ring
  have hconv : LSeries.abscissaOfAbsConv f < (s.re:EReal) := by
    apply lt_of_le_of_lt _ (EReal.coe_lt_coe_iff.mpr hs)
    apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    exact fun y hy ↦ hh y (by simpa using hy)
  have hsm : LSeriesSummable (LSeries.logMul^[j] f) s :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (LSeries.absicssaOfAbsConv_logPowMul.symm ▸ hconv)
  let N := M^4
  have hN : 1≤N := by dsimp [N]; exact one_le_pow₀ hM
  have htail := lseries_tail _ hs.le hN (show 0≤3*(Q+1)*(2*((j:ℝ)+1))^j by positivity) hsm hpre
  have hbd := head_bound (N:=N) (f:=LSeries.logMul^[j] f) (s:=s) hs.le (hw0 N) (fun n hn ↦ by
    rw [iter_log, norm_smul,Real.norm_eq_abs,abs_of_nonneg (hw0 n)]
    exact (mul_le_of_le_one_right (hw0 n) (hf n)).trans (hw (mem_Icc.mp hn).2))
  have hsum := hh s hs
  have hnorm := norm_le_norm_sub_add (moment f j s) (∑ i ∈ range (N+1),LSeries.term (LSeries.logMul^[j] f) s i)
  change ‖moment f j s - _‖ ≤ _ at htail
  have hbound : ‖moment f j s‖ ≤ w N*(1+Real.log (N:ℝ))+4*‖s‖*(3*(Q+1)*(2*((j:ℝ)+1))^j)*(N:ℝ)^(-(1/2:ℝ)) := by linarith
  apply hbound.trans
  have hlM : 0≤Real.log (M:ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  apply add_le_add
  · dsimp [w,N]
    rw [Nat.cast_pow,Real.log_pow]; norm_num
    rw [pow_succ]; gcongr; linarith
  dsimp [N]
  rw [cutoff_pow hM]
  calc _ ≤ 4*(M:ℝ)*(3*(M:ℝ)*(2*((j:ℝ)+1))^j)*((M:ℝ)^2)⁻¹ := by gcongr
       _ = _ := by
         have hp : (M:ℝ)≠0 := by exact_mod_cast (show M≠0 by omega)
         field_simp; ring

/-- The logarithmic moments of a nonprincipal Dirichlet character grow no faster
than a fixed power of the logarithm of any height-conductor majorant `M`. -/
theorem char_moment {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ≠1) (j : ℕ)
    {s : ℂ} (hs : 1<s.re) {M : ℕ} (hM : 1≤M) (hq : q+1≤M) (hsM : ‖s‖≤M) :
    ‖moment (fun i ↦ χ (i:ZMod q)) j s‖ ≤ (1+4*Real.log (M:ℝ))^(j+1)+12*(2*((j:ℝ)+1))^j :=
  bounded_moment _ _ (by positivity) (char_prefix _ hχ) (fun n ↦ χ.norm_le_one _)
    (fun s hs ↦ χ.LSeriesSummable_of_one_lt_re hs) hs hM (by exact_mod_cast hq) hsM

end
end Erdos970.Twist11
#print axioms Erdos970.Twist11.char_moment
