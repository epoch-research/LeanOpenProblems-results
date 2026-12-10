import Mathlib

namespace JacobPoly
open Finset Real
noncomputable section

theorem card_divisibles (z p : ℕ) (hp : 0 < p) :
    ((Finset.Ioc 0 z).filter (p ∣ ·)).card = z / p := by
  classical
  have hinj := Finset.card_nbij' (s := (Finset.Ioc 0 z).filter (p ∣ ·))
      (t := Finset.Ioc 0 (z/p)) (fun n => n/p) (fun u => u*p)
  rw [← show (Finset.Ioc 0 (z / p)).card = z / p by simp]
  apply hinj
  · intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn,hpn⟩
    exact Finset.mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (mem_Ioc.mp hn).1 hpn) hp,
      Nat.div_le_div_right (mem_Ioc.mp hn).2⟩
  · intro u hu
    rcases Finset.mem_Ioc.mp hu with ⟨hu1,hu2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by positivity,Nat.mul_le_of_le_div _ _ _ hu2⟩,
      dvd_mul_left _ _⟩
  · intro n hn; exact Nat.div_mul_cancel (Finset.mem_filter.mp hn).2
  · intro u _; exact Nat.mul_div_cancel _ hp

def pp (p : ℕ) : ℝ := (p:ℝ)⁻¹
lemma pp_nonneg (p : ℕ) : 0 ≤ pp p := by unfold pp; positivity
lemma pp_le_half {p : ℕ} (h : p.Prime) : pp p ≤ 1/2 := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast h.two_le
  dsimp [pp]
  rw [inv_eq_one_div]
  gcongr

def vol (H : Finset ℕ) : ℝ := ∏ p ∈ H, (1 - pp p)

end
end JacobPoly


/-! Elementary first Mertens estimate from Chebyshev's bounds. -/

namespace JacobPoly.Mertens
open Finset Real
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

def lambdaMass (N : ℕ) : ℝ := ∑d ∈ Ioc 0 N, Λ d / d

def logMass (N : ℕ) : ℝ := ∑p ∈ N.primesLE, log p / p

lemma factorial_lambda (N : ℕ) : ∑ d ∈ Ioc 0 N, ↑(N/d)*Λ d = log N.factorial := by
  classical
  calc ∑ d ∈ Ioc 0 N, ↑(N/d)*Λ d = ∑ d ∈ Ioc 0 N, ∑ n ∈ Ioc 0 N, if d∣n then Λ d else 0 := by
          apply sum_congr rfl; intro d hd; rw [← sum_filter]
          simp [card_divisibles N d (mem_Ioc.mp hd).1]
    _ = _ := sum_comm
    _ = ∑ n ∈ Ioc 0 N, log ↑n := by
          apply sum_congr rfl; intro n hn; rw [← sum_filter, ← ArithmeticFunction.vonMangoldt_sum]
          congr 1
          ext d; rw [mem_filter,Nat.mem_divisors,mem_Ioc]
          have hh := mem_Ioc.mp hn
          constructor
          · rintro ⟨_,hd⟩; exact ⟨hd,hh.1.ne'⟩
          · rintro ⟨hd,_⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos hd hh.1,(Nat.le_of_dvd hh.1 hd).trans hh.2⟩,hd⟩
    _ = _ := by
          induction N with
          | zero => simp
          | succ n ih =>
              rw [sum_Ioc_succ_top (by omega),ih,Nat.factorial_succ,Nat.cast_mul,log_mul (by positivity) (by positivity)]
              ring

lemma lambda_error (N : ℕ) (hN : 0<N) : |lambdaMass N - log N| ≤ log 4+5 := by
  have hnr : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hround : ∑ d ∈ Ioc 0 N, ↑(N/d)*Λ d ≤ lambdaMass N*N := by
    rw [lambdaMass,Finset.sum_mul]; exact sum_le_sum fun d hd =>
      calc (↑(N/d):ℝ)*Λ d ≤ ((N:ℝ)/d)*Λ d := mul_le_mul_of_nonneg_right Nat.cast_div_le ArithmeticFunction.vonMangoldt_nonneg
        _ = _ := by ring
  have hround' : lambdaMass N*N ≤ (∑ d ∈ Ioc 0 N, ↑(N/d)*Λ d) + Chebyshev.psi N := by
    rw [lambdaMass,Finset.sum_mul,Chebyshev.psi,Nat.floor_natCast,← sum_add_distrib]
    apply sum_le_sum; intro d hd
    have hdp := (mem_Ioc.mp hd).1
    have hh : (N:ℝ)/d < ↑(N/d)+1 := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hdp),mul_comm]
      exact_mod_cast Nat.lt_mul_div_succ N hdp
    simp only [div_eq_mul_inv] at hh ⊢
    linarith only [mul_le_mul_of_nonneg_right hh.le (ArithmeticFunction.vonMangoldt_nonneg (n := d))]
  rw [factorial_lambda] at hround hround'
  have hu0 := Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos N)) (Nat.cast_le.mpr (Nat.factorial_le_pow N))
  rw [Nat.cast_pow, Real.log_pow] at hu0
  have hl0 := Stirling.le_log_factorial_stirling hN.ne'
  have hpi : 0 ≤ log (2*π) := log_nonneg (by linarith only [Real.pi_gt_three])
  have hpsi := Chebyshev.psi_le_const_mul_self hnr.le
  have lpos : 0 ≤ log (4:ℝ) := log_nonneg (by norm_num)
  rw [abs_le]
  constructor
  · apply (mul_le_mul_iff_left₀ hnr).mp
    nlinarith only [hl0,hround,hpi,Real.log_natCast_nonneg N,hnr,mul_nonneg hnr.le lpos]
  · apply (mul_le_mul_iff_left₀ hnr).mp
    nlinarith only [hu0,hround',hpsi,hnr]

def excess (n : ℕ) : ℝ := Λ n - (if n.Prime then log n else 0)
lemma excess_nonneg (n : ℕ) : 0 ≤ excess n := by
  unfold excess; split_ifs with h
  · simp [ArithmeticFunction.vonMangoldt_apply_prime h]
  · simp
lemma excess_cum (N : ℕ) : ∑ d∈Ioc 0 N, excess d = Chebyshev.psi N - Chebyshev.theta N := by
  rw [Chebyshev.psi,Nat.floor_natCast,Chebyshev.theta_eq_sum_primesLE_log,Nat.primesLE_eq_filter_Ioc_zero,Finset.sum_filter,← Finset.sum_sub_distrib]
  rfl
lemma weighted_excess (N : ℕ) : lambdaMass N-logMass N = ∑ d∈Ioc 0 N, excess d /d := by
  unfold lambdaMass logMass excess; rw [Nat.primesLE_eq_filter_Ioc_zero,Finset.sum_filter,← Finset.sum_sub_distrib]
  apply sum_congr rfl; intro n _; split_ifs <;> ring

lemma weighted_excess_bounded : ∃ C, 0≤C ∧ ∀ N, lambdaMass N - logMass N ≤ C := by
  classical
  obtain ⟨C,hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let c := max 0 C
  have hc : 0≤c := le_max_left ..
  let r := (√2:ℝ)⁻¹
  have hs : (0:ℝ) < √2 := by positivity
  have hs1 : (1:ℝ) < √2 := by nlinarith only [hs,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  have hr : 0≤r := inv_nonneg.mpr hs.le
  have hr1 : r<1 := inv_lt_one_of_one_lt₀ hs1
  have hsum := summable_geometric_of_lt_one hr hr1
  have hblock (i : ℕ) : ∑n ∈ Ioc (2^i) (2^(i+1)), excess n /n ≤ (c*√2)*r^i := by
    let b := 2^i
    have hb : 0 < (b:ℝ) := by dsimp [b];positivity
    calc ∑n ∈ Ioc (2^i) (2^(i+1)), excess n /n ≤ ∑n ∈ Ioc b (2^(i+1)), excess n /b := by
          apply sum_le_sum; intro n hn
          apply div_le_div_of_nonneg_left (excess_nonneg _) hb (Nat.cast_le.mpr (mem_Ioc.mp hn).1.le)
      _ ≤ ∑n ∈ Ioc 0 (2^(i+1)), excess n /b := sum_le_sum_of_subset_of_nonneg
            (fun _ hh => mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt (mem_Ioc.mp hh).1,(mem_Ioc.mp hh).2⟩)
            (fun n _ _ => div_nonneg (excess_nonneg n) hb.le)
      _ = (Chebyshev.psi (↑(2^(i+1):ℕ)) - Chebyshev.theta (↑(2^(i+1):ℕ)))/b := by rw [← sum_div,excess_cum]
      _ ≤ C * √(↑(2^(i+1):ℕ)) /b := div_le_div_of_nonneg_right (hC _) hb.le
      _ ≤ c * √(↑(2^(i+1):ℕ)) /b := by gcongr; exact le_max_right ..
      _ = _ := by
          dsimp [b,r]; push_cast
          have hh : √((2:ℝ)^(i+1)) = (√2)^i * √2 := by
            rw [pow_succ,Real.sqrt_mul (by positivity)]
            congr 1
            induction i with
            | zero => simp
            | succ i ih => rw [pow_succ, Real.sqrt_mul (by positivity),ih (by positivity),pow_succ]
          have he : (2:ℝ)^i = (√2^i)^2 := by rw [pow_right_comm,Real.sq_sqrt (by norm_num)]
          rw [hh,he,inv_pow]
          field_simp
  let f (n : ℕ) : ℝ := excess n / n
  have hmono : Monotone (fun n : ℕ => ∑ d∈ Ioc 0 n, f d) := by
    intro n m h; exact sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right h)
       (fun d _ _ => div_nonneg (excess_nonneg d) (by positivity))
  have hpre (i : ℕ) : ∑n ∈ Ioc 0 (2^i), f n ≤ c*√2*(∑j∈range i, r^j) := by
    induction i with
    | zero => norm_num [f,excess]
    | succ i ih =>
      rw [← Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le (2^i)) (by rw [pow_succ];omega : 2^i ≤ 2^(i+1)),sum_union (by
        apply disjoint_left.mpr; intro n h₁ h₂; exact (mem_Ioc.mp h₂).1.not_ge (mem_Ioc.mp h₁).2),sum_range_succ,mul_add]
      exact add_le_add ih (hblock i)
  use c * √2 * ∑' j:ℕ, r^j
  refine ⟨mul_nonneg (mul_nonneg hc hs.le) (tsum_nonneg fun j => pow_nonneg hr j),?_⟩
  intro N; rw [weighted_excess]
  exact (hmono (Nat.lt_pow_self (by decide : 1<2) (n:=N)).le).trans ((hpre N).trans
       (mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ (fun j _ => pow_nonneg hr j)) (mul_nonneg hc hs.le)))

theorem log_mass_error : ∃ C : ℝ, 0≤C ∧ ∀N : ℕ, 0<N → |logMass N - log N| ≤ C := by
  obtain ⟨c,hc,he⟩ := weighted_excess_bounded
  refine ⟨log 4+5+c,by linarith only [hc,log_nonneg (by norm_num : (1:ℝ)≤4)],?_⟩
  intro N hn
  have hm := abs_le.mp (lambda_error N hn)
  have hx := he N
  have hnn : 0 ≤ lambdaMass N - logMass N := by
    rw [weighted_excess]; exact sum_nonneg (fun d _ => div_nonneg (excess_nonneg d) (by positivity))
  rw [abs_le]; constructor <;> linarith only [hm.1,hm.2,hc,hx,hnn]

end
end JacobPoly.Mertens


/-! Elementary Mertens product asymptotic. We do not identify the positive leading constant. -/

namespace JacobPoly.Mertens
open Finset Real Filter Topology
noncomputable section

def logU (N : ℕ) : ℝ := ∑p ∈ N.primesLE, -log (1-pp p)
lemma exp_logU (N : ℕ) : exp (logU N) = (vol (Nat.primesLE N))⁻¹ := by
  rw [logU, Real.exp_sum, vol, ←Finset.prod_inv_distrib]
  refine prod_congr rfl fun p hp => ?_
  rw [exp_neg, exp_log (by linarith only [pp_le_half (Nat.prime_of_mem_primesLE hp)])]

lemma log_interval {u v : ℝ} (hu:0<u) (hv:0<v) :
    (v-u)/v ≤ log v - log u ∧ log v - log u ≤ (v-u)/u := by
  obtain h1 := Real.log_le_sub_one_of_pos (div_pos hu hv)
  obtain h2 := Real.log_le_sub_one_of_pos (div_pos hv hu)
  rw [Real.log_div hu.ne' hv.ne'] at h1; rw [Real.log_div hv.ne' hu.ne'] at h2
  have he1 : u/v-1 = -(v-u)/v := by field_simp; ring
  have he2 : v/u-1 = (v-u)/u := by field_simp
  rw [he1] at h1; rw [he2] at h2
  simp only [neg_div] at h1
  constructor <;> linarith

lemma log_one_sub_inv_corr {u : ℝ} (hu : 1<u) :
    0 ≤ -log (1-u⁻¹) - u⁻¹ ∧ -log (1-u⁻¹) - u⁻¹ ≤ (u-1)⁻¹-u⁻¹ := by
  have hu0 : 0<u := by linarith
  have hc : 0 < 1 - u⁻¹ := by linarith only [inv_lt_one_of_one_lt₀ hu]
  have h1 := log_le_sub_one_of_pos hc
  have h2 := (log_interval hc (by norm_num : 0<(1:ℝ))).2
  rw [log_one] at h2
  have he2 : (1-(1-u⁻¹))/(1-u⁻¹) = (u-1)⁻¹ := by field_simp; ring
  rw [he2] at h2; constructor <;> linarith

lemma prod_log_increment {n : ℕ} (hn : 2 ≤ n) :
    let v : ℝ := (n:ℝ)+1
    let t := log v
    let e := logU (n+1)-logU n-(logMass (n+1)-logMass n)/t
    0 ≤ e ∧ e ≤ (n:ℝ)⁻¹ - v⁻¹ := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have ht : 0 < log ((n:ℝ)+1) := log_pos (by linarith)
  dsimp only
  simp only [logU, logMass, Nat.primesLE_succ]
  by_cases hp : (n+1).Prime
  · simp only [if_pos hp, sum_insert (Nat.notMem_primesLE n), add_sub_cancel_right,pp,Nat.cast_add_one]
    have hh := log_one_sub_inv_corr (by linarith : 1 < (n:ℝ)+1)
    rw [add_sub_cancel_right] at hh
    convert hh using 2 <;> field_simp
  · simp only [if_neg hp, sub_self,zero_div, le_refl,true_and,sub_nonneg]
    exact inv_anti₀ (by linarith) (by linarith)

/-- Telescoping an absolutely controlled total variation with a vanishing tail envelope. -/
lemma limit_telescope {f g : ℕ → ℝ} (hg : ∀n,0≤g n) (hgl : Tendsto g atTop (𝓝 0))
    (hd : ∀n,|f (n+1)-f n| ≤ g n - g (n+1)) : ∃ b,∀n, |f n-b| ≤ g n := by
  have hmn (n m : ℕ) (hnm : n ≤ m) : |f m - f n| ≤ g n - g m := by
    induction m,hnm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
        exact (abs_sub_le ..).trans ((add_le_add (hd m) ih).trans (by linarith only))
  have hc := cauchySeq_of_le_tendsto_0' g (s := f) (fun n m hnm => by
    rw [Real.dist_eq,abs_sub_comm]; linarith only [hmn n m hnm,hg m]) hgl
  obtain ⟨b,hb⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨b,fun n => le_of_tendsto ((tendsto_const_nhds.sub hb).abs) ?_⟩
  filter_upwards [eventually_ge_atTop n] with m hm
  change |f n - f m| ≤ g n
  rw [abs_sub_comm]; linarith only [hmn n m hm,hg m]

private lemma step_helper {u v l t e e' X X' C : ℝ}
    (hu : 1 < u) (hv : v=u+1) (hl : l=log u) (ht : t=log v)
    (he : |e|≤C) (_hC : 0≤C)
    (hplus : X'-X-((e'+t)-(e+l))/t ≤ u⁻¹-v⁻¹)
    (hminus : 0 ≤ X'-X-((e'+t)-(e+l))/t) :
    |(X' - log t-e'/t)-(X - log l-e/l)| ≤
      ((C+1)/l+u⁻¹)-((C+1)/t+v⁻¹) := by
  have huv : u≤v := by linarith
  have hu0 : 0<u := by linarith
  have hv0 : 0<v := by linarith
  have hl0 : 0<l := hl ▸ log_pos hu
  have ht0 : 0<t := ht ▸ log_pos (by linarith)
  have hlt : l≤t := hl ▸ ht ▸ log_le_log hu0 huv
  have hli : 0≤l⁻¹-t⁻¹ := sub_nonneg.mpr (inv_anti₀ hl0 hlt)
  have hui : 0≤u⁻¹-v⁻¹ := sub_nonneg.mpr (inv_anti₀ hu0 huv)
  have hsl : t-l ≤ 1 := by
    rw [ht,hl]; exact (log_interval hu0 hv0).2.trans ((div_le_one₀ hu0).mpr (by linarith))
  have h1 := (log_interval hl0 ht0)
  rw [abs_le] at he ⊢
  have h2 := mul_nonneg (sub_nonneg.mpr hsl) hli
  have h3 := mul_le_mul_of_nonneg_right he.1 hli
  have h4 := mul_le_mul_of_nonneg_right he.2 hli
  simp only [div_eq_mul_inv] at hplus hminus h1 ⊢
  constructor <;> linarith only [hplus,hminus,h1.1,h1.2,h2,h3,h4,hui,hli]

theorem log_euler_error : ∃ b C : ℝ, 0≤C ∧ ∀N : ℕ, 2≤N → |logU N - log (log N)-b| ≤ C / log N := by
  obtain ⟨C,hC,hbound⟩ := log_mass_error
  let u (n : ℕ) : ℝ := ↑(n+2:ℕ)
  let l (n : ℕ) := log (u n)
  let e (n : ℕ) := logMass (n+2)-l n
  let f (n : ℕ) := logU (n+2)-log (l n)- e n/l n
  let g (n : ℕ) := (C+1)/l n + (u n)⁻¹
  have hl (n:ℕ) : 0<l n := log_pos (Nat.one_lt_cast.mpr (by omega))
  have hue (n:ℕ) : |e n| ≤ C := by simpa [e,l,u] using hbound (n+2) (by omega)
  have hd (n:ℕ) : |f (n+1)-f n| ≤ g n - g (n+1) := by
    have hu : u (n+1) = u n + 1 := by dsimp [u]; exact_mod_cast (show n+1+2=n+2+1 by omega)
    have hh := prod_log_increment (n:=n+2) (by omega)
    dsimp only at hh
    change 0 ≤ logU (n+1+2)-logU (n+2)-(logMass (n+1+2)-logMass (n+2))/log (u n+1) ∧ _ at hh
    apply step_helper (Nat.one_lt_cast.mpr (by omega : 1<n+2)) hu rfl rfl (hue n) hC
    · simpa only [e,sub_add_cancel,l,hu,u] using hh.2
    · simpa only [e,sub_add_cancel,l,hu,u] using hh.1
  have hgn (n:ℕ) : 0≤ g n := by dsimp only [g]; have := hl n; dsimp [u];positivity
  have hut : Tendsto u atTop atTop := tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have hlg : Tendsto l atTop atTop := tendsto_log_atTop.comp hut
  have hgl : Tendsto g atTop (𝓝 0) := by
    simpa [g,div_eq_mul_inv] using ((hlg.inv_tendsto_atTop.const_mul (C+1)).add hut.inv_tendsto_atTop)
  obtain ⟨b,h⟩ := limit_telescope hgn hgl hd
  refine ⟨b,2*C+2,by linarith,?_⟩
  rintro (_|_|n) hn <;> try omega
  change |logU (n+2)-log (l n)-b| ≤ (2*C+2)/l n
  have he := abs_le.mp (hue n)
  have hf := abs_le.mp (h n)
  change -((C+1)/l n+(u n)⁻¹) ≤ (logU (n+2)-log (l n)-e n/l n)-b ∧ (logU (n+2)-log (l n)-e n/l n)-b ≤ ((C+1)/l n+(u n)⁻¹) at hf
  have hh := hl n
  have hu0 : 0<u n := by dsimp [u];positivity
  have hu' : (u n)⁻¹ ≤ (l n)⁻¹ := inv_anti₀ hh (log_le_self hu0.le)
  have h1 := div_le_div_of_nonneg_right he.1 hh.le
  have h2 := div_le_div_of_nonneg_right he.2 hh.le
  rw [abs_le]; simp only [div_eq_mul_inv] at hf h1 h2 ⊢
  constructor <;> linarith only [hf.1,hf.2,h1,h2,hu']

/-- The Mertens product grows like an unspecified positive constant times `log N`,
with a bounded additive error. -/
theorem euler_product_error : ∃ c : ℝ, 0<c ∧ ∃ B : ℝ, 0≤B ∧
    ∀ N : ℕ, |(vol N.primesLE)⁻¹ - c * log N| ≤ B := by
  obtain ⟨b,C,hC,hb⟩ := log_euler_error
  let c := exp b
  have hc : 0<c := exp_pos _
  refine ⟨c,hc,?_⟩
  let hL : Tendsto (fun n : ℕ => log n) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbig : ∀ᶠ n : ℕ in atTop, |(vol n.primesLE)⁻¹ - c * log n| ≤ 2*c*C := by
    filter_upwards [eventually_ge_atTop 2, hL.eventually_ge_atTop C] with N hn hC'
    have hln : 0 < log N := log_pos (by exact_mod_cast (by omega : 1<N))
    let x := logU N - log (log N) - b
    have hx : |x| ≤ C / log N := hb N hn
    have hsmall : |x| ≤ 1 := hx.trans ((div_le_one₀ hln).mpr hC')
    have hE : (vol N.primesLE)⁻¹ = exp x * (c * log N) := by
      rw [←exp_logU,show logU N=x+(b+log (log N)) by dsimp [x]; ring,exp_add,exp_add,exp_log hln]
    rw [hE, ← sub_one_mul, abs_mul,abs_of_nonneg (mul_nonneg hc.le hln.le)]
    calc |exp x - 1| * (c*log N) ≤ 2 * |x| * (c*log N) := mul_le_mul_of_nonneg_right (abs_exp_sub_one_le hsmall) (mul_nonneg hc.le hln.le)
      _ ≤ 2*(C/log N)*(c*log N) := by gcongr
      _ = _ := by field_simp
  obtain ⟨N,hN⟩ := eventually_atTop.mp hbig
  let R := ∑ i ∈ range N, |(vol i.primesLE)⁻¹ - c*log i|
  have hR : 0≤R := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨2*c*C+R,by positivity,fun n => ?_⟩
  by_cases hn : n < N
  · have hh : |(vol n.primesLE)⁻¹ - c*log n| ≤ R := by
      dsimp only [R]; exact single_le_sum (fun i (_ : i ∈ range N) => abs_nonneg ((vol i.primesLE)⁻¹ - c * log i)) (mem_range.mpr hn)
    linarith only [hh,mul_nonneg hc.le hC]
  · linarith only [hN n (by omega),hR]

/-- Exclusive endpoint version, suitable for attaching an Euler-product scale to each prime. -/
theorem euler_product_error_lt : ∃ c : ℝ, 0<c ∧ ∃ B : ℝ, 0≤B ∧
    ∀ N : ℕ, |(vol N.primesBelow)⁻¹ - c * log N| ≤ B := by
  obtain ⟨c,hc,B,hB,h⟩ := euler_product_error
  refine ⟨c,hc,B+c+1,by linarith,?_⟩
  rintro (_|_|n)
  · simp [Nat.primesBelow,vol];linarith
  · rw [show (1:ℕ).primesBelow = ∅ by decide]; simp [vol]; linarith
  have hu : 0 < ((n+1:ℕ):ℝ) := by positivity
  have hv : 0 < ((n+1+1:ℕ):ℝ) := by positivity
  have he : |log ↑(n+1:ℕ) - log ↑(n+1+1:ℕ)| ≤ 1 := by
    have hu1 : (1:ℝ) ≤ ↑(n+1:ℕ) := by norm_cast; omega
    have hh := (log_interval hu hv).2
    have hh' : ((↑(n+1+1:ℕ):ℝ)-↑(n+1:ℕ))/↑(n+1:ℕ) ≤ 1 := by
      rw [div_le_one₀ hu]; push_cast; linarith
    rw [abs_of_nonpos (by apply sub_nonpos.mpr; gcongr; omega)]
    linarith only [hh,hh']
  calc |(vol (n+1+1).primesBelow)⁻¹ - c*log ↑(n+1+1:ℕ)|
    ≤ |(vol (n+1).primesLE)⁻¹ - c*log ↑(n+1:ℕ)| + |c*log ↑(n+1:ℕ)-c*log ↑(n+1+1:ℕ)| := abs_sub_le ..
    _ ≤ _ := by rw [← mul_sub,abs_mul,abs_of_pos hc]; linarith only [h (n+1),mul_le_mul_of_nonneg_left he hc.le]

end
end JacobPoly.Mertens
