import Submission.SimplePrimes

/-!
# Cancellation of idempotent Fourier coefficients along polynomial values

The frequencies may be polynomial functions of the argument, with a bound
only on the integer confining the simultaneous prime divisors. Use the
small-divisor majorant to transfer the estimate from simple root lifts.
-/

noncomputable section
open Finset Filter Real Polynomial
open scoped ArithmeticFunction.sigma Topology

namespace Erdos975

variable {f H : ℤ[X]} {R d N : ℕ} {ε : ℝ}

lemma confined_resultant (hd : f.natDegree ≠ 0) (H : ℤ[X]) :
    Confined f H (f.resultant H).natAbs := by
  obtain ⟨a,b,_,_,hab⟩ := exists_mul_add_mul_eq_C_resultant f H le_rfl le_rfl (Or.inl hd)
  intro p _ n hf hh
  have he := congrArg (Polynomial.eval n) hab
  rw [eval_add,eval_mul,eval_mul,eval_C] at he
  rw [← he]
  simpa using Int.natAbs_dvd_natAbs.mpr (dvd_add (hf.mul_right (a.eval n))
    (hh.mul_right (b.eval n)))

def idRatio (f H : ℤ[X]) (n : ℕ) :=
  ‖idSum (polyVal f n) (H.eval (n:ℤ))‖ / σ 0 (polyVal f n)

lemma idRatio_mem (f H : ℤ[X]) (n : ℕ) : idRatio f H n ∈ Set.Icc (0:ℝ) 1 := by
  unfold idRatio
  exact ⟨by positivity, div_le_of_le_mul₀ (by positivity) zero_le_one
    (by rw [one_mul]; apply idSum_le)⟩

lemma idRatio_mul (f H : ℤ[X]) (n : ℕ) :
    idRatio f H n * σ 0 (polyVal f n) = ‖idSum (polyVal f n) (H.eval (n:ℤ))‖ := by
  by_cases h : (σ 0 (polyVal f n) : ℝ) = 0
  · rw [h,mul_zero]
    exact le_antisymm (norm_nonneg _) ((idSum_le ..).trans_eq h)
  exact div_mul_cancel₀ _ h

private lemma idRatio_hits (hf : f.natDegree ≠ 0) (hc : Confined f H R) (hd : 0 < d)
    (S : Finset ℕ) (hs : ∀ p ∈ S, SimpleAt (R * (f.resultant f.derivative).natAbs) d p)
    (hN : d * (∏ p ∈ S, p) ≤ N) :
    ∑ n ∈ hits f (fun _ => N) N d, idRatio f H n ≤
    2 * N * rootWt f d * (3/4) ^ #S := by
  refine le_trans ?_ (lift_bound hf hc hd S hs hN)
  refine sum_le_sum fun n hn => ?_
  have hm := (mem_filter.mp hn).2.1
  have h₁ := ((mem_divisors_polyVal ..).mp hm).1
  have he : (polyVal f n:ℤ) = f.eval ↑n := by
    rw [polyVal,Nat.floor_int,Int.toNat_of_nonneg (by omega)]
  rw [← he]
  apply div_le_of_le_mul₀ (by positivity) (prod_nonneg fun _ _ => (liftWeight_mem ..).1)
  rw [mul_comm]
  exact idSum_bound S (fun p hp => ⟨(hs p hp).1,
    (hs p hp).2.1.trans (Nat.dvd_of_mem_divisors hm)⟩) _

lemma weighted_hits_swap (f : ℤ[X]) (N : ℕ) (g W : ℕ → ℝ) :
    (∑ n ∈ Iic N, g n * ∑ d ∈ (polyVal f n).divisors with d ≤ N, W d) =
      ∑ d ∈ Icc 1 N, W d * ∑ n ∈ hits f (fun _ => N) N d, g n := by
  unfold hits
  simp_rw [mul_sum, sum_filter (s := Iic N)]
  rw [sum_comm (s := Icc 1 N)]
  refine sum_congr rfl fun n _ => ?_
  rw [← sum_filter]
  apply sum_congr _ fun d _ => mul_comm _ _
  ext d
  simp only [mem_filter,mem_Icc]
  exact ⟨fun h => ⟨⟨Nat.pos_of_mem_divisors h.1,h.2⟩,h⟩,And.right⟩

/-- Combining a conditional mean bound at good moduli with a small exceptional
set in the weighted root measure. -/
lemma weighted_hits_bound (f : ℤ[X]) (N : ℕ) (g W : ℕ → ℝ) (hW : ∀ d, 0 ≤ W d)
    (P : ℕ → Prop) {a : ℝ} (ha : 0 ≤ a)
    (h₁ : ∀ d ∈ Icc 1 N, ∑ n ∈ hits f (fun _ => N) N d, g n ≤ 2 * N * rootWt f d)
    (h₂ : ∀ d ∈ Icc 1 N, ¬ P d → ∑ n ∈ hits f (fun _ => N) N d, g n ≤ 2 * N * rootWt f d * a) :
    (∑ n ∈ Iic N, g n * ∑ d ∈ (polyVal f n).divisors with d ≤ N, W d) ≤
      2 * N * (a * ∑ d ∈ Icc 1 N, W d * rootWt f d + ∑ d ∈ withProp N P, W d * rootWt f d) := by
  rw [weighted_hits_swap,withProp,sum_filter,mul_sum (s := Icc 1 N),← sum_add_distrib,mul_sum]
  refine sum_le_sum fun d hd => ?_
  have h₀ := rootWt_nonneg f d
  have hw := hW d
  split_ifs with hp
  · refine (mul_le_mul_of_nonneg_left (h₁ d hd) hw).trans ?_
    rw [mul_add]
    exact le_add_of_nonneg_of_le (by positivity) (le_of_eq (by ring))
  · exact (mul_le_mul_of_nonneg_left (h₂ d hd hp) hw).trans_eq (by ring)

private lemma idRatio_bound (hd : f.natDegree ≠ 0) (hc : Confined f H R) (J k : ℕ) :
    (∑ n ∈ Iic N, idRatio f H n *
      ∑ d ∈ (polyVal f n).divisors with d ≤ N, divWeight k N d) ≤
    2 * N * ((3/4)^J * ∑ d ∈ Icc 1 N, divWeight k N d * rootWt f d +
      ∑ d ∈ withProp N (fun d => ¬ HasSimpleSet (R * (f.resultant f.derivative).natAbs) J N d),
        divWeight k N d * rootWt f d) := by
  refine weighted_hits_bound f N _ _ (divWeight_nonneg k N) _ (by positivity) ?_ ?_
  · intro d hd'
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hd'
    simpa using idRatio_hits hd hc h₁ ∅ (by simp) (N := N) (by simpa using h₂)
  · intro d hd' h
    obtain ⟨S,hS,hs,hN⟩ := not_not.mp h
    rw [← hS]
    exact idRatio_hits hd hc (mem_Icc.mp hd').1 S hs hN

/-- Uniform cancellation of additive Fourier modes of the idempotents modulo
`f(n)` when common prime factors of `f(n)` and the frequency `H(n)` divide
some positive integer of at most polynomial size in `N`. -/
theorem idSum_cancellation (hd : f.natDegree ≠ 0) (hi : Irreducible f)
    (hpos : ∀ᶠ n in atTop, 1 ≤ f.eval n) (C : ℕ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (H : ℤ[X]) (R : ℕ), 0 < R → R ≤ N^C → Confined f H R →
    (∑ n ∈ Iic N, ‖idSum (polyVal f n) (H.eval (n:ℤ))‖) ≤ ε * scale N := by
  let k := f.natDegree + 1
  let L := (f.resultant f.derivative).natAbs
  have hL : 0 < L := Int.natAbs_pos.mpr (derivative_resultant_ne_zero f hd hi)
  obtain ⟨B,hB,hmaj⟩ := divisor_majorant k
  obtain ⟨D,hD,hweight⟩ := divWeight_mean f hd hi k
  obtain ⟨c,hc,hm⟩ := rho_mean f hd hi
  let η := ε / (4 * B)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨δ,hδ,htransfer⟩ := weight_transfer hd hi k hη
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0 : ℝ) ≤ 3/4 by norm_num) (by norm_num)).mul_const (D * (c+1))
  rw [zero_mul] at ht
  obtain ⟨J,hJ⟩ := (ht.eventually_lt_const hη).exists
  filter_upwards [simple_set_mass hd hi (C+1) J hδ,htransfer,polyVal_bound_uniform hd hpos,
    (tendsto_logRoots f hm).eventually_lt_const (lt_add_one c),eventually_ge_atTop L,
    eventually_gt_atTop (1:ℕ),log_N_atTop.eventually_gt_atTop 0] with N hs ht hpoly hr hLN hN hlog
  intro H R hR hR' hconf
  have hRL : R * L ≤ N^(C+1) := by rw [pow_succ]; exact Nat.mul_le_mul hR' hLN
  have hexc := ht _ (hs _ (Nat.mul_pos hR hL) hRL)
  have hw : (3/4)^J * (∑ d ∈ Icc 1 N, divWeight k N d * rootWt f d) ≤ η * log N := by
    calc
      _ ≤ (3/4)^J * (D * logRoots f N) :=
        mul_le_mul_of_nonneg_left (hweight N hN) (by positivity)
      _ ≤ (3/4)^J * (D * ((c+1) * log N)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((div_lt_iff₀ hlog).mp hr).le hD)
          (by positivity)
      _ ≤ _ := by rw [← mul_assoc D,← mul_assoc]; exact mul_le_mul_of_nonneg_right hJ.le hlog.le
  calc
    _ ≤ B * (∑ n ∈ Iic N, idRatio f H n *
        ∑ d ∈ (polyVal f n).divisors with d ≤ N, divWeight k N d) := by
      rw [mul_sum]
      refine sum_le_sum fun n hn => ?_
      rw [← idRatio_mul, mul_left_comm B]
      exact mul_le_mul_of_nonneg_left (hmaj _ N hN (hpoly n (mem_Iic.mp hn))) (idRatio_mem ..).1
    _ ≤ B * (2 * N * (η * log N + η * log N)) :=
      mul_le_mul_of_nonneg_left ((idRatio_bound hd hconf J k).trans
        (mul_le_mul_of_nonneg_left (add_le_add hw hexc) (by positivity))) hB.le
    _ = _ := by unfold η scale; field_simp; ring

/-- Every fixed polynomial frequency relatively prime to `f` over the rationals
has negligible mean Fourier coefficient. -/
theorem idSum_tendsto (hd : f.natDegree ≠ 0) (hi : Irreducible f)
    (hpos : ∀ᶠ n in atTop, 1 ≤ f.eval n) (hH : f.resultant H ≠ 0) :
    Tendsto (fun N => (∑ n ∈ Iic N, ‖idSum (polyVal f n) (H.eval (n:ℤ))‖) / scale N)
      atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let R := (f.resultant H).natAbs
  filter_upwards [idSum_cancellation hd hi hpos 1 (half_pos hε),eventually_ge_atTop R,
    scale_atTop.eventually_gt_atTop 0] with N h hN hS
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  refine lt_of_le_of_lt ((div_le_iff₀ hS).mpr ?_) (half_lt_self hε)
  exact h H R (Int.natAbs_pos.mpr hH) (by simpa using hN) (confined_resultant hd H)

end Erdos975
