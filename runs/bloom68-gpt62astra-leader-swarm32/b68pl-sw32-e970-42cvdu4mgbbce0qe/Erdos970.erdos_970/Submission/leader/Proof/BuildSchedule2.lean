import Submission.Proof.Schedule2
import Submission.Proof.SpecFiscal2

/-!
# A natural divisor-hyperbola schedule

For `L = log x = v^100` we use the square of the ceiling of a polynomial in `L`
as the divisor cutoff, and the ceiling of `exp (v^5)` as the short-arm cutoff.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.Shelf2
open Filter Finset Real

private theorem absorb_power {u c : ℝ} {i j : ℕ} (hu : 1 ≤ u) (hc : c ≤ u) (hij : i < j) :
    c * u^i ≤ u^j := by
  calc c * u^i ≤ u * u^i := mul_le_mul_of_nonneg_right hc (pow_nonneg (by linarith) _)
       _ = u^(i+1) := by rw [pow_succ, mul_comm]
       _ ≤ u^j := pow_le_pow_right₀ hu hij

private theorem log_two_bound : log 2 ≤ 1 := by
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

private theorem log_natCeil_bound {u : ℝ} (hu : 1 ≤ u) :
    log (⌈u⌉₊ : ℝ) ≤ 1 + log u := by
  have hup : 0 < u := by linarith
  have hc : (⌈u⌉₊ : ℝ) ≤ 2*u := by linarith only [Nat.ceil_lt_add_one hup.le, hu]
  have h := log_le_log (hup.trans_le (Nat.le_ceil u)) hc
  rw [log_mul (by norm_num) hup.ne'] at h
  linarith only [h, log_two_bound]

private theorem price_pow100 (x : ℕ) : (log x ^ (0.01:ℝ)) ^ (100:ℕ) = log x := by
  rw [← rpow_natCast, ← rpow_mul (log_natCast_nonneg x)]
  norm_num

private noncomputable def divisorCut (L : ℝ) (E : ℕ) : ℕ := ⌈L^E⌉₊ ^ 2
private noncomputable def timeCut (v : ℝ) : ℕ := ⌈exp (v^5)⌉₊

private theorem divisorCut_log {L v : ℝ} {E : ℕ} (hv : 4 ≤ v) (hL : L = v^100)
    (hE : 200*(E:ℝ) + 3 ≤ v) : 1 + log (divisorCut L E : ℝ) ≤ v^4 := by
  subst L
  have hv1 : 1 ≤ v := by linarith
  have hv0 : 0 ≤ v := by linarith
  have h := log_natCeil_bound (one_le_pow₀ (one_le_pow₀ hv1 (n := 100)) (n := E))
  rw [log_pow, log_pow] at h
  simp only [divisorCut, Nat.cast_pow, log_pow, Nat.cast_ofNat] at h ⊢
  have h₁ := mul_le_mul_of_nonneg_left (log_le_self hv0) (by positivity : 0 ≤ 200*(E:ℝ))
  have h₂ := mul_le_mul_of_nonneg_right hE hv0
  nlinarith only [h, h₁, h₂, hv, pow_le_pow_right₀ hv1 (by decide : 2 ≤ 4)]

private theorem timeCut_log {v : ℝ} (hv : 4 ≤ v) : 1 + log (timeCut v : ℝ) ≤ v^6 := by
  have hv1 : 1 ≤ v := by linarith
  have hv0 : 0 ≤ v := by linarith
  have h := log_natCeil_bound (one_le_exp_iff.2 (pow_nonneg hv0 5))
  rw [log_exp] at h
  change 1 + log (⌈exp (v^5)⌉₊ : ℝ) ≤ v^6
  linarith only [h, absorb_power hv1 (by linarith : 2 ≤ v) (by decide : 5 < 6),
    le_self_pow₀ hv1 (by decide : 5 ≠ 0), hv]

private theorem timeCut_long {v : ℝ} (hv : 4 ≤ v) : 4 * exp (v^4) ≤ (timeCut v : ℝ) := by
  have hv1 : 1 ≤ v := by linarith
  have h : v^4 + 3 ≤ v^5 := by
    linarith only [absorb_power hv1 (by linarith : 2 ≤ v) (by decide : 4 < 5),
      le_self_pow₀ hv1 (by decide : 4 ≠ 0), hv]
  calc 4 * exp (v^4) ≤ exp 3 * exp (v^4) := by
         apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
         linarith only [add_one_le_exp 3]
       _ = exp (v^4 + 3) := by rw [exp_add, mul_comm]
       _ ≤ exp (v^5) := exp_le_exp.2 h
       _ ≤ _ := Nat.le_ceil _

/-- The product of the two cutoff sizes and the inverse relative length of a cell
is still small enough to leave twice the required power of `x`. -/
private theorem length_budget {X D T v : ℝ} {F : ℕ} (hX : 0 < X) (hD : 0 < D) (hT : 0 < T)
    (hv : 100 ≤ v) (hF : 100*(F:ℝ) ≤ v) (hL : log X = v^100)
    (hd : 1 + log D ≤ v^4) (ht : 1 + log T ≤ v^6) :
    2 * X^(0.85:ℝ) * (D*T) * (log X)^F ≤ X := by
  have hv1 : 1 ≤ v := by linarith
  have hv0 : 0 ≤ v := by linarith
  have hlog : 0 < log X := hL ▸ pow_pos (by linarith) _
  have hsmall : (F:ℝ) * (100*log v) ≤ v^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left (log_le_self hv0) (by positivity : 0 ≤ 100*(F:ℝ)),
      mul_le_mul_of_nonneg_right hF hv0]
  apply (log_le_log_iff (by positivity) hX).1
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by norm_num) (by positivity), log_mul hD.ne' hT.ne', log_rpow hX,
    log_pow, hL, log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [log_two_bound, hsmall, hd, ht, pow_le_pow_right₀ hv1 (by decide : 2 ≤ 6),
    pow_le_pow_right₀ hv1 (by decide : 4 ≤ 6), absorb_power hv1 hv (by decide : 6 < 100),
    one_le_pow₀ hv1 (n := 6)]

/-- The square cutoff lets the divisor-tail cost be paid directly in powers of `L`. -/
private theorem tail_budget {X Y L R Q v : ℝ} {F K : ℕ}
    (hX : 0 ≤ X) (hy : Y ≤ 2*X) (hlog₀ : 0 ≤ 1 + log Y)
    (hlog : 1 + log Y ≤ 3*L) (hL : 12 ≤ L) (hR : L^(F+K+8) ≤ R)
    (hv : 0 < v) (hv30 : v^30 ≤ L) (hQ : 0 < Q) (hq : Q ≤ L^K)
    (hcell : X/L^F ≤ Y-X) : (2*Y/R)*(1+log Y) ≤ (Y-X)/(Q*v^30) := by
  have hL1 : 1 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  have hRp : 0 < R := (pow_pos hLp _).trans_le hR
  have hh : 2*Y*(1+log Y)*(Q*v^30)*L^F ≤ X*R := by
    calc 2*Y*(1+log Y)*(Q*v^30)*L^F ≤ 2*(2*X)*(3*L)*(L^K*L)*L^F := by gcongr
         _ = X*(12*L^(F+K+2)) := by rw [pow_add, pow_add]; ring
         _ ≤ X*R := mul_le_mul_of_nonneg_left
           ((absorb_power hL1 hL (by omega : F+K+2 < F+K+8)).trans hR) hX
  apply (le_div_iff₀ (by positivity)).2
  apply le_trans _ hcell
  apply (le_div_iff₀ (pow_pos hLp _)).2
  calc 2*Y/R*(1+log Y)*(Q*v^30)*L^F = (2*Y*(1+log Y)*(Q*v^30)*L^F)/R := by ring
       _ ≤ X := (div_le_iff₀ hRp).2 hh

/- Combining the two natural divisions first costs less than one, not two,
when compared with the corresponding real quotient. -/
private theorem real_div_lt_natDiv_succ (a : ℕ) {m : ℕ} (hm : 0 < m) :
    (a:ℝ)/m < ((a/m : ℕ):ℝ) + 1 := by
  apply (div_lt_iff₀ (Nat.cast_pos.2 hm)).2
  rw [mul_comm]
  exact_mod_cast Nat.lt_mul_div_succ a hm

private theorem long_arm {x y d b T N : ℕ} {v : ℝ} (hy : y ≤ 2*x)
    (hd : 0 < d) (hb : 0 < b) (hbB : b ≤ (y/d)/(T+1))
    (hT : 4*exp (v^4) ≤ (T:ℝ)) (hv : 4 ≤ v) (hN : (N:ℝ) ≤ v) :
    N ≤ (x/d)/b ∧ v^4 ≤ log ((x/d)/b : ℕ) := by
  have hb' : b*(T+1) ≤ y/d := Nat.mul_le_of_le_div _ _ _ hbB
  have hb'' : (b*(T+1))*d ≤ 2*x := (Nat.mul_le_of_le_div _ _ _ hb').trans hy
  have hcross : (T+1)*(d*b) ≤ 2*x := by
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hb''
  have hr : ((T:ℝ)+1)*((d*b : ℕ):ℝ) ≤ 2*(x:ℝ) := by exact_mod_cast hcross
  have hdb := Nat.mul_pos hd hb
  have hquot : (T:ℝ)+1 ≤ 2*((x:ℝ)/(d*b : ℕ)) := by
    rw [← mul_div_assoc, le_div_iff₀ (Nat.cast_pos.2 hdb)]; exact hr
  have hf := real_div_lt_natDiv_succ x hdb
  have he : 1 ≤ exp (v^4) := one_le_exp_iff.2 (by positivity)
  have hz : exp (v^4) ≤ ((x/(d*b) : ℕ):ℝ) := by linarith only [hf, hquot, hT, he]
  rw [Nat.div_div_eq_div_mul]
  refine ⟨(Nat.cast_le (α := ℝ)).1 ?_, (le_log_iff_exp_le ((exp_pos _).trans_le hz)).2 hz⟩
  calc (N:ℝ) ≤ v := hN
       _ ≤ v^4 := le_self_pow₀ (by linarith) (by decide)
       _ ≤ exp (v^4) := by linarith only [add_one_le_exp (v^4)]
       _ ≤ _ := hz

private theorem short_arm {x y d t : ℕ} (hx : 1 ≤ x) (hd : 0 < d) (ht : 0 < t)
    (hlen : 2*(x:ℝ)^(0.85:ℝ) ≤ ((y:ℝ)-x)/((d:ℝ)*t)) :
    (x:ℝ)^(0.85:ℝ) ≤ (((y/d)/t : ℕ):ℝ) - (((x/d)/t : ℕ):ℝ) ∧
    (((y/d)/t : ℕ):ℝ) - (((x/d)/t : ℕ):ℝ) ≤ 2*((y:ℝ)-x)/((d:ℝ)*t) := by
  have hm := Nat.mul_pos hd ht
  have hxlo := real_div_lt_natDiv_succ x hm
  have hylo := real_div_lt_natDiv_succ y hm
  have hxhi := Nat.cast_div_le (α := ℝ) (m := x) (n := d*t)
  have hyhi := Nat.cast_div_le (α := ℝ) (m := y) (n := d*t)
  simp only [Nat.cast_mul] at hxlo hylo hxhi hyhi
  have hA : 1 ≤ (x:ℝ)^(0.85:ℝ) := one_le_rpow (by exact_mod_cast hx) (by norm_num)
  rw [sub_div] at hlen
  simp only [Nat.div_div_eq_div_mul]
  rw [mul_div_assoc, sub_div]
  constructor <;> linarith only [hlen, hxlo, hylo, hxhi, hyhi, hA]

/-- The hyperbola schedule exists uniformly for every permitted dyadic cell and modulus,
once `x` is large with respect to the fixed fiscal powers and the starting threshold. -/
theorem pack_eventually (F K N : ℕ) : ∀ᶠ x : ℕ in Filter.atTop, ∀ y q : ℕ,
    x ≤ y → y ≤ 2*x → 0 < q → (q:ℝ) ≤ (Real.log x)^K →
    (x:ℝ)/(Real.log x)^F ≤ (y:ℝ)-x →
    Nonempty (Pack x y q N ((Real.log x)^(0.01:ℝ))) := by
  let v (x : ℕ) : ℝ := log x ^ (0.01:ℝ)
  have htop : Tendsto v atTop atTop := (tendsto_rpow_atTop (by norm_num : 0 < (0.01:ℝ))).comp
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [htop.eventually_ge_atTop 100, htop.eventually_ge_atTop (200*((F+K+8:ℕ):ℝ)+3),
    htop.eventually_ge_atTop (100*(F:ℝ)), htop.eventually_ge_atTop (N:ℝ), eventually_ge_atTop 1]
    with x hv hE hF hN hx
  intro y q hxy hy hq hqL hcell
  let L := log (x:ℝ)
  let D := divisorCut L (F+K+8)
  let T := timeCut (v x)
  let B (d : ℕ) := (y/d)/(T+1)
  change Nonempty (Pack x y q N (v x))
  have hv4 : 4 ≤ v x := by linarith only [hv]
  have hv1 : 1 ≤ v x := by linarith only [hv]
  have hL : L = (v x)^100 := (price_pow100 x).symm
  have hL12 : 12 ≤ L := by rw [hL]; linarith only [hv, le_self_pow₀ hv1 (by decide : 100 ≠ 0)]
  have hLp : 0 < L := by linarith only [hL12]
  have hDp : 0 < D := Nat.pow_pos (Nat.ceil_pos.2 (pow_pos hLp _))
  have hTp : 0 < T := Nat.ceil_pos.2 (exp_pos _)
  have hLD : 1 + log (D:ℝ) ≤ (v x)^4 := divisorCut_log hv4 hL hE
  have hLT : 1 + log (T:ℝ) ≤ (v x)^6 := timeCut_log hv4
  have hxpos : 0 < (x:ℝ) := Nat.cast_pos.2 (show 0 < x from hx)
  have hypos : 0 < (y:ℝ) := Nat.cast_pos.2 (show 0 < y from hx.trans hxy)
  have hyr : (y:ℝ) ≤ 2*(x:ℝ) := by exact_mod_cast hy
  have hlogY : log y ≤ 1 + L := by
    have h := log_le_log hypos hyr
    rw [log_mul (by norm_num) hxpos.ne'] at h
    linarith only [h, log_two_bound]
  refine ⟨⟨D, T, B, hDp, hTp, hLD, hLT, ?_, ?_, ?_, ?_, ?_⟩⟩
  · apply tail_budget (F := F) (K := K) (L := L) hxpos.le hyr
      (by linarith only [log_natCast_nonneg y]) (by linarith only [hlogY, hL12]) hL12
      _ (by linarith only [hv]) _ (Nat.cast_pos.2 hq) hqL hcell
    · change L^(F+K+8) ≤ sqrt ((⌈L^(F+K+8)⌉₊^2 : ℕ):ℝ)
      rw [Nat.cast_pow, sqrt_sq (by positivity)]; exact Nat.le_ceil _
    · rw [hL]; exact pow_le_pow_right₀ hv1 (by decide)
  · intro d _
    have hB : log (B d) ≤ log y := by
      by_cases h : B d = 0
      · simpa [h] using log_natCast_nonneg y
      · exact log_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero h))
          (Nat.cast_le.2 ((Nat.div_le_self _ _).trans (Nat.div_le_self _ _)))
    rw [← hL]; linarith only [hlogY, hL12, hB]
  · intro d _
    simpa only [B, Nat.mul_comm (T+1)] using Nat.lt_mul_div_succ (y/d) (Nat.succ_pos T)
  · intro d hd b hb
    exact long_arm hy (mem_Ioc.1 hd).1 (mem_Ioc.1 hb).1 (mem_Ioc.1 hb).2 (timeCut_long hv4) hv4 hN
  · intro d hd t ht
    obtain ⟨hd0, hdD⟩ := mem_Ioc.1 hd
    obtain ⟨ht0, htT⟩ := mem_Ioc.1 ht
    have hbudget := length_budget hxpos (Nat.cast_pos.2 hDp) (Nat.cast_pos.2 hTp) hv hF hL hLD hLT
    have hgap : 2*(x:ℝ)^(0.85:ℝ)*((D:ℝ)*T) ≤ (y:ℝ)-x :=
      ((le_div_iff₀ (pow_pos hLp _)).2 hbudget).trans hcell
    have hdt : (d:ℝ)*t ≤ (D:ℝ)*T := by exact_mod_cast Nat.mul_le_mul hdD htT
    apply short_arm hx hd0 ht0
    exact (le_div_iff₀ (by positivity)).2 ((mul_le_mul_of_nonneg_left hdt (by positivity)).trans hgap)

end Erdos970.Shelf2
