import Submission.Proof66.Work66.Radix

/-! A dyadic shell bound for late-cell conditional means. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
open Finset
namespace E66.Far

private theorem one_bucket_le (A : Finset ℕ) (w : ℕ → ℝ) {U V M D d X P : ℝ}
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hM : 0 < M) (hd : 0 < d) (hD : d ≤ D)
    (hX : 0 < X) (hMX : M ≤ 2*X) (hP : P ≤ Real.sqrt (M/D))
    (hA : (A.card:ℝ) ≤ U*Real.sqrt (X/M+1))
    (hw : ∀ a ∈ A, w a ≤ Real.sqrt (V/X) * P) :
    ∑ a ∈ A, w a ≤ U * Real.sqrt (3*V) / Real.sqrt d := by
  have hD' := lt_of_lt_of_le hd hD
  have h' : (X/M+1) * (V/X*(M/D)) = ((X+M)/X) * (V/D) := by
    field_simp
  calc
    _ ≤ (A.card:ℝ) * (Real.sqrt (V/X) * Real.sqrt (M/D)) := by
      simpa [nsmul_eq_mul] using sum_le_card_nsmul A w (Real.sqrt (V/X)*Real.sqrt (M/D))
        (fun a ha => (hw a ha).trans (mul_le_mul_of_nonneg_left hP (Real.sqrt_nonneg _)))
    _ ≤ (U*Real.sqrt (X/M+1)) * (Real.sqrt (V/X)*Real.sqrt (M/D)) := by gcongr
    _ = U * Real.sqrt ((X/M+1)*(V/X*(M/D))) := by
      rw [Real.sqrt_mul (by positivity : 0≤X/M+1), Real.sqrt_mul (by positivity : 0≤V/X)]; ring
    _ ≤ U * Real.sqrt (3 * (V/d)) := by
      rw [h']
      apply mul_le_mul_of_nonneg_left _ hU; apply Real.sqrt_le_sqrt
      refine mul_le_mul ((div_le_iff₀ hX).mpr (by linarith))
        (div_le_div_of_nonneg_left hV hd hD) (by positivity) (by positivity)
    _ = _ := by rw [←mul_div_assoc, Real.sqrt_div' _ hd.le, mul_div_assoc]

/-- Fixed early-stage weighted sum. `U` bounds the geometric constants, and
`M`, `D`, `P` are its cell modulus, pinned prefix modulus and inverse density. -/
theorem weighted_sum (A : Finset ℕ) (M P D n : ℕ) (U V : ℝ) (f : ℕ → ℝ)
    (hM : 0 < M) (hD : 0 < D) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hA : ∀ a ∈ A, 0 < a ∧ a ≤ n ∧ M ≤ a) (hP : (P:ℝ) ≤ Real.sqrt ((M:ℝ)/D))
    (hsize : ∀ k, ((A.filter (fun a => 2^k ≤ a ∧ a < 2^(k+1))).card:ℝ) ≤
        U * Real.sqrt (1+(2:ℝ)^k/M))
    (hθ : ∀ k a, a ∈ A → 2^k ≤ a → a < 2^(k+1) → f a ≤ (P:ℝ)*Real.sqrt (V/(2:ℝ)^k)) :
    ∑ a ∈ A, f a ≤ (((Nat.log 2 n:ℕ):ℝ)+1)*U*Real.sqrt (3*V)/Real.sqrt D := by
  have hm (a) (ha : a ∈ A) : Nat.log 2 a ∈ range (Nat.log 2 n+1) :=
    mem_range.mpr <| Nat.lt_succ_of_le (Nat.log_monotone (b:=2) (hA a ha).2.1)
  rw [←sum_fiberwise_of_maps_to hm f]
  refine (sum_le_card_nsmul _ _ (U*Real.sqrt (3*V)/Real.sqrt D) ?_).trans_eq ?_
  · intro k _
    let T := A.filter (fun a => 2^k ≤ a ∧ a < 2^(k+1))
    have hf : A.filter (fun x => Nat.log 2 x=k) = T := by
      ext a; simp only [T,mem_filter]; apply and_congr_right; intro ha
      constructor
      · rintro rfl; exact ⟨Nat.pow_log_le_self 2 (hA a ha).1.ne',Nat.lt_pow_succ_log_self (by decide) _⟩
      · exact fun ⟨hl,hu⟩ => Nat.log_eq_of_pow_le_of_lt_pow hl hu
    rw [hf]
    obtain he | ⟨a,ha⟩ := T.eq_empty_or_nonempty
    · rw [he,sum_empty]; positivity
    obtain ⟨ha,_,hu⟩ := mem_filter.mp ha
    have hMX : M ≤ 2*2^k := by simpa [pow_succ,mul_comm] using ((hA a ha).2.2.trans_lt hu).le
    apply one_bucket_le (X:=(2:ℝ)^k) _ _ hU hV (by exact_mod_cast hM)
      (by exact_mod_cast hD) le_rfl (by positivity) (by exact_mod_cast hMX) hP (by simpa [T,add_comm] using hsize k)
    intro a ha; obtain ⟨ha,hl,hu⟩ := mem_filter.mp ha
    simpa [mul_comm] using hθ k a ha hl hu
  · simp [nsmul_eq_mul]; ring

lemma point_weight_le {k a : ℕ} {r P V : ℝ} (hP : 0 ≤ P) (hV : 0 ≤ V)
    (hx : 2^k ≤ a) (hr : r ≤ P * (Real.sqrt V / Real.sqrt ((a:ℝ)+1))) :
    r ≤ P*Real.sqrt (V/(2:ℝ)^k) := by
  apply hr.trans; apply mul_le_mul_of_nonneg_left _ hP; rw [Real.sqrt_div hV]
  apply div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) (Real.sqrt_le_sqrt ?_)
  have h : (2:ℝ)^k ≤ a := by exact_mod_cast hx
  linarith

theorem sqrt_den_exp {u d X : ℝ} (hd : Real.exp X ≤ d) (hu : u ≤ Real.exp (X/4)) :
    u/Real.sqrt d ≤ Real.exp (-(X/4)) := by
  have h : Real.exp (X/2) ≤ Real.sqrt d := (Real.le_sqrt (Real.exp_nonneg _)
      ((Real.exp_pos _).le.trans hd)).mpr <| by
    rw [sq,←Real.exp_add]; convert hd using 2; ring
  refine (div_le_iff₀ (lt_of_lt_of_le (Real.exp_pos _) h)).mpr <| hu.trans ?_
  calc _ = Real.exp (-(X/4)) * Real.exp (X/2) := by rw [←Real.exp_add]; congr 1; ring
       _ ≤ _ := mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)

/-- Explicit domination of the natural logarithm prefactors. -/
theorem weighted_exp_cap (n D : ℕ) {U V X : ℝ} (hu : 0<U) (hv : 0<V)
    (hd : Real.exp X ≤ D)
    (h : Real.log (2*Real.log n+1) + Real.log U + Real.log (3*V)/2 ≤ X/4) :
    (((Nat.log 2 n:ℕ):ℝ)+1)*U*Real.sqrt (3*V)/Real.sqrt D ≤ Real.exp (-(X/4)) := by
  apply sqrt_den_exp hd
  have h0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 := Real.natLog_le_logb n 2
  simp only [Real.logb,Nat.cast_ofNat] at h1
  have h' : ((Nat.log 2 n:ℕ):ℝ) ≤ 2*Real.log n := h1.trans <| (div_le_iff₀ h0).mpr <| by
    nlinarith [mul_nonneg (Real.log_natCast_nonneg n) (show 0≤2*Real.log 2-1 by linarith [Real.log_two_gt_d9])]
  calc _ ≤ (2*Real.log n+1)*U*Real.sqrt (3*V) := by gcongr
       _ = Real.exp (Real.log (2*Real.log n+1)+Real.log U+Real.log (3*V)/2) := by
         have h2 : 0<2*Real.log n+1 := by linarith [Real.log_natCast_nonneg n]
         rw [←Real.log_sqrt (by positivity), ←Real.log_mul h2.ne' hu.ne',
           ←Real.log_mul (mul_pos h2 hu).ne' (by positivity),Real.exp_log (by positivity)]
       _ ≤ _ := Real.exp_le_exp.mpr h

end E66.Far
namespace E66.Layout
theorem P_sq_mul_D_le (L : Layout) (i : ℕ) : L.D i * (L.P i)^2 ≤ L.M i := by
  rw [← L.M_mul_span (L.bot_le i)]
  apply Nat.mul_le_mul_left
  change (∏ s ∈ Ico (L.bot i) i, (L.slot s).p)^2 ≤ ∏ s ∈ Ico (L.bot i) i, (L.slot s).size
  rw [← prod_pow]
  refine prod_le_prod' (fun s hs => ?_)
  have hp := (L.slot s).hp
  have hS := (L.slot s).hS
  calc _ = ((L.slot s).p*1)*((L.slot s).p*1) := by ring
       _ ≤ ((L.slot s).p*(L.slot s).S)*((L.slot s).p*(L.slot s).S) := by gcongr
       _ = _ := by unfold Slot.size; ring

theorem P_le_sqrt_ratio (L : Layout) (i : ℕ) :
    (L.P i:ℝ) ≤ Real.sqrt ((L.M i:ℝ) / L.D i) := by
  have hd : (0:ℝ) < L.D i := by exact_mod_cast L.M_pos (L.bot i)
  have hm : (0:ℝ) ≤ L.M i := by positivity
  rw [Real.le_sqrt (by positivity) (div_nonneg hm hd.le), le_div_iff₀ hd, mul_comm]
  exact_mod_cast L.P_sq_mul_D_le i

end E66.Layout
