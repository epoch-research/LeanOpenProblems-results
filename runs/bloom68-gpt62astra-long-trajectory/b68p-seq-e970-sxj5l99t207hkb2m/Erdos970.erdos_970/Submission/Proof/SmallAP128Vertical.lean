import Submission.Proof.SmallAP128Mellin

/-! Complex continuation of the periodic cutoff, with its moving polar term.
The identity principle is applied only after multiplying away the pole. -/
namespace Erdos970.Research.SmallAP128
open Finset Real Filter MeasureTheory Asymptotics DirichletCharacter
open scoped Topology Classical
noncomputable section
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

def polyCut (m : ℕ) (s : ℂ) := ∑ n∈Ioc 0 m,LSeries.term (fun k : ℕ => χ k) s n

def analyticPart (m : ℕ) (s : ℂ) := polyCut χ m s+s*mellTail χ m s

private theorem decompose {s : ℂ} (hs : 1 < s.re) (m : ℕ) : χ.LFunction s = polyCut χ m s+LSeries (afterCut χ m) s := by
  let init := fun n : ℕ => if n ≤ m then χ n else 0
  have spl : (fun n : ℕ => χ n)=init+afterCut χ m := by funext n; dsimp [init,afterCut]; split_ifs <;> simp_all; omega
  have sm : LSeriesSummable init s := LSeriesSummable_of_bounded_of_one_lt_re (m:=1) (fun n _ => by dsimp [init]; split_ifs <;> simp [χ.norm_le_one]) hs
  have st : LSeriesSummable (afterCut χ m) s := LSeriesSummable_of_bounded_of_one_lt_re (m:=1) (fun n _ => by dsimp [afterCut]; split_ifs <;> simp [χ.norm_le_one]) hs
  rw [χ.LFunction_eq_LSeries hs,spl,LSeries_add sm st]; congr 1
  have van (n : ℕ) (hn : n∉Ioc 0 m) : LSeries.term init s n=0 := by
    by_cases z : n=0
    · simp [z]
    · simp [LSeries.term,init,z,show ¬n ≤ m from fun h => hn (mem_Ioc.mpr ⟨Nat.pos_of_ne_zero z,h⟩)]
  rw [LSeries,tsum_eq_sum van]
  exact sum_congr rfl fun n hn => by simp [LSeries.term,init,(mem_Ioc.mp hn).2]

omit [NeZero q] in
private theorem after_integral {s : ℂ} (sp : 1 < s.re) {m : ℕ} (mp : 0 < m) : LSeries (afterCut χ m) s = s*∫ t in Set.Ioi (m:ℝ),walk χ m t*(t:ℂ)^(-s-1) := by
  have bd (n : ℕ) : ‖afterCut χ m n‖ ≤ 1 := by unfold afterCut; split_ifs <;> simp [χ.norm_le_one]
  have ho : (fun n : ℕ => ∑ k∈Icc 1 n,‖afterCut χ m k‖) =O[atTop] fun n : ℕ => (n:ℝ)^ (1:ℝ) := by
    apply isBigO_of_le; intro n
    rw [Real.norm_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _), rpow_one,Real.norm_natCast]
    exact (sum_le_sum (fun k (_ : k∈Icc 1 n) => bd k)).trans_eq (by simp)
  rw [LSeries_eq_mul_integral' (afterCut χ m) zero_le_one sp ho]; congr 1
  let f := fun t : ℝ => walk χ m t*(t:ℂ)^(-s-1)
  change (∫ t in Set.Ioi (1:ℝ),walk χ m t*(t:ℂ)^(-(s+1)))=_
  rw [show -(s+1) = -s-1 by ring]
  change (∫ t in Set.Ioi (1:ℝ),f t)=∫ t in Set.Ioi (m:ℝ),f t
  have eqn : f=(Set.Ioi (m:ℝ)).indicator f := by
    funext t; by_cases h : (m:ℝ)<t
    · simp [h]
    · rw [Set.indicator_of_notMem (show t∉Set.Ioi (m:ℝ) from h)]; dsimp [f,walk]; have le := (Nat.floor_mono (le_of_not_gt h)).trans_eq (Nat.floor_natCast m)
      rw [sum_eq_zero (fun i hi => by simp [afterCut,not_lt.mpr ((mem_Icc.mp hi).2.trans le)]),zero_mul]
  conv_lhs => rw [eqn]
  rw [setIntegral_indicator measurableSet_Ioi,Set.Ioi_inter_Ioi,max_eq_right (Nat.one_le_cast.mpr mp)]

private theorem polar_integral {s : ℂ} (sp : 1 < s.re) {m : ℕ} (mp : 0 < m) :
    LSeries (afterCut χ m) s = s*mellTail χ m s+charMean χ*(m:ℂ)^(1-s)/(s-1) := by
  rw [after_integral χ sp mp,mellTail_integral]; let K := fun t : ℝ => (t:ℂ)^(-s-1)
  let U := Set.Ioi (m:ℝ); let μ := charMean χ
  have sz := Complex.ne_zero_of_re_pos (zero_lt_one.trans sp)
  have s1 : s-1≠0 := sub_ne_zero.mpr (fun h => by simp [h] at sp)
  have mr : (0:ℝ) < m := Nat.cast_pos.mpr mp
  have mc : (m:ℂ)≠0 := Nat.cast_ne_zero.mpr mp.ne'
  have ex : (-s-1).re < -1 := by simp; linarith
  have ey : (-s).re < -1 := by simpa using sp
  have int0 := integrableOn_Ioi_cpow_of_lt ex mr
  have int1 := integrableOn_Ioi_cpow_of_lt ey mr
  have intD : IntegrableOn (fun t : ℝ => K t*defect χ m t) U := by
    have h := (integrableOn_Ioi_rpow_of_lt (by simp at ex; exact ex) mr).const_mul (2*(q:ℝ)+1)
    apply h.mono' _ ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t (ht : (m:ℝ)<t) => ?_))
    · apply AEStronglyMeasurable.mul _ (defect_meas χ m).aestronglyMeasurable; exact int0.aestronglyMeasurable
    · rw [norm_mul,show ‖K t‖=t^(-s.re-1) by simp [K,Complex.norm_cpow_eq_rpow_re_of_pos (mr.trans ht)],mul_comm (2*(q:ℝ)+1)]
      exact mul_le_mul_of_nonneg_left (defect_bound χ m ht.le) (rpow_nonneg (mr.trans ht).le _)
  let V := fun t : ℝ => μ*((t:ℂ)^(-s)-(m:ℂ)*K t)
  have intV : IntegrableOn V U := (int1.sub (int0.const_mul (m:ℂ))).const_mul μ
  have decomp : ∀ t∈U,walk χ m t*K t=K t*defect χ m t+V t := by
    intro t ht; have tc : (t:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (mr.trans ht).ne'
    have e : (t:ℂ)^(-s)=(t:ℂ)*K t := by dsimp [K]; convert Complex.cpow_add (1:ℂ) (-s-1) tc using 1 <;> simp
    dsimp [V,defect,μ]; rw [e]; ring
  change s*(∫ t in U,walk χ m t*K t)=s*(∫ t in U,K t*defect χ m t)+μ*(m:ℂ)^(1-s)/(s-1)
  rw [setIntegral_congr_fun measurableSet_Ioi decomp,integral_add intD intV,mul_add]; congr 1
  dsimp only [V,U,K]; rw [integral_const_mul,integral_sub int1 (int0.const_mul (m:ℂ)),integral_const_mul, integral_Ioi_cpow_of_lt ey mr,integral_Ioi_cpow_of_lt ex mr,sub_add_cancel]
  simp only [Complex.ofReal_natCast]
  rw [show -s+1=1-s by ring,show (m:ℂ)^(1-s)=(m:ℂ)*(m:ℂ)^(-s) by rw [sub_eq_add_neg,Complex.cpow_add _ _ mc,Complex.cpow_one]]
  field_simp [sz,s1,show 1-s≠0 by exact sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp s1))]; ring

/-- Regularization of (s-1)L(s) *even at 1*, using mathlib's principal value
only in its pole-cancelled form. -/
def scaledL := if χ=1 then LFunctionTrivChar₁ q else fun s => (s-1)*χ.LFunction s

private theorem scaled_diff : Differentiable ℂ (scaledL χ) := by
  unfold scaledL; split_ifs with h
  · exact differentiable_LFunctionTrivChar₁ q
  · exact (differentiable_id.sub_const _).mul (differentiable_LFunction h)

private theorem scaled_eq {s : ℂ} (ne : s≠1) : scaledL χ s=(s-1)*χ.LFunction s := by
  by_cases h : χ=1
  · simp [scaledL,h,LFunctionTrivChar₁,ne]
  · simp [scaledL,h]

theorem scaled_continuation {m : ℕ} (mp : 0 < m) {s : ℂ} (sp : 0 < s.re) : scaledL χ s=(s-1)*analyticPart χ m s+charMean χ*(m:ℂ)^(1-s) := by
  let g := fun z : ℂ => (z-1)*analyticPart χ m z+charMean χ*(m:ℂ)^(1-z)
  let U := {z : ℂ | 0 < z.re}; have op : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  apply ((scaled_diff χ).differentiableOn.analyticOnNhd op).eqOn_of_preconnected_of_eventuallyEq (g:=g) _ (convex_halfSpace_re_gt 0).isPreconnected (show (2:ℂ)∈U by norm_num [U]) _ sp
  · refine DifferentiableOn.analyticOnNhd ?_ op
    intro z hz
    
    have pol : DifferentiableAt ℂ (polyCut χ m) z := DifferentiableAt.fun_sum fun n _ => (LSeries.hasDerivAt_term _ n z).differentiableAt
    have tail := mellTail_diff χ mp hz
    have cp : DifferentiableAt ℂ (fun w : ℂ => (m:ℂ)^(1-w)) z := by apply DifferentiableAt.const_cpow (f := fun w : ℂ => 1-w) (by fun_prop); exact Or.inl (Nat.cast_ne_zero.mpr mp.ne')
    exact (((differentiableAt_id.sub_const (1:ℂ)).mul (pol.add (differentiableAt_id.mul tail))).add (cp.const_mul _)).differentiableWithinAt
  · filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show 1 < (2:ℂ).re by norm_num)] with z hz
    have z1 : z≠1 := fun h => by change 1 < z.re at hz; simp [h] at hz
    rw [scaled_eq χ z1,decompose χ hz m,polar_integral χ hz mp]; dsimp [g,analyticPart]; field_simp [sub_ne_zero.mpr z1]; ring

/-- Complex finite-period tail estimate on the full open half-plane. Off the
pole it concerns the continued L itself. For χ≠1 the moving pole is zero. -/
theorem vertical_tail {m : ℕ} (mp : 0 < m) {s : ℂ} (sp : 0 < s.re) (n1 : s≠1) :
    ‖χ.LFunction s-polyCut χ m s-charMean χ*(m:ℂ)^(1-s)/(s-1)‖ ≤ ‖s‖*((2*q+1)*(m:ℝ)^(-s.re)/s.re) := by
  have e := scaled_continuation χ mp sp; rw [scaled_eq χ n1] at e
  have u : χ.LFunction s-polyCut χ m s-charMean χ*(m:ℂ)^(1-s)/(s-1)=s*mellTail χ m s := by field_simp [sub_ne_zero.mpr n1]; dsimp only [analyticPart] at e; linear_combination e
  rw [u,norm_mul]; gcongr; exact mellTail_bound χ mp sp

end
end Erdos970.Research.SmallAP128
