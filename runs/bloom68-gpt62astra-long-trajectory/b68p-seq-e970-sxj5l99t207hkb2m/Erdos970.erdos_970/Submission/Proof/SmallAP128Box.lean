import Submission.Proof.SmallAP128Landau

/-! The three truncations in the fourfold real-axis hyperbola. The other
coordinates are estimated in absolute value only AFTER opening the long
coordinate into one periodic sum, for each fixed assignment of the others. -/
namespace Erdos970.Research.SmallAP128
open Real Finset DirichletCharacter ArithmeticFunction
open scoped Classical
noncomputable section

def cutAF (M : ℕ) (a : ArithmeticFunction ℂ) : ArithmeticFunction ℂ := ⟨fun n => if n ≤ M then a n else 0,by simp⟩
def afPrefix (a : ArithmeticFunction ℂ) (X : ℕ) := ∑ i∈Ioc 0 X,a i
def normPrefix (a : ArithmeticFunction ℂ) (X : ℕ) := ∑ i∈Ioc 0 X,‖a i‖

theorem normPrefix_mul (f g : ArithmeticFunction ℂ) (X : ℕ) : normPrefix (f*g) X  ≤  normPrefix f X*normPrefix g X := by
  let F : ArithmeticFunction ℝ := ⟨fun i => ‖f i‖,by simp⟩; let G : ArithmeticFunction ℝ := ⟨fun i => ‖g i‖,by simp⟩
  calc _  ≤  ∑ i∈Ioc 0 X,(F*G) i := sum_le_sum fun i _ => by simp only [ArithmeticFunction.mul_apply]; exact norm_sum_le_of_le _ (fun _ _ => (norm_mul ..).le)
       _  ≤  _ := by
        rw [sum_Ioc_mul_eq_sum_sum,normPrefix, normPrefix, sum_mul]; apply sum_le_sum; intro i _; dsimp only [F,G,coe_mk]; apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right (Nat.div_le_self ..)) (fun j _ _ => norm_nonneg _)

theorem normPrefix_cut (f : ArithmeticFunction ℂ) (M X : ℕ) : normPrefix (cutAF M f) X  ≤  normPrefix f X :=
  sum_le_sum fun i _ => by dsimp [cutAF]; split_ifs <;> simp

def rayAF {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℝ) := weightAF s (charAF χ)
def plainAF (s : ℝ) := weightAF s (zeta : ArithmeticFunction ℂ)

theorem ray_pos_apply {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℝ) {i : ℕ} (ip : 0 < i) : rayAF χ s i=periodTerm χ s i := by simp [rayAF,weightAF,periodTerm,toArithmeticFunction,ip.ne',Complex.real_smul]

theorem normPrefix_ray {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℝ) (X : ℕ) : normPrefix (rayAF χ s) X  ≤  scalarSum s X := sum_le_sum fun _ hi => (ray_pos_apply χ s (mem_Ioc.mp hi).1) ▸ period_norm χ s _

theorem normPrefix_plain (s : ℝ) (X : ℕ) : normPrefix (plainAF s) X=scalarSum s X := by
  refine sum_congr rfl fun i hi => ?_; simp [plainAF,weightAF,(mem_Ioc.mp hi).1.ne',pweight,Real.norm_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _)]

private theorem trimAF {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (nt : χ≠1) {s : ℝ} (sp : 0 < s) (g : ArithmeticFunction ℂ) {X M : ℕ} (mx : M ≤ X) {B : ℝ} (bill : normPrefix g X ≤ B) :
    ‖afPrefix (rayAF χ s*g) X-afPrefix (cutAF M (rayAF χ s)*g) X‖  ≤  B*(((M+1:ℕ):ℝ)^(-s)*(2*q)) := by
  rw [afPrefix,afPrefix,sum_Ioc_mul_eq_sum_sum,sum_Ioc_mul_eq_sum_sum,←sum_Ioc_consecutive (fun i => cutAF M (rayAF χ s) i * ∑ j∈Ioc 0 (X/i),g j) (Nat.zero_le M) mx]
  have e : (∑ i∈Ioc M X,cutAF M (rayAF χ s) i * ∑ j∈Ioc 0 (X/i),g j)=0 := sum_eq_zero fun i hi => by simp [cutAF,not_le.mpr (mem_Ioc.mp hi).1]
  rw [e,add_zero]; apply (le_of_eq ?_).trans (hyper_trim χ nt sp g mx bill); unfold hyper; congr 2
  · exact sum_congr rfl fun i hi => by rw [ray_pos_apply χ s (mem_Ioc.mp hi).1]
  · exact sum_congr rfl fun i hi => by simp [cutAF,(mem_Ioc.mp hi).2,ray_pos_apply χ s (mem_Ioc.mp hi).1]

/-- Bilaterally varying moduli are allowed; the third can be their product. -/
theorem three_trim {q r k X M : ℕ} [NeZero q] [NeZero r] [NeZero k] (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (η : DirichletCharacter ℂ k) (hc : χ≠1) (hp : ψ≠1) (he : η≠1) {s : ℝ} (sp : 0 < s) (mx : M ≤ X) :
    let a := rayAF χ s; let b := rayAF ψ s; let c := rayAF η s; let z := plainAF s; let t := cutAF M
    ‖afPrefix (a*b*c*z) X - afPrefix (t a*t b*t c*z) X‖  ≤  (scalarSum s X)^3*(((M+1:ℕ):ℝ)^(-s)*(2*(q+r+k:ℕ))) := by
  let a := rayAF χ s; let b := rayAF ψ s; let c := rayAF η s; let z := plainAF s; let t := cutAF M; let V := scalarSum s X
  have vp : 0 ≤ V := sum_nonneg fun _ _ => by positivity
  have bill {f g : ArithmeticFunction ℂ} (ub : normPrefix f X ≤ V) (ub' : normPrefix g X ≤ V) : normPrefix (f*g*z) X ≤ V^3 :=
    (normPrefix_mul _ _ _).trans ((mul_le_mul ((normPrefix_mul _ _ _).trans (mul_le_mul ub ub' (sum_nonneg (fun _ _ => norm_nonneg _)) vp)) (normPrefix_plain s X).le (sum_nonneg (fun _ _ => norm_nonneg _)) (mul_nonneg vp vp)).trans_eq (by ring))
  have D₁ := trimAF χ hc sp (b*c*z) mx (bill (normPrefix_ray ψ s X) (normPrefix_ray η s X))
  have D₂ := trimAF ψ hp sp (t a*c*z) mx (bill ((normPrefix_cut a M X).trans (normPrefix_ray χ s X)) (normPrefix_ray η s X))
  have D₃ := trimAF η he sp (t a*t b*z) mx (bill ((normPrefix_cut a M X).trans (normPrefix_ray χ s X)) ((normPrefix_cut b M X).trans (normPrefix_ray ψ s X)))
  change ‖afPrefix (a*(b*c*z)) X - afPrefix (t a*(b*c*z)) X‖ ≤ _ at D₁
  change ‖afPrefix (b*(t a*c*z)) X - afPrefix (t b*(t a*c*z)) X‖ ≤ _ at D₂
  change ‖afPrefix (c*(t a*t b*z)) X - afPrefix (t c*(t a*t b*z)) X‖ ≤ _ at D₃
  dsimp only; change ‖afPrefix (a*b*c*z) X-afPrefix (t a*t b*t c*z) X‖ ≤ _
  rw [show a*b*c*z=a*(b*c*z) by ac_rfl,show t a*t b*t c*z=t c*(t a*t b*z) by ac_rfl]
  have U := norm_sub_le_norm_sub_add_norm_sub (afPrefix (a*(b*c*z)) X) (afPrefix (t a*(b*c*z)) X) (afPrefix (t c*(t a*t b*z)) X)
  have Vv := norm_sub_le_norm_sub_add_norm_sub (afPrefix (t a*(b*c*z)) X) (afPrefix (t b*(t a*c*z)) X) (afPrefix (t c*(t a*t b*z)) X)
  rw [show t a*(b*c*z)=b*(t a*c*z) by ac_rfl] at D₁ U Vv
  rw [show t b*(t a*c*z)=c*(t a*t b*z) by ac_rfl] at D₂ Vv
  change ‖_ - _‖ ≤  V^3*_ at D₁ D₂ D₃; change _  ≤  V^3*_; push_cast at D₁ D₂ D₃ ⊢; linarith only [D₁,D₂,D₃,U,Vv]

end
end Erdos970.Research.SmallAP128
