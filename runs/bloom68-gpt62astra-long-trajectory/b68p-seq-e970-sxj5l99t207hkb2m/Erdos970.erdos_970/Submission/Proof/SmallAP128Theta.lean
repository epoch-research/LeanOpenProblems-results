import Submission.Proof.SmallAP128Psi
import Submission.Proof.SmallAP128Global
import Submission.Proof.Affine128SW

/-! Return to ordinary primes. Higher powers are paid by the global positive
ψ−θ, and a single orthogonality projection gives the main in each reduced class. -/
namespace Erdos970.Research.SmallAP128
open Real Finset Filter DirichletCharacter
open scoped Topology Classical ArithmeticFunction
noncomputable section

theorem logpow_sqrt (R : ℕ) : ∀ᶠ x : ℝ in atTop, (log x)^R ≤ sqrt x := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop (R:ℝ) (by norm_num : 0 < (1/2:ℝ))).bound (by norm_num : 0 < (1:ℝ)),eventually_gt_atTop (1:ℝ)] with x h hx
  simpa only [rpow_natCast,Real.norm_of_nonneg (pow_nonneg (log_nonneg hx.le) _),Real.norm_of_nonneg (rpow_nonneg (zero_lt_one.trans hx).le _),one_mul,sqrt_eq_rpow] using h

theorem psi_character (A R : ℕ) : ∃ C > (0:ℝ), ∀ᶠ x : ℝ in atTop, ∀ q : ℕ, ∀ [NeZero q], (q:ℝ) ≤ (log x)^A → ∀ χ : DirichletCharacter ℂ q,
    ‖psiTwist χ ⌊x⌋₊-(if χ=1 then (x:ℂ) else 0)‖ ≤ C*x/(log x)^R := by
  let C := 600*(2:ℝ)^R+2
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  filter_upwards [tendsto_nat_floor_atTop.eventually (psi_character_half (A+1) R),tendsto_log_atTop.eventually_ge_atTop (2^(A+1):ℝ),eventually_gt_atTop (4:ℝ),logpow_sqrt R] with x h big x4 gap
  intro q iq qq χ; let X := halfCut ⌊x⌋₊; let L := log x; let M := log X
  have xp : 0 < x := by linarith only [x4]
  have floor := Nat.floor_le xp.le; have up := Nat.lt_floor_add_one x
  have X1 : 1 < X := by dsimp [X,halfCut]; linarith only [up,x4]
  have Xp := zero_lt_one.trans X1; have xX : x ≤ 2*X := by dsimp [X,halfCut]; linarith only [up,Nat.cast_nonneg (α:=ℝ) ⌊x⌋₊]
  have Xx : X ≤ 2*x := by dsimp [X,halfCut]; linarith only [floor,x4]
  have xm : 2 ≤ X := by dsimp [X,halfCut]; linarith only [up,x4]
  have Mp := log_pos X1; have Lp : 0 < L := log_pos (by linarith only [x4])
  have lm : L ≤ 2*M := by have v := log_le_log xp xX; rw [log_mul (by norm_num) Xp.ne'] at v; dsimp [L,M]; linarith only [v,log_le_log (by norm_num : (0:ℝ)<2) xm]
  have enough : (2:ℝ)^A ≤ M := by change 2^(A+1) ≤ L at big; rw [pow_succ] at big; linarith only [big,lm]
  have level : (q:ℝ) ≤ M^(A+1) := by apply qq.trans; rw [pow_succ]; apply (pow_le_pow_left₀ Lp.le lm A).trans; rw [mul_pow,mul_comm]; gcongr
  have value := h q level χ; change ‖psiTwist χ ⌊x⌋₊-(if χ=1 then (X-1:ℂ) else 0)‖ ≤ 300*X/M^R at value
  have d : L^R ≤ (2:ℝ)^R*M^R := (pow_le_pow_left₀ Lp.le lm R).trans_eq (mul_pow ..)
  have pay : 300*X/M^R ≤ 600*2^R*(x/L^R) := by
    rw [div_le_iff₀ (pow_pos Mp _)]; calc 300*X ≤ 600*x := by linarith only [Xx]
                                          _ = 600*(x/L^R)*L^R := by field_simp
                                          _ ≤ 600*(x/L^R)*(2^R*M^R) := mul_le_mul_of_nonneg_left d (by positivity)
                                          _ = _ := by ring
  have δ : ‖(if χ=1 then (X-1:ℂ) else 0)-(if χ=1 then (x:ℂ) else 0)‖ ≤ 2 := by
    split_ifs <;> try norm_num
    rw [←Complex.ofReal_one,←Complex.ofReal_sub,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]; dsimp [X,halfCut]; constructor <;> linarith only [floor,up]
  have one : 1 ≤ x/L^R := (one_le_div (pow_pos Lp _)).mpr (gap.trans (sqrt_le_self_iff.mpr (.inr (by linarith only [x4]))))
  have tri := norm_sub_le_norm_sub_add_norm_sub (psiTwist χ ⌊x⌋₊) (if χ=1 then (X-1:ℂ) else 0) (if χ=1 then (x:ℂ) else 0)
  change _ ≤ C*x/L^R; rw [mul_div_assoc]; dsimp only [C]; linarith only [tri,value.trans pay,δ,one]

def thetaCoeff {q : ℕ} (a : ZMod q) (p : ℕ) : ℝ := if p.Prime ∧ (p:ZMod q)=a then log p else 0

def thetaClass {q : ℕ} (a : ZMod q) (x : ℝ) := ∑ p∈Icc 0 ⌊x⌋₊,thetaCoeff a p

def psiClass {q : ℕ} (a : ZMod q) (x : ℝ) := ∑ n∈Ioc 0 ⌊x⌋₊,if (n:ZMod q)=a then Λ n else 0

private theorem psi_project {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) (x : ℝ) : (q.totient:ℂ)*(psiClass a x:ℂ)=∑ χ : DirichletCharacter ℂ q, χ a⁻¹*psiTwist χ ⌊x⌋₊ := by
  unfold psiClass psiTwist lambdaChar; simp only [Complex.ofReal_sum,mul_sum]; rw [sum_comm]; refine sum_congr rfl fun n _ => ?_
  simp only [←mul_assoc,←sum_mul,sum_char_inv_mul_char_eq ℂ ha]; by_cases eqn : (n:ZMod q)=a <;> simp [eqn,Ne.symm]

theorem psi_class_endpoint (A R : ℕ) : ∃ C > (0:ℝ), ∀ᶠ x : ℝ in atTop, ∀ q : ℕ, ∀ [NeZero q], (q:ℝ) ≤ (log x)^A → ∀ a : ZMod q, IsUnit a → |psiClass a x-x/q.totient| ≤ C*x/(log x)^R := by
  obtain ⟨C,cp,pr⟩ := psi_character A R; refine ⟨C,cp,?_⟩; filter_upwards [pr,eventually_gt_atTop (1:ℝ)] with x hh x1
  intro q iq qq a ha; let Φ : ℝ := q.totient; have ph : 0 < Φ := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q)); have lg := log_pos x1
  have unit : IsUnit a⁻¹ := isUnit_of_dvd_one ⟨a,(ZMod.inv_mul_of_unit a ha).symm⟩
  have main : (∑ χ : DirichletCharacter ℂ q, χ a⁻¹*(if χ=1 then (x:ℂ) else 0))=(x:ℂ) := by simp [mul_ite,MulChar.one_apply unit]
  have t := norm_sum_le_of_le (univ : Finset (DirichletCharacter ℂ q)) (n:=fun _ => C*x/(log x)^R) (fun χ _ => (show ‖χ a⁻¹*(psiTwist χ ⌊x⌋₊-(if χ=1 then (x:ℂ) else 0))‖ ≤ _ by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (hh q qq χ)))
  simp only [mul_sub,sum_sub_distrib,←psi_project ha x,main,sum_const,card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,card_eq_totient_of_hasEnoughRootsOfUnity] at t
  rw [←Complex.ofReal_natCast,←Complex.ofReal_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at t
  change |Φ*psiClass a x-x| ≤ Φ*(C*x/(log x)^R) at t
  apply le_of_mul_le_mul_left (a:=Φ) _ ph; apply le_trans _ t; rw [←abs_of_nonneg ph.le,←abs_mul,abs_of_nonneg ph.le,mul_sub,show Φ*(x/(q.totient:ℝ))=x by change Φ*(x/Φ)=x; field_simp]

theorem class_power_cost {q : ℕ} (a : ZMod q) {x : ℝ} (x1 : 1 ≤ x) : |psiClass a x-thetaClass a x| ≤ 2*x.sqrt*log x := by
  have e : psiClass a x-thetaClass a x=∑ n∈Ioc 0 ⌊x⌋₊,if ¬n.Prime ∧ (n:ZMod q)=a then Λ n else 0 := by
    simp only [psiClass,thetaClass,Icc_eq_cons_Ioc (Nat.zero_le ⌊x⌋₊),sum_cons,thetaCoeff,Nat.not_prime_zero,false_and,if_false,zero_add,←sum_sub_distrib]; refine sum_congr rfl fun n _ => ?_; by_cases pr : n.Prime <;> by_cases eqn : (n:ZMod q)=a <;> simp [pr,eqn,ArithmeticFunction.vonMangoldt_apply_prime]
  rw [e,abs_of_nonneg (sum_nonneg fun n _ => by split_ifs; exact ArithmeticFunction.vonMangoldt_nonneg; exact le_rfl)]; apply le_trans _ (Chebyshev.psi_sub_theta_le x1); rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,sum_filter]; refine sum_le_sum fun n _ => ?_; split_ifs <;> simp_all [ArithmeticFunction.vonMangoldt_nonneg]

theorem theta_class_endpoint (A R : ℕ) : ∃ C > (0:ℝ), ∀ᶠ x : ℝ in atTop, ∀ q : ℕ, ∀ [NeZero q], (q:ℝ) ≤ (log x)^A → ∀ a : ZMod q, IsUnit a → |thetaClass a x-x/q.totient| ≤ C*x/(log x)^R := by
  obtain ⟨C,cp,pr⟩ := psi_class_endpoint A R; refine ⟨C+2,by positivity,?_⟩
  filter_upwards [pr,logpow_sqrt (R+1),eventually_gt_atTop (1:ℝ)] with x h small x1; intro q iq qq a ha
  have lp := log_pos x1; have xp := zero_lt_one.trans x1
  have bill : 2*x.sqrt*log x ≤ 2*x/(log x)^R := by rw [le_div_iff₀ (pow_pos lp _)]; rw [pow_succ] at small; have z := mul_le_mul_of_nonneg_left small (sqrt_nonneg x); rw [mul_self_sqrt xp.le] at z; nlinarith only [z]
  have tri := abs_sub_le (thetaClass a x) (psiClass a x) (x/q.totient); rw [abs_sub_comm (thetaClass a x) (psiClass a x)] at tri
  linarith only [tri,(class_power_cost a x1.le).trans bill,h q qq a ha,show (C+2)*x/(log x)^R = C*x/(log x)^R+2*x/(log x)^R by ring]

end
end Erdos970.Research.SmallAP128
