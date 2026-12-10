import Submission.Proof.SmallAP128BoxEval
import Submission.Proof.SmallAP128Root

/-! Power-scale calibration of the fourfold test at a FIXED ordered-series root.
Constants are not claimed uniform in its distance to 1. -/
namespace Erdos970.Research.SmallAP128
open Real Finset DirichletCharacter Filter ArithmeticFunction
open scoped Classical Topology ComplexOrder
noncomputable section

private theorem four_pos {q r k : ℕ} (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (η : DirichletCharacter ℂ k) (hc : χ^2=1) (hp : ψ^2=1) (prod : ∀ i : ℕ, η i=χ i*ψ i) (s : ℝ) {X : ℕ} (xp : 0 < X) :
    1  ≤  (afPrefix (rayAF χ s*rayAF ψ s*rayAF η s*plainAF s) X).re := by
  let a := charAF χ; let b := charAF ψ; let c := charAF η; let z : ArithmeticFunction ℂ := zeta
  have e : c=toArithmeticFunction (fun k : ℕ => χ k*ψ k) := by ext1 n; simp [c,toArithmeticFunction,prod]
  have nn (i : ℕ) : 0  ≤  (weightAF s (z*a*b*c) i).re := (Complex.le_def.mp (mul_nonneg (Complex.zero_le_real.mpr (rpow_nonneg (Nat.cast_nonneg i) _)) (show 0 ≤ (z*a*b*c) i by rw [e]; exact quad_sum_nonneg χ ψ hc hp i))).1
  have one : (z*a*b*c) 1=1 := ((isMultiplicative_zeta.natCast.mul (isMultiplicative_toArithmeticFunction χ)).mul (isMultiplicative_toArithmeticFunction ψ) |>.mul (isMultiplicative_toArithmeticFunction η)).map_one
  have eqn : rayAF χ s*rayAF ψ s*rayAF η s*plainAF s=weightAF s (z*a*b*c) := by simp only [weight_mul,rayAF,plainAF,z,a,b,c]; ac_rfl
  rw [eqn,afPrefix,Complex.re_sum]; have h := single_le_sum (f:=fun i => (weightAF s (z*a*b*c) i).re) (fun i _ => nn i) (mem_Ioc.mpr ⟨Nat.zero_lt_one,xp⟩); rw [show (weightAF s (z*a*b*c) 1).re = 1 by change ((pweight s 1:ℂ)*(z*a*b*c) 1).re=1; rw [one]; simp [pweight]] at h; exact h

private theorem partial_le {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℝ) (M : ℕ) : ‖lpartial χ s M‖  ≤  scalarSum s M := norm_sum_le_of_le _ (fun i _ => period_norm χ s i)

/-- All conductor dependence in the cut cube is accounted for in the period
price. This inequality is already a lower bound on the single unknown value at 1,
not just an estimate of a convolution. -/
theorem fixed_root_budget {q r k : ℕ} [NeZero q] [NeZero r] [NeZero k] (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (η : DirichletCharacter ℂ k) (hc : χ≠1) (hp : ψ≠1) (he : η≠1) (cq : χ^2=1) (pq : ψ^2=1) (prod : ∀ i : ℕ, η i=χ i*ψ i) {d : ℝ} (dp : 0 < d) (ds : d<1) (root : orderedL χ (1-d)=0) {M X : ℕ} (mp : 0 < M) (fit : M^3 ≤ X) :
    let s := 1-d; let A := (X:ℝ)^d/d; let V := scalarSum s X; let W := 1+Real.log M; let T := ((M+1:ℕ):ℝ)^(-s)
    1  ≤  V^3*(T*(2*(q+r+k:ℕ))) + (M:ℝ)^3*(2*((X/M^3:ℕ):ℝ)^(-s)) +
        |scalarZ s| *(T*(2*q))*(scalarSum s M)^2 + A*W^2*(‖ψ.LFunction 1‖+2*r/(M+1:ℕ)) := by
  let s := 1-d; let A := (X:ℝ)^d/d; let W := 1+log (M:ℝ); let V := scalarSum s X; let T := ((M+1:ℕ):ℝ)^(-s)
  let t := cutAF M; let a := rayAF χ s; let b := rayAF ψ s; let c := rayAF η s; let z := plainAF s
  let H := afPrefix (a*b*c*z) X; let U := afPrefix (t a*t b*t c*z) X
  have xp := (pow_pos mp 3).trans_le fit; have mx := (Nat.le_self_pow (by decide : 3≠0) M).trans fit; have sp : 0 < s := sub_pos.mpr ds
  have plus : 1 ≤ H.re := four_pos χ ψ η cq pq prod s xp
  have tr := three_trim χ ψ η hc hp he sp mx; have ev := box_eval χ ψ η dp ds mp fit
  let F (s : ℝ) := lpartial χ s M*lpartial ψ s M*lpartial η s M
  let P := (A:ℂ)*F 1; let Z := (scalarZ s:ℂ)*F s
  change ‖H-U‖ ≤ _ at tr; change ‖U-(P+Z)‖ ≤ _ at ev
  have small := ordered_error χ hc sp M; rw [root,zero_sub,norm_neg] at small
  have cu (c : DirichletCharacter ℂ k) : ‖lpartial c 1 M‖  ≤  W := by simpa only [lpartial,rpow_neg_one,block_harmonic] using harmonic_raw_bound c M
  have cc : ‖lpartial χ 1 M‖  ≤  W := by simpa only [lpartial,rpow_neg_one,block_harmonic] using harmonic_raw_bound χ M
  have lψ : ‖lpartial ψ 1 M‖  ≤  ‖ψ.LFunction 1‖+2*r/(M+1:ℕ) := by
    have h := L_one_error ψ hp M; change ‖ψ.LFunction 1 - block ψ (fun i => (i:ℝ)⁻¹) 0 M‖  ≤  _ at h
    simp only [lpartial,rpow_neg_one]; rw [norm_sub_rev] at h; linarith only [norm_le_norm_sub_add (block ψ (fun i => (i:ℝ)⁻¹) 0 M) (ψ.LFunction 1),h]
  have pb : ‖P‖ ≤ A*W^2*(‖ψ.LFunction 1‖+2*r/(M+1:ℕ)) := by
    simp only [P,F,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by dsimp [A]; positivity : 0 ≤ A)]; calc
      _  ≤  A*((W*(‖ψ.LFunction 1‖+2*r/(M+1:ℕ)))*W) := by gcongr; exact cu η
      _ = _ := by ring
  have swp : 0 ≤ scalarSum s M := (norm_nonneg _).trans (partial_le χ s M)
  have tpos : 0≤T := rpow_nonneg (Nat.cast_nonneg _) _
  have zb : ‖Z‖ ≤ |scalarZ s| *(T*(2*q))*(scalarSum s M)^2 := by
    simp only [Z,F,norm_mul,Complex.norm_real,Real.norm_eq_abs]; calc
      _  ≤  |scalarZ s| *(((T*(2*q))*scalarSum s M)*scalarSum s M) := by gcongr <;> apply partial_le
      _ = _ := by ring
  dsimp only; linarith only [plus,Complex.re_le_norm H,norm_le_norm_sub_add H U,norm_le_norm_sub_add U (P+Z),norm_add_le P Z,tr,ev,pb,zb]

end
end Erdos970.Research.SmallAP128
