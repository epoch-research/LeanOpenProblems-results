import Submission.Proof.SmallAP128Box

/-! Evaluate the small cube, including all quotient floors. Only the free
variable gets a power-sum main term. -/
namespace Erdos970.Research.SmallAP128
open Real Finset DirichletCharacter ArithmeticFunction
open scoped Classical
noncomputable section

private theorem cut_switch (f g : ArithmeticFunction ℂ) {M X : ℕ} (mx : M ≤ X) :
    afPrefix (cutAF M f*g) X=∑ i∈Ioc 0 M,f i*afPrefix g (X/i) := by
  rw [afPrefix,sum_Ioc_mul_eq_sum_sum,←sum_Ioc_consecutive _ (Nat.zero_le M) mx]
  have z : (∑ i∈Ioc M X,cutAF M f i*∑ j∈Ioc 0 (X/i),g j)=0 := sum_eq_zero fun i hi => by simp [cutAF,not_le.mpr (mem_Ioc.mp hi).1]
  rw [z,add_zero]; exact sum_congr rfl fun i hi => by simp [cutAF,(mem_Ioc.mp hi).2,afPrefix]

private theorem plain_sum (s : ℝ) (X : ℕ) : afPrefix (plainAF s) X=(scalarSum s X:ℂ) := by
  rw [scalarSum,Complex.ofReal_sum]; apply sum_congr rfl; intro n hn; simp [plainAF,weightAF,pweight,(mem_Ioc.mp hn).1.ne']

def cubeSum (M : ℕ) (f : ℕ → ℕ → ℕ → ℂ) := ∑ i∈Ioc 0 M,∑ j∈Ioc 0 M,∑ k∈Ioc 0 M,f i j k

private theorem cube_prefix (a b c : ArithmeticFunction ℂ) (s : ℝ) {M X : ℕ} (mp : 0 < M) (fit : M^3 ≤ X) :
    afPrefix (cutAF M a*cutAF M b*cutAF M c*plainAF s) X=
      cubeSum M (fun i j k => a i*b j*c k*(scalarSum s (X/(i*j*k)):ℂ)) := by
  have M1 : 1 ≤ M := mp; have mx := (Nat.le_self_pow (by decide : 3≠0) M).trans fit
  rw [show cutAF M a*cutAF M b*cutAF M c*plainAF s=cutAF M a*(cutAF M b*(cutAF M c*plainAF s)) by ac_rfl,cut_switch _ _ mx,cubeSum]
  refine sum_congr rfl fun i hi => ?_; obtain ⟨ip,im⟩ := mem_Ioc.mp hi
  have room : M ≤ X/i := (Nat.le_div_iff_mul_le ip).mpr (((Nat.mul_le_mul_left M im).trans_eq (sq M).symm).trans ((Nat.pow_le_pow_right M1 (by decide : 2 ≤ 3)).trans fit))
  rw [cut_switch _ _ room,mul_sum]; refine sum_congr rfl fun j hj => ?_; obtain ⟨jp,jm⟩ := mem_Ioc.mp hj
  have room' : M ≤  X/i/j := (Nat.le_div_iff_mul_le jp).mpr ((Nat.le_div_iff_mul_le ip).mpr (((Nat.mul_le_mul (Nat.mul_le_mul_left M jm) im).trans_eq (by ring : M*M*M=M^3)).trans fit))
  rw [cut_switch _ _ room',mul_sum, mul_sum]; apply sum_congr rfl; intro k _; rw [plain_sum,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul]; simp only [mul_assoc]

private theorem cube_cap {M : ℕ} (f : ℕ → ℕ → ℕ → ℂ) {e : ℝ} (bd : ∀ i∈Ioc 0 M, ∀ j∈Ioc 0 M, ∀ k∈Ioc 0 M, ‖f i j k‖ ≤ e) : ‖cubeSum M f‖  ≤  (M:ℝ)^3*e := by
  unfold cubeSum; apply (norm_sum_le_of_le _ (n:=fun _ => (M:ℝ)*((M:ℝ)*e)) (fun i hi => ?_)).trans_eq (by simp; ring)
  exact (norm_sum_le_of_le _ (n:=fun _ => (M:ℝ)*e) (fun j hj => (norm_sum_le_of_le _ (fun k hk => bd i hi j hj k hk)).trans_eq (by simp))).trans_eq (by simp)

/-- `ζ` contributes an actual signed secondary constant, the SAME on every triple. -/
theorem box_eval {q r k : ℕ} (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (η : DirichletCharacter ℂ k) {d : ℝ} (dp : 0 < d) (ds : d<1) {M X : ℕ} (mp : 0 < M) (fit : M^3 ≤ X) :
    let s := 1-d; let z := plainAF s; let t := cutAF M; let A := (X:ℝ)^d/d; let Z := scalarZ s
    ‖afPrefix (t (rayAF χ s)*t (rayAF ψ s)*t (rayAF η s)*z) X-
        ((A:ℂ)*(lpartial χ 1 M*lpartial ψ 1 M*lpartial η 1 M)+(Z:ℂ)*(lpartial χ s M*lpartial ψ s M*lpartial η s M))‖  ≤ 
      (M:ℝ)^3*(2*((X/M^3:ℕ):ℝ)^(-s)) := by
  let s := 1-d; let A := (X:ℝ)^d/d; let Z := scalarZ s; let S := Ioc 0 M
  have sp : 0 < s := sub_pos.mpr ds
  let a := fun {m : ℕ} (c : DirichletCharacter ℂ m) (h : ℝ) (i : ℕ) => periodTerm c h i
  let term := fun i j k => a χ s i*a ψ s j*a η s k*(scalarSum s (X/(i*j*k)):ℂ)
  let ref := fun i j k => (A:ℂ)*(a χ 1 i*a ψ 1 j*a η 1 k)+(Z:ℂ)*(a χ s i*a ψ s j*a η s k)
  have full : afPrefix (cutAF M (rayAF χ s)*cutAF M (rayAF ψ s)*cutAF M (rayAF η s)*plainAF s) X=cubeSum M term := by
    rw [cube_prefix _ _ _ s mp fit]; unfold cubeSum; refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_; dsimp only [term,a]; rw [ray_pos_apply χ s (mem_Ioc.mp hi).1,ray_pos_apply ψ s (mem_Ioc.mp hj).1,ray_pos_apply η s (mem_Ioc.mp hk).1]
  have main : (A:ℂ)*(lpartial χ 1 M*lpartial ψ 1 M*lpartial η 1 M)+(Z:ℂ)*(lpartial χ s M*lpartial ψ s M*lpartial η s M)=cubeSum M ref := by
    simp only [ref,lpartial,block,cubeSum,a,periodTerm,pweight,sum_add_distrib,mul_sum,sum_mul]
    rw [sum_comm (s:=Ioc 0 M)]; -- Use a common order for the three independent scalar sums.
    simp only [←mul_sum,←sum_mul]
  dsimp only; rw [full,main,show cubeSum M term-cubeSum M ref=cubeSum M (fun i j k => term i j k-ref i j k) by simp only [cubeSum,sum_sub_distrib]]
  apply cube_cap; intro i hi j hj k hk; obtain ⟨ip,im⟩ := mem_Ioc.mp hi; obtain ⟨jp,jm⟩ := mem_Ioc.mp hj; obtain ⟨kp,km⟩ := mem_Ioc.mp hk
  let D := i*j*k; have Dp : 0 < D := Nat.mul_pos (Nat.mul_pos ip jp) kp
  have DM : D ≤ M^3 := (Nat.mul_le_mul (Nat.mul_le_mul im jm) km).trans_eq (by ring)
  let y := ((X/D:ℕ):ℝ); let z := (X:ℝ)/(D:ℝ); have Dr := Nat.cast_pos (α:=ℝ).mpr Dp
  have r := quotient_main dp ds.le Dp (DM.trans fit); have u := (scalarZ_spec sp (by dsimp [s]; linarith)).2 _ (Nat.div_pos (DM.trans fit) Dp)
  have bill : |scalarSum s (X/D)-(z^d/d+Z)| ≤ 2*y^(-s) := by
    change |scalarSum s (X/D)-(y^(1-(1-d))/(1-(1-d))+Z)| ≤ y^(-s) at u; rw [sub_sub_cancel] at u
    have rr : |(y^d-z^d)/d| ≤ y^(-s) := by rw [abs_div,abs_of_pos dp,div_le_iff₀ dp,show -s=d-1 by dsimp [s]; ring,mul_comm]; exact r
    rw [abs_le] at u rr ⊢; rw [sub_div] at rr; constructor <;> linarith only [u.1,u.2,rr.1,rr.2]
  let c := χ i*ψ j*η k
  have form (h : ℝ) : a χ h i*a ψ h j*a η h k=(pweight h D:ℂ)*c := by simp only [a,pweight,periodTerm,Complex.real_smul,c,D,Nat.cast_mul,mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),mul_rpow (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _),Complex.ofReal_mul]; ring
  have ev : pweight s D*(z^d/d)=A*pweight 1 D := by dsimp [pweight,z,A]; rw [div_rpow (Nat.cast_nonneg _) Dr.le,show -s=d-1 by dsimp [s]; ring,rpow_sub_one Dr.ne',rpow_neg_one]; field_simp [(rpow_pos_of_pos Dr d).ne']
  have eqn : term i j k-ref i j k=((pweight s D)*(scalarSum s (X/D)-(z^d/d+Z)):ℝ)*c := by
    dsimp only [term,ref]; rw [form,form]; change _ * (scalarSum s (X/D):ℂ)-((A:ℂ)*_+(Z:ℂ)*_) = _
    have ec := congrArg Complex.ofReal ev; simp only [Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_div] at ec ⊢; linear_combination c*ec
  rw [eqn,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0 ≤ pweight s D from rpow_nonneg (Nat.cast_nonneg D) _)]
  have wl : pweight s D ≤ 1 := rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr Dp) (neg_nonpos.mpr sp.le)
  have cl : ‖c‖ ≤ 1 := by dsimp [c]; rw [norm_mul,norm_mul]; exact mul_le_one₀ (mul_le_one₀ (χ.norm_le_one _) (norm_nonneg _) (ψ.norm_le_one _)) (norm_nonneg _) (η.norm_le_one _)
  exact (mul_le_of_le_one_right (mul_nonneg (rpow_nonneg (Nat.cast_nonneg _) _) (abs_nonneg _)) cl).trans ((mul_le_of_le_one_left (abs_nonneg _) wl).trans (bill.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (Nat.div_pos fit (pow_pos mp _))) (Nat.cast_le.mpr (Nat.div_le_div_left DM Dp)) (by linarith)) (by norm_num))))

end
end Erdos970.Research.SmallAP128
