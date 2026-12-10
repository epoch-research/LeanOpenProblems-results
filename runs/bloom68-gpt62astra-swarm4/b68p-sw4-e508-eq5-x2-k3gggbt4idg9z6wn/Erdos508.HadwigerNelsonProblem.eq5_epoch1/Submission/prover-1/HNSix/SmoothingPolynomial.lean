import Submission.HNSix.SmoothingLinear

/-! Van der Corput differencing against the local Banach volume. Only finite sums
are expanded; there is no Fubini step for arbitrary bounded functions. -/
noncomputable section
namespace HNSix
open Set Polynomial
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "⟪" x "," y "⟫" => inner ℝ x y

private theorem degree_one_form {P : ℝ[X]} (hP : P.natDegree = 1) :
    ∃ a c : ℝ, a ≠ 0 ∧ ∀ t, P.eval t = a*t+c := by
  refine ⟨P.coeff 1,P.coeff 0,?_,fun t => ?_⟩
  · rw [← hP, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (hP ▸ Nat.zero_lt_one))
  · conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hP.le]
    simp

/-- A difference of two distinct translates drops exactly one degree in characteristic zero. -/
theorem natDegree_shiftDiff (P : ℝ[X]) (hP : 0 < P.natDegree) (a b : ℝ) (hab : a ≠ b) :
    (taylor a P - taylor b P).natDegree = P.natDegree - 1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    by_cases he : P.natDegree = n
    · subst n; simp
    · have H : P.natDegree < n := by omega
      simp only [coeff_sub, coeff_eq_zero_of_natDegree_lt (by simpa only [natDegree_taylor] using H :
        (taylor a P).natDegree < n),coeff_eq_zero_of_natDegree_lt (by simpa only [natDegree_taylor] using H :
        (taylor b P).natDegree < n),sub_self]
  · rw [coeff_sub,taylor_coeff,taylor_coeff]
    have H : ((hasseDeriv (P.natDegree - 1)) P).natDegree = 1 := by rw [natDegree_hasseDeriv]; omega
    obtain ⟨u,c,hu,h⟩ := degree_one_form H
    rw [h,h]; intro he
    exact (mul_ne_zero hu (sub_ne_zero.mpr hab)) (by linarith : u*(a-b)=0)

namespace LocalVolume
variable (Λ : LocalVolume)

/-- Positive-functional Schwarz, with the cutoff equal to 1 on the support of `f`. -/
theorem sq_L_le (R : ℝ) (hR : 0 ≤ R) {f : ℝ → ℝ} (hf : BoxFn f)
    (sf : ∀ x, R < |x| → f x = 0) : (Λ.L f)^2 ≤ 2*R * Λ.L (fun x => f x*f x) := by
  let d := boxInd (-R) R
  have hd (x : ℝ) : d x * d x = d x := by simp [d,boxInd,indicator_apply]
  have hdf (x : ℝ) : d x * f x = f x := by
    by_cases hx : x ∈ Icc (-R) R
    · simp [d,boxInd,hx]
    · simp [d,boxInd,hx,sf x (lt_of_not_ge fun H => hx (_root_.abs_le.mp H))]
  have H := Λ.sq_mul_le (BoxFn.box (-R) R) hf
  change (Λ.L (fun x => d x * f x))^2 ≤ Λ.L (fun x => d x * d x) * _ at H
  simp only [hd,hdf] at H
  simpa only [d,Λ.box _ _ (by linarith : -R ≤ R), sub_neg_eq_add, two_mul] using H

/-- Finite van der Corput estimate with all off-diagonal correlations zero.
The common support radius is a bound on the original vector functions, not on their orbit maps. -/
theorem orthogonal_translates_bound {n : ℕ} (A : Fin n → ℝ → E) (b : E) {R m d : ℝ}
    (hR : 0 ≤ R) (hS : ∀ i x, R < |x| → A i x = 0)
    (hb : ∀ i, BoxFn (fun t => ⟪b,A i t⟫))
    (hp : ∀ i j, BoxFn (fun t => ⟪A i t,A j t⟫))
    (hm : ∀ i, Λ.L (fun t => ⟪b,A i t⟫) = m)
    (hd : ∀ i j, Λ.L (fun t => ⟪A i t,A j t⟫) = if i=j then d else 0) :
    ((n : ℝ)*m)^2 ≤ (2*R*‖b‖^2*d)*n := by
  classical
  let S t := ∑ i, A i t
  let f t := ⟪b,S t⟫
  let g t := ⟪S t,S t⟫
  have hf : BoxFn f := by
    simp only [f,S,inner_sum]
    exact BoxFn.sum _ _ fun i _ => hb i
  have hrow i := BoxFn.sum Finset.univ (fun j t => ⟪A j t,A i t⟫) (fun j _ => hp j i)
  have hg : BoxFn g := by
    simp only [g,S,sum_inner,inner_sum]
    exact BoxFn.sum _ _ fun i _ => hrow i
  have H := Λ.sq_L_le R hR hf (fun x hx => by simp [f,S,fun i => hS i x hx])
  have H' := Λ.mono (hf.mul hf) (BoxFn.smul (‖b‖^2) hg) (fun t => by
    have h := abs_real_inner_le_norm b (S t)
    have h' := sq_le_sq.mpr (h.trans (le_abs_self _))
    change ⟪b,S t⟫*⟪b,S t⟫ ≤ ‖b‖^2*⟪S t,S t⟫
    rw [real_inner_self_eq_norm_sq]; nlinarith only [h'])
  rw [Λ.smul _ hg] at H'
  have Hm : Λ.L f = n*m := by
    simp only [f,S,inner_sum,Λ.sum _ _ (fun i _ => hb i),hm,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
  have Hd : Λ.L g = n*d := by
    simp only [g,S,sum_inner,inner_sum,Λ.sum _ _ (fun i _ => hrow i),
      fun i => Λ.sum Finset.univ (fun j t => ⟪A j t,A i t⟫) (fun j _ => hp j i),hd]
    simp
  rw [Hm] at H; rw [Hd] at H'
  calc _ ≤ _ := H
    _ ≤ 2*R*(‖b‖^2*(n*d)) := by gcongr
    _ = _ := by ring

private def Vanishes (π : TrRep ℝ E) (v : E) (P : ℝ[X]) : Prop :=
  ∀ (b : E) (w : ℝ → ℝ), Continuous w → HasCompactSupport w →
    Λ.L (fun t => w t * ⟪b,π.U (P.eval t) v⟫) = 0

private theorem difference_step (π : TrRep ℝ E) (v : E) (P : ℝ[X])
    (IH : ∀ a b : ℝ, a ≠ b → Λ.Vanishes π v (taylor a P - taylor b P)) : Λ.Vanishes π v P := by
  intro b w hw hK
  have bw := BoxFn.of_compact hw hK
  obtain ⟨R,C,hR,hC,hBound,hSupp⟩ := bw
  have bw : BoxFn w := ⟨R,C,hR,hC,hBound,hSupp⟩
  let m := Λ.L (fun t => w t * ⟪b,π.U (P.eval t) v⟫)
  let d := Λ.L (fun t => (w t*w t)*⟪v,v⟫)
  let K := 2*(R+1)*‖b‖^2*d
  have hn (n : ℕ) : ((n : ℝ)*m)^2 ≤ K*n := by
    let h (i : Fin n) : ℝ := ((i.val : ℝ)+1)⁻¹
    have hle (i : Fin n) : |h i| ≤ 1 := by
      have H : 0 < (i.val : ℝ)+1 := by positivity
      rw [abs_of_pos (inv_pos.mpr H)]
      rw [inv_le_one₀ H]; linarith [Nat.cast_nonneg (α := ℝ) i.val]
    have hinj : Function.Injective h := by
      intro i j he
      apply Fin.ext
      change ((i.val : ℝ)+1)⁻¹ = ((j.val : ℝ)+1)⁻¹ at he
      exact_mod_cast add_right_cancel (inv_injective he)
    let A (i : Fin n) (t : ℝ) := w (t+h i) • π.U (P.eval (t+h i)) v
    let Q (i j : Fin n) := taylor (h j) P - taylor (h i) P
    let W (i j : Fin n) (t : ℝ) := w (t+h i)*w (t+h j)
    have prod_eq (i j : Fin n) t : ⟪A i t,A j t⟫ = W i j t * ⟪v,π.U ((Q i j).eval t) v⟫ := by
      simp only [A,W,Q, real_inner_smul_left, real_inner_smul_right,π.inner_orbits,eval_sub,taylor_eval,mul_assoc]; ring
    apply Λ.orthogonal_translates_bound A b (R := R+1) (d := d) (by linarith)
    · intro i t ht
      have h₀ := abs_add_le (t+h i) (-(h i))
      simp only [add_neg_cancel_right,abs_neg] at h₀
      simp only [A,hSupp (t+h i) (by linarith [hle i]),zero_smul]
    · intro i
      simpa only [A,real_inner_smul_right] using BoxFn.shift (h i) (π.box_coeff (fun t => P.eval t) b v bw)
    · intro i j
      simp only [prod_eq]
      exact π.box_coeff _ v v ((bw.shift (h i)).mul (bw.shift (h j)))
    · intro i
      simpa only [A,real_inner_smul_right,m] using Λ.shift (h i) (π.box_coeff (fun t => P.eval t) b v bw)
    · intro i j
      by_cases he : i=j
      · subst j
        have bd : BoxFn (fun t => (w t*w t)*⟪v,v⟫) := (bw.mul bw).mul_bdd |⟪v,v⟫| (fun _ => le_rfl)
        simpa only [prod_eq,W,Q,sub_self,eval_zero,π.zero,if_true,d] using Λ.shift (h i) bd
      · rw [if_neg he]
        simp only [prod_eq]
        apply IH (h j) (h i) (fun H => he (hinj H).symm) v (W i j)
        · exact (hw.comp (continuous_id.add_const _)).mul (hw.comp (continuous_id.add_const _))
        · exact (hK.comp_homeomorph (Homeomorph.addRight (h i))).mul_right
  change m = 0
  by_contra hne
  have hm : 0 < m^2 := sq_pos_of_ne_zero hne
  obtain ⟨n,hlt⟩ := exists_nat_gt (K / m^2)
  have hgt : K / m^2 < (n+1 : ℕ) := hlt.trans (by exact_mod_cast Nat.lt_succ_self n)
  have H := (div_lt_iff₀ hm).mp hgt
  have hn' : (0:ℝ) < (n+1 : ℕ) := by positivity
  nlinarith only [mul_lt_mul_of_pos_right H hn', hn (n+1)]

/-- Polynomial smoothing for a singular input, with no measurability of the coefficient or
representation. `0 < P.natDegree` excludes *only* constant polynomials. -/
theorem smooth_poly [CompleteSpace E] (π : TrRep ℝ E) {v : E} (hv : π.Sing v) (b : E)
    (P : ℝ[X]) (hP : 0 < P.natDegree) (w : ℝ → ℝ) (hw : Continuous w) (hK : HasCompactSupport w) :
    Λ.L (fun t => w t * ⟪b,π.U (P.eval t) v⟫) = 0 := by
  suffices H : ∀ n (Q : ℝ[X]), Q.natDegree = n → 0 < n → Λ.Vanishes π v Q from H _ P rfl hP b w hw hK
  intro n
  induction n using Nat.strong_induction_on with
  | h n IH =>
    intro Q hQ hn
    by_cases h : n=1
    · obtain ⟨a,c,ha,hh⟩ := degree_one_form (hQ.trans h)
      intro b w hw hK
      simpa only [hh] using Λ.smooth_affine π hv b a c ha w hw hK
    · apply Λ.difference_step π v Q
      intro a b hab
      apply IH (n-1) (by omega) _ _ (by omega)
      simpa only [hQ] using natDegree_shiftDiff Q (by omega) a b hab

end LocalVolume
end HNSix
