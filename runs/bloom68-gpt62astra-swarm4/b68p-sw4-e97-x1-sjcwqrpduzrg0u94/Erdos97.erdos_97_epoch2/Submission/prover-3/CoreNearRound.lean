import Submission.CoreNearData
import Submission.CoreTrig

/-! # Error bound for a short walk of rounded elementary rotations

The numerator of a lattice point is divided by `K`. In each signed step,
the trig error is at most `4/D` in complex norm and the rounding error is at
most `2/K`. This proof applies uniformly to every point of the closed root box.
-/
namespace E97Core.Near
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 2048

private theorem dpos : 0 < (D : ℝ) := by exact_mod_cast D_pos
private theorem kpos : 0 < (K : ℝ) := by exact_mod_cast K_pos
private theorem rpos : 0 < (R : ℝ) := by exact_mod_cast R_pos

noncomputable def asC (p : ℤ × ℤ) : ℂ := ⟨(p.1:ℝ)/K, (p.2:ℝ)/K⟩
private noncomputable def stepC (s : ℤ) : ℂ := ⟨(C:ℝ)/D, ((s*S:ℤ):ℝ)/D⟩

private theorem ediv_err (a : ℤ) :
    |(a:ℝ)/((D:ℝ)*K) - ((a/D:ℤ):ℝ)/K| ≤ 1/(K:ℝ) := by
  have hlo : (((a/D:ℤ):ℝ) * (D:ℝ)) ≤ (a:ℝ) := by exact_mod_cast Int.ediv_mul_le a D_pos.ne'
  have hhi : (a:ℝ) ≤ (((a/D:ℤ):ℝ)+1)*(D:ℝ) := by
    exact_mod_cast (Int.lt_ediv_add_one_mul_self a D_pos).le
  have ed : (a:ℝ)/((D:ℝ)*K) - ((a/D:ℤ):ℝ)/K =
      ((a:ℝ)-((a/D:ℤ):ℝ)*(D:ℝ)) / ((D:ℝ)*K) := by field_simp [dpos.ne', kpos.ne']
  rw [ed, abs_div, abs_of_pos (mul_pos dpos kpos), div_le_div_iff₀ (mul_pos dpos kpos) kpos]
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  have hz : (a:ℝ)-((a/D:ℤ):ℝ)*(D:ℝ) ≤ (D:ℝ) := by linarith
  simpa using mul_le_mul_of_nonneg_right hz kpos.le

private theorem round_step (s : ℤ) (p : ℤ × ℤ) :
    ‖stepC s * asC p - asC (hopI s p)‖ ≤ 2/(K:ℝ) := by
  have hr := ediv_err (C*p.1 - (s*S)*p.2)
  have hi := ediv_err ((s*S)*p.1+C*p.2)
  have er : (stepC s * asC p - asC (hopI s p)).re =
      ((C*p.1 - (s*S)*p.2 : ℤ):ℝ)/((D:ℝ)*K) - (((C*p.1-(s*S)*p.2)/D:ℤ):ℝ)/K := by
    simp only [stepC, asC, hopI, Complex.sub_re, Complex.mul_re, Int.cast_sub, Int.cast_mul]; ring
  have ei : (stepC s * asC p - asC (hopI s p)).im =
      (((s*S)*p.1+C*p.2 : ℤ):ℝ)/((D:ℝ)*K) - ((((s*S)*p.1+C*p.2)/D:ℤ):ℝ)/K := by
    simp only [stepC, asC, hopI, Complex.sub_im, Complex.mul_im, Int.cast_add, Int.cast_mul]; ring
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [er,ei]; exact (add_le_add hr hi).trans_eq (by ring)

private theorem trig_base : |Real.cos angle - (C:ℝ)/D| < 2/(D:ℝ) ∧
    |Real.sin angle - (S:ℝ)/D| < 2/(D:ℝ) := by
  simpa only [C,S,D,angle,Int.cast_pow,Int.cast_ofNat] using TrigCert.cos_sin_bounds

private theorem abs_swap_neg (x y : ℝ) : |-x+y| = |x-y| := by
  rw [show -x+y= -(x-y) by ring, abs_neg]

private theorem trig_step (s : ℤ) (hs : s = -1 ∨ s = 1) :
    ‖rot s - stepC s‖ ≤ 4/(D:ℝ) := by
  have hc := trig_base.1.le
  have hh := trig_base.2.le
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  have ht := (add_le_add hc hh).trans_eq (show 2/(D:ℝ)+2/D=4/D by ring)
  rcases hs with rfl|rfl
  · simpa [rot, stepC, Complex.exp_re, Complex.exp_im, Complex.mul_re, Complex.mul_im,
      neg_div, abs_swap_neg] using ht
  · simpa [rot, stepC, Complex.exp_re, Complex.exp_im, Complex.mul_re, Complex.mul_im] using ht

private theorem step_norm (s : ℤ) (hs : s = -1 ∨ s = 1) : ‖stepC s‖ ≤ 2 := by
  have hC : |(C:ℝ)| ≤ (D:ℝ) := by exact_mod_cast (show |C| ≤ D by decide)
  have hS : |(S:ℝ)| ≤ (D:ℝ) := by exact_mod_cast (show |S| ≤ D by decide)
  have h1 : |(C:ℝ)/D| ≤ 1 := by rw [abs_div, abs_of_pos dpos, div_le_one dpos]; exact hC
  have h2 : |(S:ℝ)/D| ≤ 1 := by rw [abs_div, abs_of_pos dpos, div_le_one dpos]; exact hS
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rcases hs with rfl|rfl <;> simp [stepC, neg_div] <;> linarith

private theorem unit_rot (t : ℤ) : ‖rot t‖ = 1 := by
  unfold rot
  rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

theorem rot_sum (s t : ℤ) : rot (s+t) = rot s * rot t := by
  unfold rot
  push_cast
  simp only [add_mul, Complex.exp_add]

theorem rot_nil : rot 0 = 1 := by simp [rot]

private theorem rot_pows (s : ℤ) (n : ℕ) : rot ((n:ℤ)*s) = (rot s)^n := by
  induction n with
  | zero => simp [rot_nil]
  | succ n ih => simp [Nat.cast_add, Nat.cast_one, add_mul, rot_sum, ih, pow_succ]

/-- Norm error numerator, over R, after n steps. -/
private def ε : ℕ → ℕ | 0 => 2 | n+1 => 2*ε n + 18

private theorem iter_err (s : ℤ) (hs : s = -1 ∨ s = 1) (p : ℂ) (q : ℤ × ℤ)
    (hp : ‖p‖ ≤ 4) (hq : ‖p-asC q‖ ≤ 2/(R:ℝ)) (n : ℕ) :
    ‖(rot s)^n * p - asC (iterI s q n)‖ ≤ (ε n:ℝ)/R := by
  have hD : 1 / (D:ℝ) ≤ 1/(R:ℝ) := one_div_le_one_div_of_le rpos (by exact_mod_cast (show R ≤ D by decide))
  have hK : 1 / (K:ℝ) ≤ 1/(R:ℝ) := one_div_le_one_div_of_le rpos (by exact_mod_cast (show R ≤ K by decide))
  induction n with
  | zero => simpa [ε, iterI] using hq
  | succ n ih =>
    let a := rot s ^ n * p
    let q' := iterI s q n
    have ha : ‖a‖ ≤ 4 := by simpa [a, norm_mul, norm_pow, unit_rot] using hp
    have e1 : ‖(rot s - stepC s) * a‖ ≤ (4/(D:ℝ))*4 := by
      rw [norm_mul]; exact mul_le_mul (trig_step s hs) ha (norm_nonneg _) (div_nonneg (by norm_num) dpos.le)
    have e2 : ‖stepC s * (a-asC q')‖ ≤ 2 * ((ε n:ℝ)/R) := by
      rw [norm_mul]; exact mul_le_mul (step_norm s hs) ih (norm_nonneg _) (by norm_num)
    have e3 := round_step s q'
    have eq : (rot s)^(n+1)*p - asC (iterI s q (n+1)) =
        ((rot s-stepC s)*a + stepC s*(a-asC q')) + (stepC s*asC q'-asC (hopI s q')) := by
      dsimp [a,q',iterI]; rw [pow_succ]; ring
    rw [eq]; apply (norm_add_le _ _).trans
    have e4 := norm_add_le ((rot s-stepC s)*a) (stepC s*(a-asC q'))
    simp only [ε, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    simp only [div_eq_mul_inv] at e1 e2 e3 hD hK ⊢
    linarith only [e1,e2,e3,e4,hD,hK]

private theorem local_err {z : Row → ℝ} (hx : ∀ i, |z i - x0 i| ≤ 1/(R:ℝ)) (c : Row) :
    ‖symm (signI c) (site z (baseVert c)) - asC (localI c)‖ ≤ 2/(R:ℝ) := by
  let v := baseVert c
  have hr : |z (ix v) - (X v:ℝ)/K| ≤ 1/(R:ℝ) := hx _
  have hi : |height z v - (Y v:ℝ)/K| ≤ 1/(R:ℝ) := by
    by_cases h : v=0
    · simp [height, Y, h, rpos.le]
    · simpa [height,Y,h,x0] using hx (iy v)
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  change |z (ix v)-(X v:ℝ)/K| + |(signI c:ℝ)*height z v - ((signI c*Y v:ℤ):ℝ)/K| ≤ _
  have hsign : signI c = -1 ∨ signI c = 1 := by unfold signI; split <;> simp
  rcases hsign with h|h <;> simpa [h, neg_div, abs_swap_neg] using (add_le_add hr hi).trans_eq (show 1/(R:ℝ)+1/R=2/R by ring)

/-- The only row-wise assumption here is a bound on the *integer* local centre. -/
theorem chart_err {z : Row → ℝ} (hx : ∀ i, |z i - x0 i| ≤ 1/(R:ℝ)) (c : Row) (k : ℤ)
    (hk : -2 ≤ k ∧ k ≤ 2) (hsmall : |(localI c).1| ≤ K ∧ |(localI c).2| ≤ K) :
    ‖rot (2*k)*atom z c - asC (chartI k c)‖ ≤ 1000/(R:ℝ) := by
  let p := symm (signI c) (site z (baseVert c))
  let t := 2*k+sector (baseVert c)
  let s : ℤ := if t<0 then -1 else 1
  have hs : s = -1 ∨ s = 1 := by dsimp [s]; split <;> simp
  have rone : 1 ≤ (R:ℝ) := by exact_mod_cast (show 1 ≤ R by decide)
  have e0 : ‖p-asC (localI c)‖ ≤ 2/(R:ℝ) := local_err hx c
  have eC : ‖asC (localI c)‖ ≤ 2 := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    have h1 : |((localI c).1:ℝ)| ≤ (K:ℝ) := by exact_mod_cast hsmall.1
    have h2 : |((localI c).2:ℝ)| ≤ (K:ℝ) := by exact_mod_cast hsmall.2
    simp only [asC, abs_div, abs_of_pos kpos]
    rw [←add_div]; apply (div_le_iff₀ kpos).mpr; linarith
  have hp : ‖p‖ ≤ 4 := by
    have h := norm_sub_le_norm_sub_add_norm_sub p (asC (localI c)) 0
    simp at h
    have hh : 2/(R:ℝ) ≤ 2 := (div_le_iff₀ rpos).mpr (by linarith)
    linarith
  have hpow : ((t.natAbs:ℤ)*s) = t := by
    rw [Int.natCast_natAbs]; dsimp [s]; split_ifs with h
    · rw [abs_of_neg h]; ring
    · rw [abs_of_nonneg (le_of_not_gt h)]; ring
  have h5 : t.natAbs ≤ 5 := by
    have ht : -5 ≤ t ∧ t ≤ 5 := by
      dsimp [t]; rcases sector_cases (baseVert c) with h|h <;> omega
    have h : (t.natAbs:ℤ) ≤ 5 := by rw [Int.natCast_natAbs, abs_le]; exact ht
    exact_mod_cast h
  have hε : (ε t.natAbs:ℝ) ≤ 1000 := by
    have : ∀ i : Fin 6, ε i ≤ 1000 := by decide
    exact_mod_cast this ⟨t.natAbs, by omega⟩
  have bound := iter_err s hs p (localI c) hp e0 t.natAbs
  rw [←rot_pows, hpow] at bound
  change ‖rot (2*k)*(rot (sector (baseVert c))*p)-_‖ ≤ _
  rw [← mul_assoc, ←rot_sum]
  exact bound.trans (div_le_div_of_nonneg_right hε rpos.le)

end E97Core.Near
