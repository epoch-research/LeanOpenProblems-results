import Submission.Proof.SmallAP128Landau

/-! A quantitative real-axis alternative. Smallness at `s=1` forces a zero
of the *ordered real Dirichlet sum* in a prescribed interval left of 1.
The proof never infers a zero just from the size of the value at 1. -/
namespace Erdos970.Research.SmallAP128
open Real Finset DirichletCharacter Filter
open scoped Classical Topology ComplexOrder
noncomputable section

private theorem test_scale {d : ℝ} (dp : 0 < d) (du : d  ≤  1/32) :
    ∀ᶠ q : ℕ in atTop, ∀ χ : DirichletCharacter ℂ q, ∀ [NeZero q], χ≠1 →
      let M := q^4; let X := M^4; let s := 1-d; let Z := scalarZ s; let A := (X:ℝ)^d/d
      ‖hyper (periodTerm χ s) (fun j => (pweight s j:ℂ)) X-((A:ℂ)*χ.LFunction 1+(Z:ℂ)*orderedL χ s)‖  ≤  1/2 := by
  have ds : d < 1 := by linarith only [du]
  let s := 1-d; have sp : 0 < s := sub_pos.mpr ds
  have Z := scalarZ_abs dp ds
  have ll (q : ℕ) : log ((q^4)^4:ℕ)=16*log q := by push_cast; rw [log_pow,log_pow]; ring
  filter_upwards [eventually_gt_atTop (0:ℕ),tendsto_natCast_atTop_atTop.eventually_ge_atTop (1000+100/d:ℝ)] with q qp big
  intro χ hq nt; let M := q^4; let X := M^4
  have i : 1  ≤  (q:ℝ) := Nat.one_le_cast.mpr qp; have p : (0:ℝ) < q := Nat.cast_pos.mpr qp
  have mp : 0 < M := pow_pos qp _; have mx : M ≤ X := Nat.le_self_pow (by decide : 4≠0) M
  have D := landau_error (d:=d) χ nt dp ds mp mx
  let A := (X:ℝ)^d/d
  let rm := ((M+1:ℕ):ℝ)^(-s)*(2*q)
  have to_pow (h : ℝ) (k : ℕ) : ((q^k:ℕ):ℝ)^h=(q:ℝ)^((k:ℝ)*h) := by rw [Nat.cast_pow,←rpow_natCast_mul (Nat.cast_nonneg _)]
  have Xq : (X:ℝ)=(q:ℝ)^16 := by dsimp [X,M]; push_cast; ring
  have A0 : (X:ℝ)^d  ≤  q := by rw [Xq,←rpow_natCast_mul p.le]; exact (rpow_le_rpow_of_exponent_le i (by linarith only [du] : (16:ℝ)*d ≤ 1)).trans_eq (rpow_one _)
  have ss : scalarSum s X ≤ 17*(q:ℝ)^(3/2:ℝ) := by
    have hh := scalar_upper dp (mp.trans_le mx); change scalarSum s X ≤ _ at hh
    apply hh.trans; apply (mul_le_mul (show (X:ℝ)^d ≤ (q:ℝ)^(1/2:ℝ) by rw [Xq,←rpow_natCast_mul p.le]; gcongr; norm_num; linarith only [du]) (d:=17*(q:ℝ)) _ (by positivity) (by positivity)).trans_eq (by rw [show (3/2:ℝ)=1/2+1 by norm_num,rpow_add p,rpow_one]; ring)
    dsimp only [X,M]; rw [ll q]; linarith only [i,log_le_sub_one_of_pos p]
  have tail0 : rm  ≤  2*(q:ℝ)^(-4*s+1) := by
    have ne := rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr mp) (Nat.cast_le.mpr (Nat.le_succ M)) (neg_nonpos.mpr sp.le)
    apply (mul_le_mul_of_nonneg_right ne (by positivity : 0 ≤ 2*(q:ℝ))).trans_eq
    rw [show (M:ℝ)^(-s)=(q:ℝ)^((4:ℝ)*(-s)) from to_pow _ 4, rpow_add p,rpow_one,show (4:ℝ)*(-s)= -4*s by ring]; ring
  have comp {a : ℝ} (le : a  ≤  -(1:ℝ)) : (q:ℝ)^a ≤ 1/q := (rpow_le_rpow_of_exponent_le i le).trans_eq (by rw [rpow_neg_one,one_div])
  have t1 : scalarSum s X*rm ≤ 34/(q:ℝ) := by
    apply (mul_le_mul ss tail0 (by dsimp [rm]; positivity) (by positivity)).trans
    calc _ = 34*(q:ℝ)^(5/2-4*s) := by rw [show (5/2:ℝ)-4*s=3/2+(-4*s+1) by ring,rpow_add p (3/2:ℝ) (-4*s+1)]; ring
         _  ≤  _ := by have c := comp (a:=5/2-4*s) (by dsimp only [s]; linarith only [du]); exact (mul_le_mul_of_nonneg_left c (by norm_num : (0:ℝ)≤34)).trans_eq (by ring)
  have cut : X/M=q^12 := by
    dsimp [X,M]; rw [show (q^4)^4=q^12*q^4 by ring,Nat.mul_div_cancel _ mp]
  have t2 : 2*(M:ℝ)*((X/M:ℕ):ℝ)^(-s) ≤ 2/(q:ℝ) := by
    rw [cut,to_pow,show (M:ℝ)=(q:ℝ)^4 by simp [M],←rpow_natCast (x:=(q:ℝ)) (n:=4),mul_assoc,←rpow_add p]
    have c := comp (a:=4+(12:ℝ)*(-s)) (by dsimp only [s]; linarith only [du]); push_cast; exact (mul_le_mul_of_nonneg_left c (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)
  have t3 : A*(2*q/(M+1:ℕ)) ≤ 2/d/(q:ℝ) := by
    have u : 2*(q:ℝ)/(M+1:ℕ) ≤ 2*q/(q:ℝ)^4 := by gcongr; simp [M]
    apply (mul_le_mul (div_le_div_of_nonneg_right A0 dp.le) u (by positivity) (by positivity)).trans
    apply (le_div_iff₀ p).mpr
    have h3 : (q:ℝ)^3 ≤ (q:ℝ)^4 := pow_le_pow_right₀ i (by decide)
    field_simp; nlinarith only [h3,i]
  have t4 : |scalarZ s| *rm ≤ 4/d/(q:ℝ) := by
    apply (mul_le_mul Z tail0 (by dsimp [rm]; positivity) (by positivity)).trans
    have c := comp (a:= -4*s+1) (by dsimp [s]; linarith only [du]); calc
      _  ≤  (2/d)*(2*(1/(q:ℝ))) := by gcongr
      _ = _ := by ring
  have cap : 34/(q:ℝ)+2/q+2/d/q+4/d/q ≤ 1/2 := by
    rw [←add_div,←add_div,←add_div,div_le_iff₀ p]; ring_nf at big ⊢; linarith only [big,one_div_nonneg.mpr dp.le]
  dsimp only at D ⊢; apply D.trans; change scalarSum s X*rm+2*(M:ℝ)*_+A*_+|scalarZ s| *rm ≤ _
  linarith only [t1,t2,t3,t4,cap]

/-- In the small-value case the leftward test is genuinely of the opposite sign. -/
theorem landau_left_negative {d : ℝ} (dp : 0 < d) (du : d ≤ 1/32) :
    ∀ᶠ q : ℕ in atTop, ∀ [NeZero q], ∀ χ : DirichletCharacter ℂ q, χ≠1 → χ^2=1 →
      ‖χ.LFunction 1‖ < d/(4*(q:ℝ)^(16*d)) → (orderedL χ (1-d)).re < 0 := by
  filter_upwards [test_scale dp du,eventually_gt_atTop (0:ℕ)] with q cal qp
  intro hq χ nt quad small
  let M := q^4; let X := M^4; let s := 1-d; let Z := scalarZ s; let A := (X:ℝ)^d/d
  let H := hyper (periodTerm χ s) (fun j => (pweight s j:ℂ)) X
  have pos : 1 ≤ H.re := landau_positive χ quad s (pow_pos (pow_pos qp _) _)
  have approx := cal χ nt; change ‖H-((A:ℂ)*χ.LFunction 1+(Z:ℂ)*orderedL χ s)‖ ≤ 1/2 at approx
  have Ar : A=(q:ℝ)^(16*d)/d := by dsimp only [A]; rw [show (X:ℝ)=(q:ℝ)^16 by dsimp [X,M]; push_cast; ring,←rpow_natCast_mul (Nat.cast_nonneg _) 16]; norm_num
  have u : A*(χ.LFunction 1).re < 1/4 := by
    have qq := rpow_pos_of_pos (Nat.cast_pos.mpr qp : (0:ℝ) < q) (16*d)
    rw [Ar]; apply (mul_lt_mul_of_pos_left ((Complex.re_le_norm _).trans_lt small) (div_pos qq dp)).trans_eq; field_simp
  have sp : 0 < s := by dsimp [s]; linarith only [du]
  have zp : Z ≤ 0 := (scalarZ_spec sp (by dsimp [s]; linarith only [dp])).1.trans (by dsimp only [s]; rw [sub_sub_cancel]; linarith only [(le_div_iff₀ dp).mpr (show 1*d ≤ 1 by linarith only [du])])
  have e := (Complex.re_le_norm _).trans approx; simp only [Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at e
  exact lt_of_not_ge fun bad => by linarith only [mul_nonpos_of_nonpos_of_nonneg zp bad,pos,e,u]

end
end Erdos970.Research.SmallAP128
