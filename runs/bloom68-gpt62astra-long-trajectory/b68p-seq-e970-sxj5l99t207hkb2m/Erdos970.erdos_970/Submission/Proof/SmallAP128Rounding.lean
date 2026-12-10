import Submission.Proof.SmallAP128Perron

/-! Sum the scalar Perron error without evaluating a step at an integer.
The absolute error is uniform in the character; near the endpoint the
rounding bill is harmonic, not a term of size X for every integer. -/
namespace Erdos970.Research.SmallAP128
open Real Finset MeasureTheory Filter Kernel DirichletCharacter
open scoped ArithmeticFunction Topology Classical
noncomputable section

def halfCut (n : ℕ) : ℝ := n+1/2

theorem halfCut_harmonic {N : ℕ} (np : 0 < N) : ∑ n∈Ioc 0 (2*N+1), |halfCut N-n|⁻¹  ≤  4*(1+log (N+1:ℕ)) := by
  let f := fun n : ℕ => |halfCut N-n|⁻¹
  have lo : ∑ n∈Ioc 0 N,f n  ≤  2*(1+log (N+1:ℕ)) := by
    have eqn : ∑ n∈Ioc 0 N,f n=∑ i∈Ioc 0 N, ((i:ℝ)-1/2)⁻¹ := by
      apply sum_nbij' (fun n : ℕ => N+1-n) (fun n : ℕ => N+1-n)
      · intro n hn; simp only [mem_Ioc] at hn; exact mem_Ioc.mpr ⟨by omega,by omega⟩
      · intro n hn; simp only [mem_Ioc] at hn; exact mem_Ioc.mpr ⟨by omega,by omega⟩
      · intro n hn; simp only [mem_Ioc] at hn; omega
      · intro n hn; simp only [mem_Ioc] at hn; omega
      · intro n hn; have le := (mem_Ioc.mp hn).2; dsimp [f,halfCut]; rw [Nat.cast_sub (by omega)]; push_cast; rw [abs_of_nonneg (by linarith only [Nat.cast_le (α:=ℝ).mpr le] : 0 ≤ (N:ℝ)+1/2-n)]; congr 1; ring
    have cmp (M : ℕ) : ∑ i∈Ioc 0 M,((i:ℝ)-1/2)⁻¹ ≤ 2*(1+log M) := by
      calc _  ≤  ∑ i∈Ioc 0 M, 2*(i:ℝ)⁻¹ := sum_le_sum fun i hi => by have h := Nat.one_le_cast (α:=ℝ).mpr (mem_Ioc.mp hi).1; rw [←one_div,←div_eq_mul_inv,div_le_div_iff₀ (by linarith) (zero_lt_one.trans_le h)]; linarith
           _  ≤  _ := by rw [←mul_sum,show (∑ i∈Ioc 0 M,(i:ℝ)⁻¹)=(harmonic M:ℝ) by simp only [harmonic_eq_sum_Icc, Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,←Icc_add_one_left_eq_Ioc,zero_add]]; gcongr; exact harmonic_le_one_add_log _
    rw [eqn]; apply (cmp N).trans; gcongr; exact Nat.le_succ _
  have hi : ∑ n∈Ioc N (2*N+1),f n  ≤  2*(1+log (N+1:ℕ)) := by
    have eqn : ∑ n∈Ioc N (2*N+1),f n=∑ i∈Ioc 0 (N+1), ((i:ℝ)-1/2)⁻¹ := by
      apply sum_nbij' (fun n : ℕ => n-N) (fun i : ℕ => i+N)
      · intro n hn; simp only [mem_Ioc] at hn; exact mem_Ioc.mpr ⟨by omega,by omega⟩
      · intro n hn; simp only [mem_Ioc] at hn; exact mem_Ioc.mpr ⟨by omega,by omega⟩
      · intro n hn; simp only [mem_Ioc] at hn; omega
      · intro _ _; omega
      · intro n hn; have le := (mem_Ioc.mp hn).1; dsimp [f,halfCut]; rw [Nat.cast_sub le.le,abs_of_nonpos (by have := Nat.cast_le (α:=ℝ).mpr (Nat.succ_le_of_lt le); push_cast at this; linarith : (N:ℝ)+1/2-n ≤ 0)]; congr 1; ring
    rw [eqn]; calc _  ≤  ∑ i∈Ioc 0 (N+1),2*(i:ℝ)⁻¹ := sum_le_sum fun i hi => by have h := Nat.one_le_cast (α:=ℝ).mpr (mem_Ioc.mp hi).1; rw [←one_div,←div_eq_mul_inv,div_le_div_iff₀ (by linarith) (zero_lt_one.trans_le h)]; linarith
                  _  ≤  _ := by rw [←mul_sum,show (∑ i∈Ioc 0 (N+1),(i:ℝ)⁻¹)=(harmonic (N+1):ℝ) by simp only [harmonic_eq_sum_Icc, Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,←Icc_add_one_left_eq_Ioc,zero_add]]; gcongr; exact harmonic_le_one_add_log _
  have spl := sum_Ioc_consecutive f (Nat.zero_le N) (by omega : N ≤ 2*N+1); change (∑ n∈Ioc 0 _,f n) ≤ _; linarith only [lo,hi,spl]

/-- Far from the ratio one a constant suffices. Near it, compare the log
with the actual distance in integers via log t  ≤  t-1. -/
theorem log_distance_bill {x y : ℝ} (xp : 0 < x) (yp : 0 < y) (ne : x≠y) :
    1/|log (x/y)|  ≤  if x/2 ≤ y ∧ y ≤ 2*x then 2*x/|x-y| else 2 := by
  have lp : 0 < x/y := div_pos xp yp; have nz := (abs_pos.mpr (log_ne_zero_of_pos_of_ne_one lp (by simpa [div_eq_one_iff_eq yp.ne'] using ne)))
  by_cases le : x<y
  · have h := log_le_sub_one_of_pos lp; have ha := log_neg lp ((div_lt_one yp).mpr le)
    rw [abs_of_neg ha] at nz ⊢; split_ifs with c
    · rw [abs_of_neg (sub_neg.mpr le),div_le_div_iff₀ nz (by linarith)]
      have bound : y-x  ≤  (-log (x/y))*y := by have b := mul_le_mul_of_nonneg_right h yp.le; rw [sub_mul,div_mul_cancel₀ _ yp.ne',one_mul] at b; linarith only [b]
      linarith only [bound,mul_le_mul_of_nonneg_left c.2 (neg_nonneg.mpr ha.le)]
    · have big : 2*x<y := by by_contra! hy; exact c ⟨by linarith only [xp,le],hy⟩
      rw [div_le_iff₀ nz]; have rat : x/y ≤ 1/2 := (div_le_iff₀ yp).mpr (by linarith only [big]); linarith only [h,rat]
  · have yl := lt_of_le_of_ne (le_of_not_gt le) ne.symm; have ha := log_pos ((one_lt_div yp).mpr yl)
    have h := log_le_sub_one_of_pos (div_pos yp xp); rw [log_div yp.ne' xp.ne',←neg_sub,←log_div xp.ne' yp.ne'] at h
    rw [abs_of_pos ha] at nz ⊢; split_ifs with c
    · rw [abs_of_pos (sub_pos.mpr yl),div_le_div_iff₀ nz (sub_pos.mpr yl)]; have b := mul_le_mul_of_nonneg_right h xp.le; rw [sub_mul,div_mul_cancel₀ _ xp.ne',one_mul] at b; nlinarith only [b,mul_nonneg ha.le xp.le]
    · have sm : y<x/2 := by by_contra! hy; exact c ⟨hy,by linarith only [xp,yl]⟩
      rw [div_le_iff₀ nz]; have rat : y/x ≤ 1/2 := (div_le_iff₀ xp).mpr (by linarith only [sm]); linarith only [h,rat]

/-- Absolute Mangoldt series cost on c=1+h, with a uniform explicit elementary
majorant for 0 < h ≤ 1 (including the omitted n=0 term). -/
theorem mangoldt_right_bill {q : ℕ} (χ : DirichletCharacter ℂ q) {h : ℝ} (hp : 0 < h) (hu : h ≤ 1) :
    ∑' n, ‖LSeries.term (lambdaChar χ) ((1+h:ℝ):ℂ) n‖  ≤  6/h^2 := by
  let c := 1+h/2; have cp : 1 < c := by dsimp [c]; linarith
  let z := (1:DirichletCharacter ℂ 1)
  have bound := right_absolute_cap z cp
  have raw := z.LSeriesSummable_of_one_lt_re (s:=(c:ℂ)) cp
  have nn (n : ℕ) : LSeries.term (fun n : ℕ => z n) (c:ℂ) n = ((if n=0 then 0 else (n:ℝ)^(-c):ℝ):ℂ) := by
    by_cases nz : n=0
    · simp [nz]
    · rw [LSeries.term_of_ne_zero nz]; simp [MulChar.one_apply (R':=ℂ) (isUnit_of_subsingleton (n:ZMod 1)),z,nz,Complex.ofReal_cpow,one_div,Complex.cpow_neg]
  have approx := z.LFunction_eq_LSeries (s:=(c:ℂ)) cp
  rw [LSeries] at approx; simp_rw [nn] at approx; rw [←Complex.ofReal_tsum] at approx
  rw [approx,Complex.norm_real,Real.norm_of_nonneg (tsum_nonneg (fun n => by positivity))] at bound
  change _ ≤  1+1/(c-1) at bound
  have sum : Summable fun n : ℕ => if n=0 then (0:ℝ) else (n:ℝ)^(-c) := by
    apply (Complex.summable_ofReal).mp; exact raw.congr nn
  have cmp (n : ℕ) : ‖LSeries.term (lambdaChar χ) ((1+h:ℝ):ℂ) n‖  ≤  (2/h)*(if n=0 then 0 else (n:ℝ)^(-c)) := by
    by_cases nz : n=0
    · simp [nz]
    · have nr := Nat.cast_pos (α:=ℝ).mpr (Nat.pos_of_ne_zero nz)
      rw [LSeries.norm_term_eq,if_neg nz,if_neg nz,Complex.ofReal_re,lambdaChar,norm_mul,Complex.norm_real,Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      apply (div_le_div_of_nonneg_right ((mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)).trans (ArithmeticFunction.vonMangoldt_le_log.trans (log_le_rpow_div nr.le (half_pos hp)))) (rpow_nonneg nr.le _)).trans_eq
      rw [show 1+h=h/2+c by dsimp [c]; ring,rpow_add nr,rpow_neg nr.le]; field_simp
  have st := χ.LSeriesSummable_twist_vonMangoldt (s:=((1+h:ℝ):ℂ)) (by simp; linarith)
  have t := Summable.tsum_le_tsum cmp (st.norm) (sum.mul_left (2/h)); rw [tsum_mul_left] at t
  apply t.trans; apply (mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ 2/h)).trans
  dsimp [c]; rw [show 1+h/2-1=h/2 by ring]; field_simp; linarith

end
end Erdos970.Research.SmallAP128
