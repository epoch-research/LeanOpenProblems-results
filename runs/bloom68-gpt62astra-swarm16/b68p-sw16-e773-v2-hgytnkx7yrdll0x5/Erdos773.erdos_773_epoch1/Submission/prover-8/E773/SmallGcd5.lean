import Submission.E773.CombMultiplicity5
import Submission.E773.ShiftGeom5

/-! Four shifted/conjugated periodic inverse Fourier tails on an actual signed interval. -/
noncomputable section
namespace E773.SmallGcd5
open Finset Complex
open scoped ComplexConjugate
open E773.CombMultiplicity5 E773.ShiftGeom5

private lemma e_add (s t : ℝ) : e (s+t) = e s * e t := by
  simp [e,mul_add, add_mul, Complex.exp_add]
private lemma e_neg (t : ℝ) : e (-t) = conj (e t) := by
  rw [e,e,← Complex.exp_conj,map_mul,conj_ofReal,conj_I]; congr 1; push_cast; ring
private lemma prod_e {ι : Type*} (T : Finset ι) (f : ι → ℝ) : (∏ i ∈ T, e (f i)) = e (∑ i ∈ T, f i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [e]
  | insert i T hi ih => simp [hi,ih,e_add]

private lemma eq_nat_fin {q : ℕ} [NeZero q] (i : Fin q) : ZMod.finEquiv q i = (i.val:ZMod q) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  exact (ZMod.natCast_zmod_val (n:=k+1) i).symm

private lemma char_eval (q : ℕ) [NeZero q] (j : ℕ) (x : ℤ) :
    ZMod.stdAddChar ((j:ZMod q) * (x:ZMod q)) = e (((j:ℝ)/q) * x) := by
  have h : (j:ZMod q)*(x:ZMod q) = (((j:ℤ)*x:ℤ):ZMod q) := by push_cast; rfl
  rw [h,ZMod.stdAddChar_coe,e]; congr 1; push_cast; ring

/-- Conjugate an actual table value when the flag is set. -/
def maybeConj (b : Bool) (z : ℂ) : ℂ := if b then conj z else z

/-- The scalar coefficients, already reflected on the un-conjugated legs, for a
positive-frequency expansion of each shifted, possibly conjugated DFT. -/
def weights {q : ℕ} (A : ZMod q → ℂ) (flip : Bool) (d : ℤ) (j : Fin q) : ℂ :=
  (if flip then conj (A (j.val:ZMod q)) else A (-(j.val:ZMod q))) * e (((j.val:ℝ)/q)*d)

lemma weights_bound {q : ℕ} (A : ZMod q → ℂ) (flip : Bool) (d : ℤ) {s : ℝ}
    (h : ∀j, ‖A j‖ ≤ s) (j : Fin q) : ‖weights A flip d j‖ ≤ s := by
  cases flip <;> simpa only [weights,Bool.false_eq_true,if_false,if_true,norm_mul, Complex.norm_conj,
    show ‖e (((j.val:ℝ)/q)*d)‖ = 1 from Complex.norm_exp_ofReal_mul_I _,mul_one] using h _

lemma shifted_dft_expand {q : ℕ} [NeZero q] (A : ZMod q → ℂ) (flip : Bool) (d x : ℤ) :
    maybeConj flip (ZMod.dft A ((x+d:ℤ):ZMod q)) =
      ∑ j : Fin q, weights A flip d j * e (((j.val:ℝ)/q) * x) := by
  cases flip
  · simp only [maybeConj, Bool.false_eq_true, if_false,ZMod.dft_apply,smul_eq_mul]
    symm
    apply Fintype.sum_equiv ((ZMod.finEquiv q).toEquiv.trans (Equiv.neg _)) _ _
    intro j
    simp only [Equiv.trans_apply,Equiv.neg_apply,RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv,
      eq_nat_fin,weights,Bool.false_eq_true,if_false,neg_mul,neg_neg,char_eval]
    rw [Int.cast_add,mul_add,e_add]; ring
  · simp only [maybeConj, if_true,ZMod.dft_apply,smul_eq_mul,map_sum,map_mul]
    symm
    apply Fintype.sum_equiv (ZMod.finEquiv q).toEquiv _ _
    intro j
    simp only [RingEquiv.toEquiv_eq_coe,RingEquiv.coe_toEquiv,eq_nat_fin,weights,if_true]
    have h : (-(j.val:ZMod q)*((x+d:ℤ):ZMod q)) = (j.val:ZMod q)*((- (x+d):ℤ):ZMod q) := by push_cast; ring
    rw [← neg_mul,h,char_eval,← e_neg]
    push_cast; rw [show -((j.val:ℝ)/q * -(x + d)) = ((j.val:ℝ)/q)*x+((j.val:ℝ)/q)*d by ring,e_add]; ring

/-- Direct physical oscillatory sum; `V` can consist of the DFTs of arbitrary
truncation tails (the input coefficients are required only to be `s`-small). -/
theorem icc_dft_prod_le (q : Fin 4 → ℕ) [∀i, NeZero (q i)]
    (A : ∀i,ZMod (q i) → ℂ) (flip : Fin 4 → Bool) (d : Fin 4 → ℤ) (θ : ℝ) (lo hi : ℤ)
    {D s : ℝ} (hg : ∀ i j, i ≠ j → ((q i).gcd (q j):ℝ) ≤ D) (hs : ∀ i j, ‖A i j‖ ≤ s) :
    ‖∑ x ∈ Icc lo hi, e (θ*(x:ℝ)) * ∏ i, maybeConj (flip i) (ZMod.dft (A i) ((x+d i:ℤ):ZMod (q i)))‖ ≤
      D^6*s^4*(((Icc lo hi).card:ℝ)+(Q q:ℝ)^2) := by
  let w := fun (i : Fin 4) => weights (A i) (flip i) (d i)
  let L := (Icc lo hi).card
  have hI : Ico lo (lo+(L:ℤ)) = Icc lo hi := by ext x; simp only [mem_Ico,mem_Icc,L,Int.card_Icc]; omega
  let K := fun t : ℝ => intervalSum lo L (θ + t)
  have hK : Function.Periodic K 1 := (intervalSum_periodic lo L).const_add θ
  have hlin (u : ∀i, Fin (q i)) : (∑ x ∈ Icc lo hi,
      e (θ*(x:ℝ)) * ∏ i, (w i (u i) * e ((((u i).val:ℝ)/q i)*(x:ℝ)))) =
      (∏ i, w i (u i)) * K (∑ i, ((u i).val:ℝ)/q i) := by
    simp only [K,intervalSum,hI,Finset.mul_sum, prod_mul_distrib, prod_e,← sum_mul]
    refine sum_congr rfl fun x _ => ?_; rw [add_mul,e_add]; ring
  have hq : ∀ i, 0 < q i := fun i => NeZero.pos _
  simp_rw [shifted_dft_expand, Fintype.prod_sum, Finset.mul_sum]
  change ‖∑ x ∈ Icc lo hi, ∑ u : (∀i,Fin (q i)), e (θ*(x:ℝ)) * ∏ i, (w i (u i) * e _)‖ ≤ _
  rw [sum_comm]
  simp_rw [hlin,periodic_sum_div q hq hK]
  refine (norm_four_tail_sum_le q hq hg w (fun i => weights_bound (A i) (flip i) (d i) (hs i))
      (fun r => K ((r.val:ℝ)/(Q q:ℝ)))).trans ?_
  exact mul_le_mul_of_nonneg_left (sum_norm_shifted_geom_le (Q q) (Q_pos q hq) θ lo L) (by positivity)

/-- Arbitrary physical tables with small *normalized* Fourier coefficients. -/
theorem icc_table_prod_le (q : Fin 4 → ℕ) [∀i, NeZero (q i)]
    (R : ∀i,ZMod (q i) → ℂ) (flip : Fin 4 → Bool) (d : Fin 4 → ℤ) (θ : ℝ) (lo hi : ℤ)
    {D s : ℝ} (hg : ∀ i j, i ≠ j → ((q i).gcd (q j):ℝ) ≤ D)
    (hs : ∀ i j, ‖ZMod.dft.symm (R i) j‖ ≤ s) :
    ‖∑ x ∈ Icc lo hi, e (θ*(x:ℝ)) * ∏ i, maybeConj (flip i) (R i ((x+d i:ℤ):ZMod (q i)))‖ ≤
      D^6*s^4*(((Icc lo hi).card:ℝ)+(Q q:ℝ)^2) := by
  simpa only [LinearEquiv.apply_symm_apply] using icc_dft_prod_le q (fun i => ZMod.dft.symm (R i)) flip d θ lo hi hg hs

/-- Literal four-slot cycle, with the first and fourth entries conjugated and the
second and fourth translated. Only the four indicated physical spectra need be small. -/
theorem icc_cycle_le {κ : Type*} (q : κ → ℕ) [∀h, NeZero (q h)] (R : ∀h, ZMod (q h) → ℂ)
    (t : Fin 4 → κ) (shift lo hi : ℤ) (θ : ℝ) {D s : ℝ}
    (hg : ∀ i j, i ≠ j → ((q (t i)).gcd (q (t j)):ℝ) ≤ D)
    (hs : ∀ i j, ‖ZMod.dft.symm (R (t i)) j‖ ≤ s) :
    ‖∑ x ∈ Icc lo hi, e (θ*(x:ℝ)) * conj (R (t 0) x) * R (t 1) (x+shift:ℤ) *
      R (t 2) x * conj (R (t 3) (x+shift:ℤ))‖ ≤
      D^6*s^4*(((Icc lo hi).card:ℝ)+(Q (fun i => q (t i)):ℝ)^2) := by
  have H := icc_table_prod_le (fun i => q (t i)) (fun i => R (t i)) ![true,false,false,true]
    ![(0:ℤ),shift,0,shift] θ lo hi hg hs
  simpa only [Fin.prod_univ_four, Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons,maybeConj,if_true,Bool.false_eq_true,if_false,add_zero,mul_assoc] using H

/-- An interval of length at most 2N+1 and product period squared at most N. -/
theorem icc_cycle_threeN {κ : Type*} (q : κ → ℕ) [∀h, NeZero (q h)] (R : ∀h, ZMod (q h) → ℂ)
    (t : Fin 4 → κ) (shift lo hi : ℤ) (θ : ℝ) (N : ℕ) {D s : ℝ}
    (hg : ∀ i j, i ≠ j → ((q (t i)).gcd (q (t j)):ℝ) ≤ D)
    (hs : ∀ i j, ‖ZMod.dft.symm (R (t i)) j‖ ≤ s)
    (hlen : (Icc lo hi).card ≤ 2*N+1) (hperiod : (∏ i, q (t i))^2 ≤ N) :
    ‖∑ x ∈ Icc lo hi, e (θ*(x:ℝ)) * conj (R (t 0) x) * R (t 1) (x+shift:ℤ) *
      R (t 2) x * conj (R (t 3) (x+shift:ℤ))‖ ≤ D^6*s^4*(3*(N:ℝ)+1) := by
  have hQ : Q (fun i => q (t i)) ≤ ∏ i, q (t i) := Nat.le_of_dvd
    (Finset.prod_pos fun i _ => NeZero.pos (q (t i))) (Finset.lcm_dvd_prod ..)
  refine (icc_cycle_le q R t shift lo hi θ hg hs).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hQ2 := (Nat.pow_le_pow_left hQ 2).trans hperiod
  exact_mod_cast (show (Icc lo hi).card + (Q fun i => q (t i))^2 ≤ 3*N+1 by omega)

end E773.SmallGcd5
