import Submission.Proof.IntervalBrun18
import Submission.Proof.VolumeFrom10

/-! A three-term medium-prime correction over a dense arbitrary-phase small-prime sieve. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Brun18
namespace SparseCore
open Finset
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
noncomputable section
variable {α : Type*} [DecidableEq α]

lemma esOne (A : Finset α) (u : α → ℝ) : es A u 1 = ∑ p∈A, u p := by
  induction A using Finset.induction_on with
  | empty => simp [es]
  | @insert p A hp ih =>
    rw [es_insert hp u 0, es_zero, ih, sum_insert hp]; ring

lemma esTwo (A : Finset α) (u : α → ℝ) :
    2*es A u 2 = (∑ p∈A,u p)^2 - ∑ p∈A, (u p)^2 := by
  induction A using Finset.induction_on with
  | empty => simp [es]
  | @insert p A hp ih =>
    rw [es_insert hp u 1, esOne, sum_insert hp, sum_insert hp]; linarith only [ih]

lemma esThree (A : Finset α) (u : α → ℝ) (h : ∀ p∈A, 0 ≤ u p) :
    3*es A u 3 ≤ (∑ p∈A,u p) * es A u 2 := by
  induction A using Finset.induction_on with
  | empty => simp [es]
  | @insert p A hp ih =>
    have hup := h p (mem_insert_self ..)
    have hu := fun q (hq:q∈A) ↦ h q (mem_insert_of_mem hq)
    have h2 : 2*es A u 2 ≤ (∑p∈A,u p)^2 := by
      rw [esTwo]; linarith [sum_nonneg (s:=A) (f:=fun q ↦ (u q)^2) fun q _ ↦ sq_nonneg _]
    rw [es_insert hp u 2, es_insert hp u 1, esOne, sum_insert hp]
    nlinarith only [ih hu, mul_le_mul_of_nonneg_left h2 hup,
      mul_nonneg (sq_nonneg (u p)) (sum_nonneg hu)]

lemma cut_succ (A : Finset α) (u : α → ℝ) (j : ℕ) :
    cut A u (j+1) = cut A u j + (-1:ℝ)^j * es A u j := by
  simp only [cut, es, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun T _ ↦ ?_
  split_ifs <;> simp_all <;> omega

lemma lower3 (A : Finset α) (u : α → ℝ) (hu : ∀ p∈A, u p ∈ Set.Icc 0 1) :
    1 - es A u 1 + es A u 2 - es A u 3 ≤ vol A u := by
  have h := (abs_le.mp (abs_vol_sub_cut hu 3)).1
  rw [cut_succ A u 2,cut_succ A u 1,cut_succ A u 0] at h
  simp only [cut_zero,es_zero,pow_zero,pow_one,one_mul,zero_add] at h
  norm_num at h
  linarith only [h]

lemma lower1 (A : Finset α) (u : α → ℝ) (hu : ∀ p∈A, u p ∈ Set.Icc 0 1) :
    1 - es A u 1 ≤ vol A u := by
  have h := (abs_le.mp (abs_vol_sub_cut hu 1)).1
  rw [cut_succ A u 0] at h
  simp only [cut_zero,es_zero,pow_zero,one_mul,zero_add] at h
  linarith only [h]

lemma point_lower {A B : Finset α} (hAB : Disjoint A B) (u : α → ℝ)
    (hu : ∀ p∈A∪B, u p ∈ Set.Icc 0 1) :
    1 - es A u 1 + es A u 2 - es A u 3 - es B u 1 ≤ vol (A∪B) u := by
  have hA := fun p (hp:p∈A) ↦ hu p (mem_union_left B hp)
  have hB := fun p (hp:p∈B) ↦ hu p (mem_union_right A hp)
  have va := vol_nonneg fun p hp ↦ (hA p hp).2
  have va' := vol_le_one hA
  have vs := vol_le_one hB
  rw [vol,prod_union hAB]; change _ ≤ vol A u * vol B u
  nlinarith only [lower3 A u hA,lower1 B u hB,mul_nonneg (sub_nonneg.mpr va') (sub_nonneg.mpr vs)]

lemma esPc (A : Finset α) (u : α → ℝ) (j : ℕ) : es A u j =
    ∑ T∈A.powersetCard j, ∏ p∈T,u p := by rw [powersetCard_eq_filter,sum_filter]; rfl

lemma es_bound_sum {A : Finset α} (u : α → ℝ) (hu : ∀ p∈A, 0≤u p)
    (hsum : (∑ p∈A, u p) ≤ 2) (j : ℕ) : es A u j ≤ 9 := by
  calc
    _ ≤ ∑ T∈A.powerset, ∏ p∈T,u p := by
      simp only [es]; apply sum_le_sum; intro T ht
      split_ifs <;> first | rfl | exact prod_nonneg fun p hp ↦ hu p (mem_powerset.mp ht hp)
    _ ≤ Real.exp 2 := by
      rw [←prod_one_add]; exact (prod_one_add_le_exp hu).trans (Real.exp_le_exp.mpr hsum)
    _ ≤ 9 := by
      have he : Real.exp 2 = Real.exp 1 ^ 2 := by convert Real.exp_nat_mul 1 2 using 2 <;> norm_num
      rw [he]; nlinarith [Real.exp_one_lt_three,Real.exp_pos 1]

/-- Conditional elementary-symmetric moment of a block over the small-core survivors. -/
def actual (a : ℤ) (H : ℕ) (S A : Finset ℕ) (j : ℕ) : ℝ :=
  ∑ x∈Ico a (a+H), val x 1 S * es A (hit x) j

lemma actual_eq (a : ℤ) (H : ℕ) (S A : Finset ℕ) (hA : ∀ p∈A,p.Prime) (j : ℕ) :
    actual a H S A j = ∑ T∈A.powersetCard j, obs a H (∏ p∈T,p) S := by
  simp only [actual, esPc, mul_sum]; rw [sum_comm]
  apply sum_congr rfl
  intro T hT
  simpa using moment_eq a H 1 S T (fun p hp ↦ hA p ((mem_powersetCard.mp hT).1 hp)) (by simp)

lemma actual_err (a : ℤ) (H b : ℕ) {S A : Finset ℕ} (hb : 0<b)
    (hS : ∀ p∈S, p.Prime ∧ p≤b) (hA : ∀ p∈A,p.Prime) (hSA : Disjoint S A) (j : ℕ) :
    |actual a H S A j - (H:ℝ)*vol S recp*es A recp j| ≤
    (H:ℝ)*vol S recp*relerr 1*es A recp j + (A.card:ℝ)^j*cost b 1 := by
  rw [actual_eq a H S A hA j, esPc]
  simp only [mul_sum, ←sum_sub_distrib]
  calc
    _ ≤ ∑ T∈A.powersetCard j, |obs a H (∏p∈T,p) S - (H:ℝ)*vol S recp*(∏p∈T,recp p)| :=
      abs_sum_le_sum_abs ..
    _ ≤ ∑ T∈A.powersetCard j, ((H:ℝ)*vol S recp*relerr 1*(∏p∈T, recp p) + cost b 1) := by
      apply sum_le_sum; intro T ht
      have hT := (mem_powersetCard.mp ht).1
      have hp := fun p hp ↦ hA p (hT hp)
      have hmod : (∏p∈T,p) ≠ 0 := ne_of_gt (prod_pos fun p hg ↦ (hp p hg).pos)
      have hcop : ∀ p∈S, p.Coprime (∏q∈T,q) := fun p hg ↦ Nat.Coprime.prod_right fun q hq ↦
        (Nat.coprime_primes (hS p hg).1 (hp q hq)).mpr (by rintro rfl; exact disjoint_left.mp hSA hg (hT hq))
      have h := fundamental a H b 1 hb S hS _ hmod hcop
      have hid : ((H:ℝ)/(∏p∈T,p : ℕ))*vol S recp = (H:ℝ)*vol S recp*(∏p∈T,recp p) := by
        simp only [Nat.cast_prod, div_eq_mul_inv, Finset.prod_inv_distrib,recp]; ring
      rw [hid] at h
      calc _ ≤ _ := h
           _ = _ := by ring
    _ ≤ _ := by
      simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_powersetCard]
      apply add_le_add le_rfl
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow A.card j) (by unfold cost; positivity)

/-- The one-sided transfer on actual interval rows. -/
lemma actual_lower (a : ℤ) (H : ℕ) (S A B : Finset ℕ) (hab : Disjoint A B) :
    actual a H S A 0 - actual a H S A 1 + actual a H S A 2 - actual a H S A 3 - actual a H S B 1
      ≤ obs a H 1 (S ∪ (A ∪ B)) := by
  rw [←obs_union]; unfold actual
  rw [←sum_sub_distrib, ←sum_add_distrib, ←sum_sub_distrib, ←sum_sub_distrib]
  refine sum_le_sum fun x hx ↦ ?_
  simp only [es_zero, ←mul_sub, ←mul_add]
  exact mul_le_mul_of_nonneg_left (point_lower hab _ (fun p _ ↦ by unfold hit; split_ifs <;> norm_num))
    (by unfold val; split_ifs <;> norm_num)

lemma model_margin (A B : Finset ℕ) (hA0 : ∀ p∈A, recp p ≤ 1/100)
    (htot : es A recp 1 + es B recp 1 ≤ 101/100) (hB : es B recp 1 ≤ 2/3) :
    1/100 ≤ 1 - es A recp 1 + es A recp 2 - es A recp 3 - es B recp 1 := by
  have hp0 (p : ℕ) : 0 ≤ recp p := by unfold recp; positivity
  have e2 := es_nonneg (P:=A) (fun p _ ↦ hp0 p) 2
  have eB := es_nonneg (P:=B) (fun p _ ↦ hp0 p) 1
  have mA : es A recp 1 ≤ 101/100 := by linarith only [htot,eB]
  have h3 := esThree A recp fun p _ ↦ hp0 p
  rw [←esOne] at h3
  have h3' : es A recp 3 ≤ es A recp 2 / 2 := by
    nlinarith only [h3,mul_nonneg (sub_nonneg.mpr mA) e2,e2]
  by_cases hl : es A recp 1 + es B recp 1 ≤ 99/100
  · linarith only [hl,h3',e2]
  have h1 : 31/100 ≤ es A recp 1 := by linarith only [hl,hB]
  have hs : (∑p∈A,(recp p)^2) ≤ (1/100) * es A recp 1 := by
    rw [esOne, mul_sum]; exact sum_le_sum fun p hp ↦ by
      simpa only [sq] using mul_le_mul_of_nonneg_right (hA0 p hp) (hp0 p)
  have ht := esTwo A recp
  rw [←esOne] at ht
  have he2 : 4/100 ≤ es A recp 2 := by
    nlinarith only [ht,hs,mA,mul_self_le_mul_self (show (0:ℝ) ≤ 31/100 by norm_num) h1]
  linarith only [he2,h3',htot]

/-- An arbitrary small-prime core, three-term middle correction, and first-order large tail.
For example with `b=K`, `A.card ≤ K^550`, `B.card ≤ K^1000`, the size condition uses
only `H ≫ K^1844`.  No upper bound on the reciprocal mass of the core is required. -/
theorem dense_core_escape (a : ℤ) (H b : ℕ) (S A B : Finset ℕ) (hb : 0<b)
    (hS : ∀ p∈S,p.Prime ∧ p≤b) (hA : ∀ p∈A,p.Prime ∧ 100≤p) (hB : ∀ p∈B,p.Prime)
    (hSA : Disjoint S A) (hSB : Disjoint S B) (hAB : Disjoint A B)
    (htot : (∑p∈A,recp p) + (∑p∈B,recp p) ≤ 101/100) (hBsum : (∑p∈B,recp p) ≤ 2/3)
    (hlen : 1000 * (S.card+1) * ((A.card+1)^3+B.card+1) * b^192 < H) :
    ∃ x∈Ico a (a+H), ∀ p∈S∪(A∪B), ¬p∣x.natAbs := by
  have A0 : ∀ p∈A, 0≤recp p := fun p _ ↦ by unfold recp; positivity
  have B0 : ∀ p∈B, 0≤recp p := fun p _ ↦ by unfold recp; positivity
  let M : ℝ := H*vol S recp
  let E := cost b 1
  have hM : 0≤M := mul_nonneg (by positivity) (vol_nonneg fun p hp ↦
    le_trans (recp_small (hS p hp).1).2 (by norm_num))
  have hE : 0≤E := by dsimp [E,cost]; positivity
  have hmargin := model_margin A B (fun p hp ↦ by unfold recp; rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (hA p hp).2))
      (by simpa only [esOne] using htot) (by simpa only [esOne] using hBsum)
  let J := (A.card:ℝ)+1
  have jpos : 1≤J := by dsimp [J]; linarith [Nat.cast_nonneg' A.card (α:=ℝ)]
  have hAe (j : ℕ) (hj:j≤3) :
      |actual a H S A j - M*es A recp j| ≤ M*(1/16384)*9 + J^3 * E := by
    apply (actual_err a H b hb hS (fun p hp ↦ (hA p hp).1) hSA j).trans
    change M * (1/(2:ℝ)^14) * es A recp j + (A.card:ℝ)^j*E ≤ _
    norm_num1
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (es_bound_sum recp A0 (by linarith [sum_nonneg B0]) _) (by positivity)
    · apply mul_le_mul_of_nonneg_right _ hE
      exact (pow_le_pow_left₀ (by positivity) (show (A.card:ℝ) ≤ J by dsimp [J]; linarith) j).trans
        (pow_le_pow_right₀ jpos hj)
  have hBe : |actual a H S B 1 - M*es B recp 1| ≤ M*(1/16384)*9 + B.card*E := by
    apply (actual_err a H b hb hS hB hSB 1).trans
    change M * (1/(2:ℝ)^14) * es B recp 1 + (B.card:ℝ)^1*E ≤ _
    norm_num1
    rw [pow_one]
    apply add_le_add _ le_rfl
    exact mul_le_mul_of_nonneg_left (by rw [esOne]; linarith only [hBsum]) (by positivity)
  have herr : (4*J^3+(B.card:ℝ))*E < M/200 := by
    have hvol := density_card S fun p hp ↦ (hS p hp).1.two_le
    have hv : 1 ≤ ((S.card:ℝ)+1) * vol S recp := by
      rw [div_le_iff₀ (by positivity)] at hvol; linarith only [hvol]
    have hlen' : 1000 * ((S.card:ℝ)+1) * (J^3+B.card+1) * E < (H:ℝ) := by
      dsimp [J,E,cost]; exact_mod_cast hlen
    have hsc : 0< (S.card:ℝ)+1 := by positivity
    suffices hh : (4*J^3+(B.card:ℝ))*E*((S.card:ℝ)+1) < M/200*((S.card:ℝ)+1) from
      lt_of_mul_lt_mul_right hh hsc.le
    dsimp [M]
    nlinarith only [hlen',mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg' H : (0:ℝ)≤H),
      mul_nonneg hE hsc.le,mul_nonneg (Nat.cast_nonneg' B.card : (0:ℝ)≤B.card) (mul_nonneg hsc.le hE),
      mul_nonneg (pow_nonneg (zero_le_one.trans jpos) 3) (mul_nonneg hsc.le hE)]
  have hpos : 0 < obs a H 1 (S∪(A∪B)) := by
    have ha0 := (abs_le.mp (hAe 0 (by decide))).1
    rw [es_zero,mul_one] at ha0
    have h1 := (abs_le.mp (hAe 1 (by decide))).2
    have h2 := (abs_le.mp (hAe 2 (by decide))).1
    have h3 := (abs_le.mp (hAe 3 (by decide))).2
    have h4 := (abs_le.mp hBe).2
    nlinarith only [mul_le_mul_of_nonneg_left hmargin hM,actual_lower a H S A B hAB,
      hM,ha0,h1,h2,h3,h4,herr]
  obtain ⟨x,hx,h⟩ := exists_ne_zero_of_sum_ne_zero hpos.ne'
  refine ⟨x,hx,?_⟩
  rintro p hp hd
  have ht : ¬ ∀ q∈S∪(A∪B), ¬q∣x.natAbs := fun g ↦ g p hp hd
  exact h (if_neg fun hl ↦ ht hl.2)

end
end SparseCore
end Brun18
#print axioms Brun18.SparseCore.dense_core_escape
