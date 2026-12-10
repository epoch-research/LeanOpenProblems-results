import FormalConjecturesUtil
import Submission.Proof.RoughMark10

/-! A blockwise elementary Brun sieve. Truncated product inequalities. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Brun18
open Finset
open scoped BigOperators
variable {α : Type*} [DecidableEq α]
noncomputable section

def vol (P : Finset α) (u : α → ℝ) : ℝ := ∏ p ∈ P, (1 - u p)

def es (P : Finset α) (u : α → ℝ) (j : ℕ) : ℝ :=
  ∑ T ∈ P.powerset, if T.card = j then ∏ p ∈ T, u p else 0

def cut (P : Finset α) (u : α → ℝ) (t : ℕ) : ℝ :=
  ∑ T ∈ P.powerset, if T.card < t then (-1 : ℝ)^T.card * ∏ p ∈ T, u p else 0

@[simp] theorem es_zero (P : Finset α) (u : α → ℝ) : es P u 0 = 1 := by
  classical
  simp [es, sum_ite]

@[simp] theorem cut_zero (P : Finset α) (u : α → ℝ) : cut P u 0 = 0 := by simp [cut]

theorem cut_insert {P : Finset α} {a : α} (ha : a ∉ P) (u : α → ℝ) (t : ℕ) :
    cut (insert a P) u (t+1) = cut P u (t+1) - u a * cut P u t := by
  classical
  unfold cut
  rw [sum_powerset_insert ha]
  rw [sub_eq_add_neg, ← neg_mul, mul_sum]
  congr 1
  refine sum_congr rfl fun T ht ↦ ?_
  have hT : a ∉ T := notMem_mono (mem_powerset.mp ht) ha
  simp only [card_insert_of_notMem hT, Nat.add_lt_add_iff_right, prod_insert hT, pow_succ]
  split_ifs <;> ring

theorem es_insert {P : Finset α} {a : α} (ha : a ∉ P) (u : α → ℝ) (t : ℕ) :
    es (insert a P) u (t+1) = es P u (t+1) + u a * es P u t := by
  classical
  unfold es
  rw [sum_powerset_insert ha, mul_sum]
  congr 1
  refine sum_congr rfl fun T ht ↦ ?_
  have hT : a ∉ T := notMem_mono (mem_powerset.mp ht) ha
  simp only [card_insert_of_notMem hT, Nat.add_right_cancel_iff, prod_insert hT]
  split_ifs <;> simp_all

theorem vol_nonneg {P : Finset α} {u : α → ℝ} (h : ∀ p ∈ P, u p ≤ 1) : 0 ≤ vol P u :=
  prod_nonneg fun p hp ↦ sub_nonneg.mpr (h p hp)

theorem vol_le_one {P : Finset α} {u : α → ℝ} (h : ∀ p ∈ P, u p ∈ Set.Icc 0 1) : vol P u ≤ 1 := by
  exact prod_le_one (fun p hp ↦ sub_nonneg.mpr (h p hp).2) fun p hp ↦ by linarith [(h p hp).1]

/-- Absolute remainder in a truncated inclusion-exclusion product. -/
theorem abs_vol_sub_cut {P : Finset α} {u : α → ℝ} (h : ∀ p ∈ P, u p ∈ Set.Icc 0 1) (t : ℕ) :
    |vol P u - cut P u t| ≤ es P u t := by
  induction P using Finset.induction_on generalizing t with
  | empty => cases t <;> simp [vol, es, cut]
  | @insert a P ha ih =>
    have hP : ∀ p ∈ P, u p ∈ Set.Icc 0 1 := fun p hp ↦ h p (mem_insert_of_mem hp)
    have ha' := (h a (mem_insert_self ..)).1
    rcases t with _ | t
    · simp only [cut_zero, sub_zero, es_zero]
      rw [abs_of_nonneg (vol_nonneg fun p hp ↦ (h p hp).2)]
      exact vol_le_one h
    · rw [cut_insert ha, es_insert ha]
      have hvol : vol (insert a P) u = (1-u a)* vol P u := prod_insert ha
      rw [hvol, show (1-u a)*vol P u - (cut P u (t+1) - u a * cut P u t) =
        (vol P u - cut P u (t+1)) - u a * (vol P u - cut P u t) by ring]
      calc
        _ ≤ |vol P u - cut P u (t+1)| + |u a * (vol P u - cut P u t)| := abs_sub _ _
        _ ≤ _ := by rw [abs_mul, abs_of_nonneg ha']; gcongr; exacts [ih hP _, ih hP _]

theorem es_nonneg {P : Finset α} {u : α → ℝ} (h : ∀ p ∈ P, 0 ≤ u p) (t : ℕ) :
    0 ≤ es P u t := by
  apply sum_nonneg
  intro T ht
  split_ifs
  · exact prod_nonneg fun p hp ↦ h p (mem_powerset.mp ht hp)
  · rfl

theorem prod_one_add_le_exp {P : Finset α} {u : α → ℝ} (h : ∀ p ∈ P, 0 ≤ u p) :
    ∏ p ∈ P, (1 + u p) ≤ Real.exp (∑ p ∈ P, u p) := by
  rw [Real.exp_sum]
  exact prod_le_prod (fun p hp ↦ by linarith [h p hp]) fun p _ ↦ by linarith [Real.add_one_le_exp (u p)]

theorem vol_ge_exp {P : Finset α} {u : α → ℝ} (h : ∀ p ∈ P, u p ∈ Set.Icc 0 (1/2)) :
    Real.exp (-(2 * ∑ p ∈ P, u p)) ≤ vol P u := by
  rw [← neg_mul, mul_sum, Real.exp_sum]
  apply prod_le_prod (fun p _ ↦ (Real.exp_pos _).le)
  intro p hp
  have h0 := (h p hp).1
  have h1 := (h p hp).2
  rw [neg_mul, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith : 0 < 1-u p)]
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  calc
    1 ≤ (1+2*u p) * (1-u p) := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
    _ ≤ _ := by exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (2*u p)]) (by linarith)

theorem es_le {P : Finset α} {u : α → ℝ} (h0 : ∀ p ∈ P, 0 ≤ u p) (t : ℕ) :
    es P u t ≤ Real.exp (2 * ∑ p ∈ P, u p) / (2 : ℝ)^t := by
  rw [le_div_iff₀ (by positivity), es, sum_mul]
  calc
    _ ≤ ∑ T ∈ P.powerset, ∏ p ∈ T, (2*u p) := by
      apply sum_le_sum
      intro T ht
      rw [prod_mul_distrib, prod_const]
      split_ifs with hh
      · rw [hh, mul_comm]
      · simp; positivity [prod_nonneg fun p hp ↦ h0 p (mem_powerset.mp ht hp)]
    _ ≤ _ := by
      rw [← prod_one_add, mul_sum]
      exact prod_one_add_le_exp fun p hp ↦ by linarith [h0 p hp]

end
end Brun18

namespace Brun18
open Finset
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {α β : Type*} [DecidableEq α]
noncomputable section

private def cf (t : ℕ) (T : Finset α) : ℝ := if T.card < t then (-1 : ℝ)^T.card else 0
private def lf (t : ℕ) (T : Finset α) : ℝ := if T.card = t then 1 else 0
private def ib (t : ℕ) (T : Finset α) : ℝ := if T.card ≤ t then 1 else 0

theorem cut_eq (P : Finset α) (u : α → ℝ) (t : ℕ) :
    cut P u t = ∑ T ∈ P.powerset, cf t T * ∏ p ∈ T, u p := by
  refine sum_congr rfl fun T _ ↦ ?_
  simp [cf, ite_mul]

theorem es_eq (P : Finset α) (u : α → ℝ) (t : ℕ) :
    es P u t = ∑ T ∈ P.powerset, lf t T * ∏ p ∈ T, u p := by
  refine sum_congr rfl fun T _ ↦ ?_
  simp [lf, ite_mul]

private theorem swap (P : Finset α) (X : Finset β) (w : β → ℝ) (f : β → α → ℝ) (c : Finset α → ℝ) :
    (∑ x ∈ X, w x * ∑ T ∈ P.powerset, c T * ∏ p ∈ T, f x p) =
    ∑ T ∈ P.powerset, c T * ∑ x ∈ X, w x * ∏ p ∈ T, f x p := by
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun T _ ↦ sum_congr rfl fun x _ ↦ by ring

private theorem ib_bound (P : Finset α) (t : ℕ) {B : ℝ} (hb : 1 ≤ B) (hcard : P.card ≤ B) :
    (∑ T ∈ P.powerset, ib t T) ≤ Real.exp 1 * B^t := by
  have hp : 0 < B := by linarith
  calc
    _ ≤ ∑ T ∈ P.powerset, (∏ _p ∈ T, B⁻¹) * B^t := by
      refine sum_le_sum fun T _ ↦ ?_
      rw [prod_const, inv_pow, ← div_eq_inv_mul]
      unfold ib
      split_ifs with hh
      · exact (one_le_div (by positivity)).mpr (pow_le_pow_right₀ hb hh)
      · positivity
    _ = (∏ p ∈ P, (1 + B⁻¹)) * B^t := by rw [prod_one_add, sum_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply (prod_one_add_le_exp (P:=P) (u:=fun _ ↦ B⁻¹) (fun _ _ ↦ by positivity)).trans
      apply Real.exp_le_exp.mpr
      simp only [sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
      exact (div_le_one hp).mpr hcard

/-- Transition for a sieve block under accurate lower-level moments, without independence assumptions. -/
theorem sieve_block (P : Finset α) (X : Finset β) (w : β → ℝ) (hw : ∀ x ∈ X, 0 ≤ w x)
    (u : α → ℝ) (hu : ∀ p ∈ P, u p ∈ Set.Icc 0 1)
    (f : β → α → ℝ) (hf : ∀ x ∈ X, ∀ p ∈ P, f x p ∈ Set.Icc 0 1)
    {M δ E B : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hE : 0 ≤ E) (hB : 1 ≤ B) (hc : P.card ≤ B)
    (hmom : ∀ T ⊆ P, |(∑ x ∈ X, w x * ∏ p ∈ T, f x p) - M * ∏ p ∈ T, u p| ≤
      M * δ * (∏ p ∈ T, u p) + E) (t : ℕ) :
    |(∑ x ∈ X, w x * vol P (f x)) - M * vol P u| ≤
      M*δ * Real.exp (∑ p ∈ P, u p) + 2*M * (Real.exp (2*∑ p ∈ P, u p) / (2:ℝ)^t) +
      E * Real.exp 1 * B^t := by
  classical
  let A (T : Finset α) := ∑ x ∈ X, w x * ∏ p ∈ T, f x p
  let m (T : Finset α) := ∏ p ∈ T, u p
  have hcutA : |(∑ x ∈ X, w x * vol P (f x)) - ∑ T ∈ P.powerset, cf t T * A T| ≤
      ∑ T ∈ P.powerset, lf t T * A T := by
    dsimp only [A]
    rw [← swap, ← swap, ← sum_sub_distrib]
    simp_rw [← cut_eq, ← es_eq, ← mul_sub]
    apply (abs_sum_le_sum_abs _ _).trans
    exact sum_le_sum fun x hx ↦ by rw [abs_mul, abs_of_nonneg (hw _ hx)]; exact mul_le_mul_of_nonneg_left (abs_vol_sub_cut (hf _ hx) _) (hw _ hx)
  have hcutM : |M*vol P u - ∑ T ∈ P.powerset, cf t T * (M*m T)| ≤
      ∑ T ∈ P.powerset, lf t T * (M*m T) := by
    simp_rw [mul_left_comm (cf t _) M, mul_left_comm (lf t _) M]
    rw [← mul_sum, ← mul_sum, ← mul_sub, abs_mul, abs_of_nonneg hM]
    exact mul_le_mul_of_nonneg_left (by rw [← cut_eq, ← es_eq]; exact abs_vol_sub_cut hu t) hM
  have hcd : |(∑ T ∈ P.powerset, cf t T * A T) - ∑ T ∈ P.powerset, cf t T * (M*m T)| ≤
      ∑ T ∈ P.powerset, |cf t T| * |A T - M * m T| := by
    simp_rw [← abs_mul, mul_sub]
    rw [← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  have htri : |(∑ x ∈ X, w x * vol P (f x)) - M*vol P u| ≤
      (∑ T ∈ P.powerset, lf t T * A T) + (∑ T ∈ P.powerset, |cf t T| * |A T - M * m T|) +
      ∑ T ∈ P.powerset, lf t T * (M*m T) := by
    rw [abs_sub_comm (M*vol P u)] at hcutM
    exact (abs_sub_le ..).trans ((add_le_add (le_trans (abs_sub_le ..) (add_le_add hcutA hcd)) hcutM))
  apply htri.trans
  rw [← sum_add_distrib, ← sum_add_distrib]
  calc
    _ ≤ ∑ T ∈ P.powerset, (M*δ*m T + 2*M*lf t T*m T + E*ib t T) := by
      apply sum_le_sum
      intro T hT
      have hm' := hmom T (mem_powerset.mp hT)
      change |A T - M*m T| ≤ _ at hm'
      change |A T - M*m T| ≤ M*δ*m T+E at hm'
      have hmn : 0 ≤ m T := prod_nonneg fun p hp ↦ (hu p (mem_powerset.mp hT hp)).1
      rcases lt_trichotomy T.card t with h | h | h
      · simp only [lf, cf, ib, h, h.le, h.ne, if_true, if_false, abs_pow, abs_neg, abs_one, one_pow]; linarith
      · simp only [lf, cf, ib, h, le_refl, if_true, lt_irrefl, if_false, abs_zero]
        linarith [(le_abs_self (A T - M*m T)).trans hm']
      · simp only [lf, cf, ib, h.ne', not_le.mpr h, not_lt.mpr h.le, if_false, abs_zero]; simp; positivity
    _ = M*δ*(∏ p ∈ P, (1+u p)) + 2*M*es P u t + E*∑ T ∈ P.powerset, ib t T := by
      simp only [sum_add_distrib, ← mul_sum, mul_assoc, prod_one_add, es_eq, m]
    _ ≤ _ := by
      rw [mul_assoc E]
      gcongr
      · exact prod_one_add_le_exp fun p hp ↦ (hu p hp).1
      · exact es_le (fun p hp ↦ (hu p hp).1) t
      · exact ib_bound _ _ hB hc

end
end Brun18

/-! Elementary estimates for the blocks of primes and interval sieve counts. -/
namespace Brun18
open Finset
set_option linter.unusedSimpArgs false
noncomputable section

def recp (p : ℕ) : ℝ := (p : ℝ)⁻¹

theorem recp_small {p : ℕ} (hp : p.Prime) : recp p ∈ Set.Icc 0 (1/2) := by
  constructor
  · exact inv_nonneg.mpr (by positivity)
  · change (p:ℝ)⁻¹ ≤ _
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by exact_mod_cast hp.two_le)

/-- In `(sqrt B, B]` the prime classes at zero are disjoint on `(0,B]`.
This gives a uniform harmonic mass bound for the prime block. -/
theorem block_recp {B : ℕ} {Q : Finset ℕ} (hB : 0 < B)
    (hQ : ∀ p ∈ Q, p.Prime ∧ B.sqrt < p ∧ p ≤ B) : ∑ p ∈ Q, recp p ≤ 2 := by
  let F (p : ℕ) := (Ioc 0 B).filter (p ∣ ·)
  have hd : (Q:Set ℕ).PairwiseDisjoint F := by
    intro p hp q hq hpq
    rw [Function.onFun, disjoint_left]
    intro n hn hn'
    have h1 := mem_filter.mp hn
    have h2 := mem_filter.mp hn'
    have h3 := mem_Ioc.mp h1.1
    have hdiv := (Nat.coprime_primes (hQ p hp).1 (hQ q hq).1).mpr hpq
      |>.mul_dvd_of_dvd_of_dvd h1.2 h2.2
    have hle := (Nat.le_of_dvd h3.1 hdiv).trans h3.2
    have hgt := (Nat.lt_succ_sqrt B).trans_le (Nat.mul_le_mul (hQ p hp).2.1 (hQ q hq).2.1)
    exact hgt.not_ge hle
  have hcount : ∑ p ∈ Q, B / p ≤ B := by
    have hc := card_le_card (show Q.biUnion F ⊆ Ioc 0 B from by simp [biUnion_subset_iff_forall_subset,F])
    simpa only [card_biUnion hd, F, Nat.Ioc_filter_dvd_card_eq_div, Nat.card_Ioc,Nat.sub_zero] using hc
  calc
    _ ≤ ∑ p ∈ Q, (2/(B:ℝ)) * (B / p : ℕ) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hpp, hl, hb⟩ := hQ p hp
      have hpos := Nat.div_pos hb hpp.pos
      have hlow := Nat.lt_div_mul_add (a:=B) hpp.pos
      have hh : B ≤ (B / p)*p*2 := by
        nlinarith [Nat.mul_le_mul (show 1≤B/p from hpos) (le_refl p)]
      unfold recp
      have hb' : (0:ℝ) < B := by exact_mod_cast hB
      have hp' : (0:ℝ) < p := by exact_mod_cast hpp.pos
      field_simp
      exact_mod_cast (show B ≤ p * 2 * (B / p) by nlinarith)
    _ = (2/(B:ℝ)) * (∑ p ∈ Q, (B/p : ℕ)) := by push_cast; rw [mul_sum]
    _ ≤ _ := by
      have hh : ((∑ p ∈ Q, B/p : ℕ) : ℝ) ≤ B := by exact_mod_cast hcount
      have hb : 0<(B:ℝ) := by exact_mod_cast hB
      calc _ ≤ (2/(B:ℝ))* B := mul_le_mul_of_nonneg_left hh (by positivity)
           _ = 2 := by field_simp

def val (x : ℤ) (d : ℕ) (P : Finset ℕ) : ℝ :=
  if d ∣ x.natAbs ∧ ∀ p ∈ P, ¬ p ∣ x.natAbs then 1 else 0

def obs (a : ℤ) (H d : ℕ) (P : Finset ℕ) : ℝ := ∑ x ∈ Ico a (a+H), val x d P

def hit (x : ℤ) (p : ℕ) : ℝ := if p ∣ x.natAbs then 1 else 0

theorem obs_empty (a : ℤ) (H : ℕ) {d : ℕ} (hd : 0 < d) :
    |obs a H d ∅ - (H:ℝ)/d| ≤ 1 := by
  have he := Int.Ico_filter_dvd_card a (a+H) (r := (d:ℤ)) (by exact_mod_cast hd)
  let A : ℚ := a / (d:ℚ)
  let B : ℚ := ((a:ℚ) + (H:ℚ)) / (d:ℚ)
  have h' : A ≤ B := by dsimp [A,B]; gcongr; simp
  have h'' : ⌈A⌉ ≤ ⌈B⌉ := Int.ceil_le_ceil h'
  have he' : ((((Ico a (a + H)).filter fun x => (d : ℤ) ∣ x).card) : ℤ) = ⌈B⌉ - ⌈A⌉ := by
    simp [A,B] at he ⊢
    exact he.trans (max_eq_left (sub_nonneg.mpr h''))
  have he'' : ((((Ico a (a + H)).filter fun x => (d : ℤ) ∣ x).card) : ℚ) = (⌈B⌉:ℚ) - (⌈A⌉:ℚ) := by exact_mod_cast he'
  have hAB : B - A = (H:ℚ)/d := by simp [A,B, add_div]
  have hh : |((((Ico a (a + H)).filter fun x => (d : ℤ) ∣ x).card) : ℚ) - (H:ℚ)/d| ≤ 1 := by
    rw [he'', ← hAB, abs_le]
    constructor <;> linarith [Int.le_ceil A, Int.le_ceil B, Int.ceil_lt_add_one A, Int.ceil_lt_add_one B]
  simp only [obs, val, notMem_empty, false_implies, forall_const, and_true, ← Int.natCast_dvd, sum_boole]
  have hx := (Rat.cast_le (K:=ℝ)).mpr hh
  simpa using hx

theorem prod_pr_dvd {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) (n : ℕ) :
    (∏ p ∈ T, p) ∣ n ↔ ∀ p ∈ T, p ∣ n := by
  constructor
  · exact fun h p hp ↦ (dvd_prod_of_mem _ hp).trans h
  · intro h
    induction T using Finset.induction_on with
    | empty => simp
    | @insert p T hp ih =>
      rw [prod_insert hp]
      apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ (h _ (mem_insert_self ..))
        (ih (fun q hq ↦ hT q (mem_insert_of_mem hq)) (fun q hq ↦ h q (mem_insert_of_mem hq)))
      exact Nat.Coprime.prod_right fun q hq ↦ (Nat.coprime_primes (hT _ (mem_insert_self ..))
        (hT _ (mem_insert_of_mem hq))).mpr (by rintro rfl; contradiction)

theorem moment_eq (a : ℤ) (H d : ℕ) (P T : Finset ℕ)
    (hp : ∀ p ∈ T, p.Prime) (hd : ∀ p ∈ T, p.Coprime d) :
    (∑ x ∈ Ico a (a+H), val x d P * ∏ p ∈ T, hit x p) = obs a H (d*∏ p ∈ T,p) P := by
  classical
  apply sum_congr rfl
  intro x _
  have hiff : (d*∏ p ∈ T,p) ∣ x.natAbs ↔ d∣x.natAbs ∧ ∀ p ∈ T, p∣x.natAbs := by
    rw [← prod_pr_dvd hp]
    exact ⟨fun h ↦ ⟨(dvd_mul_right ..).trans h, (dvd_mul_left ..).trans h⟩,
      fun ⟨h1,h2⟩ ↦ (Nat.Coprime.prod_right (fun p hg ↦ (hd p hg).symm)).mul_dvd_of_dvd_of_dvd h1 h2⟩
  simp only [hit, prod_ite_zero, prod_const_one, val, hiff]
  split_ifs <;> simp_all

theorem obs_union (a : ℤ) (H d : ℕ) (P Q : Finset ℕ) :
    (∑ x ∈ Ico a (a+H), val x d P * vol Q (hit x)) = obs a H d (P∪Q) := by
  apply sum_congr rfl
  intro x _
  simp only [vol, hit, val, forall_mem_union]
  have h : ∀ p, (1:ℝ) - (if p ∣ x.natAbs then 1 else 0) = if ¬p∣x.natAbs then 1 else 0 := by
    intro p; split_ifs <;> simp_all
  simp_rw [h, Finset.prod_ite_zero, Finset.prod_const_one]
  split_ifs <;> simp_all

end
end Brun18

/-! Uniform elementary block sieve at a fixed (non-optimal) power level. -/
namespace Brun18
open Finset
set_option linter.unusedSimpArgs false
noncomputable section

def relerr (s : ℕ) : ℝ := 1/(2:ℝ)^(12*s+2)
def deg (s : ℕ) := 12*s+20
def cost (b : ℕ) (s : ℕ) : ℝ := (b:ℝ)^(64*(s+2))

private theorem exp_two : Real.exp 2 ≤ 9 := by
  have he : Real.exp 2 = Real.exp 1 ^ 2 := by
    convert Real.exp_nat_mul 1 2 using 2 <;> norm_num
  rw [he]
  nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]
private theorem exp_four : Real.exp 4 ≤ 81 := by
  have he := Real.exp_nat_mul 2 2
  norm_num at he
  nlinarith [exp_two, Real.exp_pos 2]

private theorem main_contract {P : Finset ℕ} {M : ℝ} (hM : 0 ≤ M) (s : ℕ)
    (hpr : ∀ p ∈ P, p.Prime) (hm : (∑ p ∈ P, recp p) ≤ 2) :
    M*relerr (s+1) * Real.exp (∑ p ∈ P, recp p) + 2*M * (Real.exp (2*∑ p ∈ P, recp p) / (2:ℝ)^deg s)
      ≤ M * vol P recp * relerr s := by
  have hv0 := vol_ge_exp (fun p hp ↦ recp_small (hpr p hp))
  have hv : 1/81 ≤ vol P recp := calc
    (1:ℝ)/81 ≤ (Real.exp 4)⁻¹ := by rw [one_div]; exact inv_anti₀ (Real.exp_pos _) exp_four
    _ = Real.exp (-4) := (Real.exp_neg _).symm
    _ ≤ _ := (Real.exp_le_exp.mpr (by linarith : (-4:ℝ) ≤ -(2*∑p ∈ P, recp p))).trans hv0
  have he2 : Real.exp (∑p ∈ P, recp p) ≤ 9 := (Real.exp_le_exp.mpr hm).trans exp_two
  have he4 : Real.exp (2*∑p ∈ P, recp p) ≤ 81 := (Real.exp_le_exp.mpr (by linarith)).trans exp_four
  have hn : 0 ≤ relerr (s+1) := by unfold relerr; positivity
  have hn' : 0 ≤ relerr s := by unfold relerr; positivity
  calc
    _ ≤ M*relerr (s+1)*9 + 2*M*(81/(2:ℝ)^deg s) := by gcongr
    _ ≤ M * (1/81) * relerr s := by
      suffices h : relerr (s+1)*9 + 2*(81/(2:ℝ)^deg s) ≤ (1/81)*relerr s by nlinarith [mul_le_mul_of_nonneg_left h hM]
      unfold relerr deg
      rw [show 12*(s+1)+2=12*s+14 by ring]
      simp only [pow_add]
      field_simp
      norm_num
      <;> nlinarith [show (0:ℝ) < 2^(12*s) by positivity]
    _ ≤ _ := by gcongr

private theorem cost_contract {b : ℕ} (h : 2 ≤ b) (s : ℕ) :
    cost b.sqrt (s+1) * Real.exp 1 * (b:ℝ)^deg s ≤ cost b s := by
  have hb : (2:ℝ) ≤ b := by exact_mod_cast h
  have h1 : (1:ℝ) ≤ b := by linarith
  have hs : (b.sqrt : ℝ)^2 ≤ b := by exact_mod_cast Nat.sqrt_le' b
  have he : Real.exp 1 ≤ (b:ℝ)^2 := by nlinarith [Real.exp_one_lt_three]
  have hy : cost b.sqrt (s+1) ≤ (b:ℝ)^(32*(s+3)) := by
    unfold cost
    rw [show 64*((s+1)+2)=2*(32*(s+3)) by ring, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hs _
  calc _ ≤ (b:ℝ)^(32*(s+3)) * (b:ℝ)^2 * (b:ℝ)^deg s := by gcongr
       _ ≤ _ := by rw [← pow_add, ← pow_add, cost, deg]; apply pow_le_pow_right₀ h1; omega

/-- Fundamental block estimate. The integer `s` controls the accuracy/level trade-off. -/
theorem fundamental (a : ℤ) (H b s : ℕ) (hb : 0<b) (P : Finset ℕ)
    (hP : ∀ p∈P, p.Prime ∧ p≤b) (d : ℕ) (hd : d≠0) (hc : ∀ p∈P, p.Coprime d) :
    |obs a H d P - ((H:ℝ)/d)*vol P recp| ≤ ((H:ℝ)/d)*vol P recp*relerr s + cost b s := by
  classical
  induction b using Nat.strong_induction_on generalizing P d s with
  | h b ih =>
    by_cases h2 : 2 ≤ b
    · let y := b.sqrt
      have hy : 0 < y := Nat.sqrt_pos.mpr hb
      have hyl : y < b := Nat.sqrt_lt_self h2
      let S := P.filter (· ≤ y)
      let Q := P \ S
      have hS (p) (hp : p∈S) : p∈P ∧ p≤y := mem_filter.mp hp
      have hQ (p) (hp : p∈Q) : p∈P ∧ y<p := by
        obtain ⟨hg, hn⟩ := mem_sdiff.mp hp
        exact ⟨hg, lt_of_not_ge fun h ↦ hn (mem_filter.mpr ⟨hg,h⟩)⟩
      have hsq : Disjoint S Q := disjoint_left.mpr fun x hx hq ↦ (hQ _ hq).2.not_ge (hS _ hx).2
      have hunion : S ∪ Q = P := union_sdiff_of_subset (filter_subset ..)
      have hpp : ∀ p∈Q, Nat.Prime p := fun p hp ↦ (hP _ (hQ _ hp).1).1
      have hr : (∑ p∈Q, recp p) ≤ 2 := block_recp hb fun p hp ↦
        ⟨hpp p hp, (hQ _ hp).2, (hP _ (hQ _ hp).1).2⟩
      have hSc (p) (hp : p∈S) := (recp_small ((hP p (hS p hp).1).1))
      have hSv : 0 ≤ vol S recp := vol_nonneg fun p hp ↦ by linarith [(hSc p hp).2]
      let M := ((H:ℝ)/d)*vol S recp
      have hMn : 0 ≤ M := by dsimp [M]; positivity
      have hδ : 0≤relerr (s+1) := by dsimp [relerr]; positivity
      let I := Ico a (a+H)
      let w x := val x d S
      have hw : ∀ x∈I, 0≤w x := by intro x _; simp [w,val]; split_ifs <;> norm_num
      have hf : ∀ x∈I, ∀ p∈Q, hit x p ∈ Set.Icc 0 1 := by intro x _ p _; dsimp [hit]; split_ifs <;> norm_num
      have hQc : Q.card ≤ (b:ℝ) := by
        have hh : Q ⊆ Ioc 0 b := fun p hp ↦ mem_Ioc.mpr ⟨(hpp p hp).pos, (hP _ (hQ p hp).1).2⟩
        exact_mod_cast (card_le_card hh).trans_eq (by simp : (Ioc 0 b).card=b)
      have Hmom (T : Finset ℕ) (hT : T⊆Q) :
          |(∑ x∈I, w x * ∏ p∈T, hit x p) - M*∏p∈T,recp p| ≤
          M*relerr (s+1)*(∏p∈T,recp p) + cost y (s+1) := by
        have hTpr (p) (hp:p∈T) := hpp p (hT hp)
        have hTd (p) (hp:p∈T) := hc p (hQ _ (hT hp)).1
        rw [show (∑ x∈I, w x * ∏ p∈T,hit x p) = _ from moment_eq _ _ _ _ _ hTpr hTd]
        have hprprod := Finset.prod_pos (fun p hp ↦ (hTpr p hp).pos)
        have hcop (p) (hp:p∈S) : p.Coprime (d*∏q∈T,q) := by
          apply (hc _ (hS p hp).1).mul_right (Nat.Coprime.prod_right _)
          intro q hq
          exact (Nat.coprime_primes (hP _ (hS p hp).1).1 (hTpr q hq)).mpr
            (by rintro rfl; exact disjoint_left.mp hsq hp (hT hq))
        have hh := ih y hyl (s+1) hy S (fun p hp ↦ ⟨(hP _ (hS p hp).1).1,(hS p hp).2⟩)
          (d*∏p∈T,p) (mul_ne_zero hd hprprod.ne') hcop
        simp only [Nat.cast_mul, Nat.cast_prod, div_eq_mul_inv, mul_inv_rev, prod_inv_distrib, recp, M] at hh ⊢
        convert hh using 1 <;> ring_nf
      have hres := sieve_block Q I w hw recp (fun p hp ↦ ⟨(recp_small (hpp p hp)).1,(by linarith [(recp_small (hpp p hp)).2])⟩)
        hit hf hMn hδ (E:=cost y (s+1)) (by dsimp [cost]; positivity)
        (B:=(b:ℝ)) (by exact_mod_cast (show 1≤b by omega)) hQc Hmom (deg s)
      rw [show (∑ x∈I,w x*vol Q (hit x)) = _ from obs_union _ _ _ _ _, hunion] at hres
      have hive : M*vol Q recp = ((H:ℝ)/d)*vol P recp := by
        rw [← hunion]; simp only [M, vol,prod_union hsq,mul_assoc]
      rw [← hive]
      apply hres.trans
      exact add_le_add (main_contract hMn s hpp hr) (cost_contract h2 s)
    · have hP0 : P=∅ := eq_empty_iff_forall_notMem.mpr fun p hp ↦ by have := (hP p hp).1.two_le; have := (hP p hp).2; omega
      have hb1 : b=1 := by omega
      subst b P
      simp only [vol, prod_empty, mul_one, cost, Nat.cast_one, one_pow]
      apply (obs_empty _ _ hd.bot_lt).trans
      have : 0≤relerr s := by dsimp [relerr]; positivity
      linarith [show (0:ℝ) ≤ ((H:ℝ)/d)*relerr s by positivity]

end
end Brun18

/-! A (coarse) fixed polynomial upper bound for the uniform Jacobsthal function. -/
namespace Brun18
open Finset
set_option linter.unusedSimpArgs false
noncomputable section

/-- A lower bound for the independent sieve density depending only on the number of primes. -/
theorem density_card (s : Finset ℕ) (hs : ∀ p ∈ s, 2 ≤ p) : 1/((s.card:ℝ)+1) ≤ vol s recp := by
  induction s using Finset.induction_on_max with
  | empty => simp [vol]
  | insert p s hlt ih =>
    have nmem : p ∉ s := fun h ↦ (lt_irrefl p (hlt p h))
    have hp := hs p (mem_insert_self ..)
    have hss (x) (hx : x∈s) := hs _ (mem_insert_of_mem hx)
    have hsp : s ⊆ Ico 2 p := fun x hx => mem_Ico.mpr ⟨hss _ hx,hlt _ hx⟩
    have hcard := card_le_card hsp
    rw [Nat.card_Ico] at hcard
    have hcard' : (s.card:ℝ)+2 ≤ p := by exact_mod_cast (show s.card+2 ≤ p by omega)
    rw [show vol (insert p s) recp = (1-recp p)*vol s recp by exact prod_insert nmem,
      card_insert_of_notMem nmem, Nat.cast_add_one]
    have hp0 : (0:ℝ)<p := by positivity
    have hnonneg : 0 ≤ 1-recp p := by
      rw [sub_nonneg,recp,inv_le_one₀ hp0]
      exact_mod_cast (show 1≤p by omega)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih hss) hnonneg)
    unfold recp
    field_simp
    linarith

theorem tail_drop (a : ℤ) (H : ℕ) (S T : Finset ℕ) :
    obs a H 1 S - ∑ p∈T, obs a H p ∅ ≤ obs a H 1 (S∪T) := by
  classical
  simp only [obs]
  rw [sum_comm (s:=T), ←sum_sub_distrib]
  apply sum_le_sum
  intro x hx
  have hn : 0≤ ∑ p∈T,val x p ∅ := sum_nonneg fun p hp ↦ by unfold val; split_ifs <;> norm_num
  by_cases hg : ∀ p∈S, ¬p ∣ x.natAbs
  · by_cases hT : ∀ p∈T, ¬p ∣ x.natAbs
    · have hU := (forall_mem_union.mpr ⟨hg,hT⟩ : ∀ p∈S∪T, ¬p ∣ x.natAbs)
      rw [show val x 1 S=1 by exact if_pos ⟨one_dvd _,hg⟩,
          show val x 1 (S∪T)=1 by exact if_pos ⟨one_dvd _,hU⟩]; linarith
    · push Not at hT
      obtain ⟨q,hq,hd⟩ := hT
      have hhit : 1≤∑p∈T,val x p ∅ := calc
        (1:ℝ) = val x q ∅ := by simp [val,hd]
        _ ≤ _ := single_le_sum (f:=fun p ↦ val x p ∅) (fun p _ ↦ by unfold val; split_ifs <;> norm_num) hq
      have hz : 0 ≤ val x 1 (S∪T) := by unfold val; split_ifs <;> norm_num
      have ho : val x 1 S = 1 := if_pos ⟨one_dvd _,hg⟩
      linarith
  · have ho : val x 1 S=0 := by simp [val,hg]
    have hz : 0 ≤ val x 1 (S∪T) := by unfold val; split_ifs <;> norm_num
    linarith

end
end Brun18
