import Submission.PC.SampleCap

/-! The last exact-address table. Each test of sufficient size has a preassigned
bit on each cell. A miss loses one of `b` symbols per cell even if these
prescribed bits differ. The total cost of all misses and of all cap failures
is less than the total number of tables. -/

namespace PC
open Finset

open scoped Classical in
private theorem w_single_miss {A : Type*} [Fintype A] [DecidableEq A] {k b : ℕ}
    (hb : 2 ≤ b) (base : A → Bool) (S : Finset A) (hS : k ≤ 6*S.card) (shade : Bool) :
    2^(k/(6*b)) * (univ.filter fun W : A → Fin b =>
      ∀ a ∈ S, (base a ^^ decide ((W a).val = 0)) ≠ shade).card ≤ Fintype.card (A → Fin b) := by
  classical
  let t := k / (6*b)
  let z : ℚ := 1 + 1/(b:ℚ)
  have hbp : 0 < b := by omega
  have hbq : (0:ℚ) < b := by exact_mod_cast hbp
  have hz : 1 ≤ z := le_add_of_nonneg_right (by positivity)
  let v (a : A) : Fin b := if base a = shade then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hv (a : A) : (base a ^^ decide ((v a).val = 0)) = shade := by
    cases ha : base a <;> cases shade <;> simp [v, ha]
  let w (a : A) (j : Fin b) : ℚ := if a ∈ S then z * (if j=v a then 0 else 1) else 1
  have hw (a : A) (j : Fin b) : 0 ≤ w a j := by
    dsimp only [w]; split
    · apply mul_nonneg (zero_le_one.trans hz); split <;> norm_num
    · norm_num
  have hsum (a : A) : ∑ j, w a j ≤ b := by
    by_cases h : a ∈ S
    · have he (j : Fin b) : (if j=v a then (0:ℚ) else 1) = 1 - if j=v a then 1 else 0 := by
        split <;> norm_num
      calc
        ∑ j, w a j = z * (∑ j : Fin b, if j=v a then (0:ℚ) else 1) := by
          simp only [w, if_pos h, mul_sum]
        _ = z * (b - (1:ℚ)) := by simp only [he, sum_sub_distrib]; simp
        _ ≤ b := by dsimp only [z]; field_simp; linarith
    · simp [w, h]
  have hmom : (∑ U : A → Fin b, ∏ a, w a (U a)) ≤ (Fintype.card (A → Fin b) : ℚ) := calc
    _ = ∏ a, ∑ j, w a j := (Fintype.prod_sum w).symm
    _ ≤ ∏ _a : A, (b : ℚ) := prod_le_prod (fun a _ => sum_nonneg fun j _ => hw a j) (fun a _ => hsum a)
    _ = _ := by simp
  have hzpow : (2:ℚ) ≤ z^b := calc
    _ = 1 + (b:ℚ)*(1/(b:ℚ)) := by field_simp; ring
    _ ≤ z^b := one_add_mul_le_pow (by linarith [show (0:ℚ) ≤ 1/(b:ℚ) by positivity]) _
  have hBt : b*t ≤ S.card := by
    have ht : t*(6*b) ≤ k := Nat.div_mul_le_self ..
    nlinarith only [ht, hS]
  let Bad := univ.filter fun U : A → Fin b => ∀ a ∈ S, (base a ^^ decide ((U a).val=0)) ≠ shade
  have hlower (U : A → Fin b) (hu : U ∈ Bad) : (2:ℚ)^t ≤ ∏ a, w a (U a) := calc
    _ ≤ (z^b)^t := pow_le_pow_left₀ (by norm_num) hzpow _
    _ = z^(b*t) := (pow_mul ..).symm
    _ ≤ z^S.card := pow_le_pow_right₀ hz hBt
    _ = ∏ a, w a (U a) := by
      dsimp only [w]; rw [Fintype.prod_ite_mem, ← prod_const]
      apply prod_congr rfl
      intro a ha
      have hn : U a ≠ v a := by
        intro he
        exact ((mem_filter.mp hu).2 a ha) (he ▸ hv a)
      simp [hn]
  have htail : (2:ℚ)^t * Bad.card ≤ (Fintype.card (A → Fin b) : ℚ) := calc
    _ = ∑ _U ∈ Bad, (2:ℚ)^t := by simp [mul_comm]
    _ ≤ ∑ U ∈ Bad, ∏ a, w a (U a) := sum_le_sum hlower
    _ ≤ ∑ U : A → Fin b, ∏ a, w a (U a) := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun U _ _ => prod_nonneg fun a _ => hw a (U a))
    _ ≤ _ := hmom
  exact_mod_cast htail

open scoped Classical in
/-- A single edit table caps edits on all physical traces and realizes both
colors on the exact addresses of every large repair test. -/
theorem sampleW {E A : Type*} [Fintype E] [Fintype A] [DecidableEq A] {k b s : ℕ}
    (T : Finset (Finset A)) (base : A → Bool) (sites : E → Finset (Fin k))
    (key : E → Fin k → A) (hb : 2 ≤ b)
    (hmul : ∀ e a, ((sites e).filter fun j => key e j = a).card ≤ 2)
    (hWbudget : Fintype.card E * 2^(k+1) < b^(s/2)) (hTbudget : 4*T.card < 2^(k/(6*b))) :
    ∃ W : A → Fin b, (∀ e, ((sites e).filter fun j => (W (key e j)).val=0).card < s) ∧
      (∀ S ∈ T, k ≤ 6*S.card → ∀ shade : Bool, ∃ a ∈ S, (base a ^^ decide ((W a).val=0)) = shade) := by
  classical
  let I := T × Bool
  let p := 2^(k/(6*b))
  let Z := Fintype.card (A → Fin b)
  have hZ : 0 < Z := by simp [Z]; exact pow_pos (by omega) _
  let miss (e : I) : Finset (A → Fin b) := if k ≤ 6*e.1.val.card then univ.filter fun U =>
    ∀ a ∈ e.1.val, (base a ^^ decide ((U a).val=0)) ≠ e.2 else ∅
  have hm (e : I) : p*(miss e).card ≤ Z := by
    by_cases he : k ≤ 6*e.1.val.card
    · simpa only [miss, if_pos he] using w_single_miss hb base e.1.val he e.2
    · simp [miss, he]
  let Failed := univ.biUnion miss
  have hfail : p*Failed.card ≤ (T.card*2)*Z := calc
    _ ≤ p*∑ e, (miss e).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ e, p*(miss e).card := mul_sum ..
    _ ≤ ∑ _e : I, Z := sum_le_sum fun e _ => hm e
    _ = _ := by simp [I]
  have hlower : 2*Failed.card < Z := by
    apply Nat.lt_of_mul_lt_mul_right (a := p)
    calc
      _ = 2*(p*Failed.card) := by ring
      _ ≤ 2*((T.card*2)*Z) := Nat.mul_le_mul_left 2 hfail
      _ = (4*T.card)*Z := by ring
      _ < p*Z := Nat.mul_lt_mul_of_pos_right hTbudget hZ
      _ = _ := mul_comm ..
  let CapBad := univ.filter fun W : A → Fin b => ∃ e, s ≤ ((sites e).filter fun j => (W (key e j)).val=0).card
  have hupper : 2*CapBad.card < Z := sampleCap_flat_half sites key hb hmul hWbudget
  have hboth : (Failed ∪ CapBad).card < (univ : Finset (A → Fin b)).card := by
    exact (card_union_le Failed CapBad).trans_lt (show Failed.card + CapBad.card < Z by omega)
  obtain ⟨W, _, hn⟩ := exists_mem_notMem_of_card_lt_card hboth
  refine ⟨W, fun e => lt_of_not_ge (fun he => hn (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, e, he⟩))), ?_⟩
  intro S hS hlarge shade
  by_contra! hnone
  apply hn
  apply mem_union_left
  refine mem_biUnion.mpr ⟨(⟨S,hS⟩,shade),mem_univ _,?_⟩
  simpa only [miss, if_pos hlarge, mem_filter, mem_univ, true_and] using hnone

end PC
