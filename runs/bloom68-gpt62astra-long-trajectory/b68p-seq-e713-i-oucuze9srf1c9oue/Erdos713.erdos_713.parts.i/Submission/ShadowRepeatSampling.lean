import Submission.ShadowMomentSampling

/-! Cubically weighted independent sampling within one finite block. Slots are
grouped into disjoint rows of three; every row has the same triple marginal. -/
namespace Shadow713.Trace.Repeat
open Finset Function Moment
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {I P : Type*} [Fintype I] {A : Finset P}

def pairHit (bad : Finset (P × P)) (f : I → A) :=
  ∃ i j, i ≠ j ∧ ((f i).val,(f j).val) ∈ bad

def tripleHit (D : Finset (Finset P)) (f : I → A) :=
  ∃ u ∈ D, ∃ i j l, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ (f i).val ∈ u ∧ (f j).val ∈ u ∧ (f l).val ∈ u

def failure (bad : Finset (P × P)) (D : Finset (Finset P)) (f : I → A) :=
  pairHit bad f ∨ tripleHit D f

private theorem prob_in (u : Finset P) : prob (fun a : A ↦ a.val ∈ u) ≤ u.card / (A.card : ℝ) := by
  rw [prob_eq,Fintype.card_coe]; gcongr
  apply card_le_card_of_injOn (fun a : A ↦ a.val) _ Subtype.val_injective.injOn
  intro a ha; simpa using ha

variable [DecidableEq I]

private theorem pairHit_prob [Nonempty A] (bad : Finset (P × P)) :
    prob (pairHit (I := I) (A := A) bad) ≤ (Fintype.card I : ℝ)^2 * bad.card * (1/(A.card : ℝ))^2 := by
  let E (a : (I × I) × (P × P)) (f : I → A) :=
    a.1.1 ≠ a.1.2 ∧ (f a.1.1).val = a.2.1 ∧ (f a.1.2).val = a.2.2
  have he (x : P) : prob (fun a : A ↦ a.val = x) ≤ 1 / (A.card : ℝ) := by simpa using prob_in (A := A) {x}
  have hE (a) : prob (E a) ≤ (1 / (A.card : ℝ))^2 := by
    by_cases h : a.1.1 = a.1.2
    · simp [E,h,prob_eq]
    refine (prob_mono (fun f (hf : E a f) ↦ hf.2)).trans ?_
    rw [prob_two h (fun x : A ↦ x.val = a.2.1) (fun x : A ↦ x.val = a.2.2),sq]
    gcongr <;> first | exact prob_nonneg _ | exact he _
  have hb := prob_union_bound (P := pairHit (I := I) (A := A) bad) (univ ×ˢ bad) E (by
    rintro f ⟨i,j,hij,hm⟩; exact ⟨((i,j),_),mem_product.mpr ⟨mem_univ _,hm⟩,hij,rfl,rfl⟩)
  simpa [sq] using hb.trans (sum_le_sum fun a _ ↦ hE a)

private theorem tripleHit_prob [Nonempty A] (D : Finset (Finset P)) (hd : ∀ u ∈ D, u.card ≤ 3) :
    prob (tripleHit (I := I) (A := A) D) ≤ (Fintype.card I : ℝ)^3 * D.card * (3 / (A.card : ℝ))^3 := by
  let E (a : (I × I × I) × Finset P) (f : I → A) :=
    let i := a.1.1; let j := a.1.2.1; let l := a.1.2.2
    i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ (f i).val ∈ a.2 ∧ (f j).val ∈ a.2 ∧ (f l).val ∈ a.2
  have hE (a) (ha : a.2 ∈ D) : prob (E a) ≤ (3 / (A.card : ℝ))^3 := by
    by_cases h₁ : a.1.1 = a.1.2.1
    · simp [E,h₁,prob_eq]; positivity
    by_cases h₂ : a.1.1 = a.1.2.2
    · simp [E,h₂,prob_eq]; positivity
    by_cases h₃ : a.1.2.1 = a.1.2.2
    · simp [E,h₃,prob_eq]; positivity
    have hu : prob (fun x : A ↦ x.val ∈ a.2) ≤ 3 / (A.card : ℝ) := (prob_in _).trans (by gcongr; exact_mod_cast hd _ ha)
    refine (prob_mono (fun f (hf : E a f) ↦ hf.2.2.2)).trans ?_
    rw [prob_three _ _ _ h₁ h₂ h₃ (fun x : A ↦ x.val ∈ a.2) (fun x : A ↦ x.val ∈ a.2)
      (fun x : A ↦ x.val ∈ a.2),show (3 / (A.card : ℝ))^3 = (3 / A.card)*(3 / A.card)*(3 / A.card) by ring]
    gcongr <;> exact prob_nonneg _
  have hb := prob_union_bound (P := tripleHit (I := I) (A := A) D) (univ ×ˢ D) E (by
    rintro f ⟨u,hu,i,j,l,hij,hil,hjl,hi,hj,hl⟩
    exact ⟨((i,j,l),u),mem_product.mpr ⟨mem_univ _,hu⟩,hij,hil,hjl,hi,hj,hl⟩)
  simpa [pow_succ,mul_assoc] using hb.trans (sum_le_sum fun a ha ↦ hE a (mem_product.mp ha).2)

/-- Multiplication by the cubic block mass clears all denominators. -/
theorem failure_budget [Nonempty A] (bad : Finset (P × P)) (D : Finset (Finset P)) (hd : ∀ u ∈ D, u.card ≤ 3) :
    prob (failure (I := I) (A := A) bad D) * (A.card : ℝ)^3 ≤
      (Fintype.card I : ℝ)^2 * bad.card * A.card + 27*(Fintype.card I : ℝ)^3 * D.card := by
  have hh := (prob_split (P := failure (I := I) (A := A) bad D) (Q := pairHit bad) (R := tripleHit D)
    (fun _ h ↦ h)).trans (add_le_add (pairHit_prob bad) (tripleHit_prob D hd))
  have ha : (A.card : ℝ) ≠ 0 := by exact_mod_cast (show A.card ≠ 0 by simpa using Fintype.card_ne_zero (α := A))
  calc _ ≤ _ := mul_le_mul_of_nonneg_right hh (pow_nonneg (Nat.cast_nonneg _) 3)
       _ = _ := by field_simp; ring

variable {m : ℕ}

/-- The `j`-th ordered triple in the sample of `3 m` slots. -/
def sampleRow (f : Fin m × Fin 3 → A) (j : Fin m) (l : Fin 3) : P := (f (j,l)).val

private theorem row_prob [Nonempty A] (thin : Finset (Fin 3 → P))
    (hon : ∀ t ∈ thin, ∀ i, t i ∈ A) (j : Fin m) :
    prob (fun f : Fin m × Fin 3 → A ↦ sampleRow f j ∈ thin) = thin.card / (A.card : ℝ)^3 := by
  let Q (t : Fin 3 → A) := (fun i ↦ (t i).val) ∈ thin
  have he : prob (fun f : Fin m × Fin 3 → A ↦ sampleRow f j ∈ thin) = prob (fun g : Fin m → Fin 3 → A ↦ Q (g j)) :=
    avg_equiv (Equiv.curry (Fin m) (Fin 3) A) (fun g ↦ bit (Q (g j)))
  have hm : prob (fun g : Fin m → Fin 3 → A ↦ Q (g j)) = prob Q := by
    simpa using prob_restrict ({j} : Finset (Fin m)) (fun _ ↦ Q)
  let dq : DecidablePred Q := Classical.decPred Q
  have hc : (univ.filter Q).card = thin.card := by
    apply card_bij (fun (t : Fin 3 → A) _ i ↦ (t i).val)
    · intro t ht; simpa only [mem_filter,mem_univ,true_and,Q] using ht
    · intro a _ b _ h; funext i; exact Subtype.ext (congr_fun h i)
    · intro t ht; exact ⟨fun i ↦ ⟨t i,hon t ht i⟩,by simpa only [mem_filter,mem_univ,true_and,Q] using ht,rfl⟩
  rw [he,hm,prob_eq,hc]; simp

/-- A clean sample has at most two exceptional rows. Expectation compares
this with the exact one-row marginal, with the defect paid in cubic mass. -/
theorem sample_budget (m : ℕ) (hm : 0 < m) (A : Finset P) (thin : Finset (Fin 3 → P))
    (hon : ∀ t ∈ thin, ∀ i, t i ∈ A) (bad : Finset (P × P)) (D : Finset (Finset P))
    (hd : ∀ u ∈ D, u.card ≤ 3) (hgood : ∀ f : Fin m × Fin 3 → A, ¬ failure bad D f →
      (univ.filter fun j ↦ sampleRow f j ∈ thin).card ≤ 2) :
    (thin.card : ℝ) ≤ (2/(m : ℝ))*(A.card : ℝ)^3 +
      (3*(m : ℝ))^2 * bad.card * A.card + 27*(3*(m : ℝ))^3 * D.card := by
  by_cases hA : A.card = 0
  · have ht : thin = ∅ := eq_empty_iff_forall_notMem.mpr fun t ht ↦ notMem_empty _ ((card_eq_zero.mp hA) ▸ hon t ht 0)
    rw [ht,card_empty,hA]; simp; positivity
  have : Nonempty A := (card_pos.mp (Nat.pos_of_ne_zero hA)).to_subtype
  let F := failure (I := Fin m × Fin 3) (A := A) bad D
  have hr (f : Fin m × Fin 3 → A) : (∑ j, bit (sampleRow f j ∈ thin)) ≤ 2+(m : ℝ)*bit (F f) := by
    have he : (∑ j, bit (sampleRow f j ∈ thin)) = ((univ.filter (fun j ↦ sampleRow f j ∈ thin)).card : ℝ) := by
      simp only [card_filter,bit,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
      apply sum_congr rfl; intro j _; split_ifs <;> rfl
    rw [he]; by_cases hf : F f
    · have hh : (univ.filter (fun j ↦ sampleRow f j ∈ thin)).card ≤ m := (card_filter_le ..).trans (by simp)
      simp [bit,hf]; linarith only [show ((univ.filter (fun j ↦ sampleRow f j ∈ thin)).card : ℝ) ≤ m by exact_mod_cast hh]
    · simpa [bit,hf] using (show ((univ.filter (fun j ↦ sampleRow f j ∈ thin)).card : ℝ) ≤ 2 by exact_mod_cast hgood f hf)
  have ht : (m : ℝ)*(thin.card/(A.card : ℝ)^3) ≤ 2 + m*prob F := calc
    _ = ∑ j : Fin m, prob (fun f : Fin m × Fin 3 → A ↦ sampleRow f j ∈ thin) := by simp_rw [row_prob thin hon]; simp
    _ = avg (fun f : Fin m × Fin 3 → A ↦ ∑ j, bit (sampleRow f j ∈ thin)) := by
      simp only [avg,prob,← sum_div]; rw [sum_comm]
    _ ≤ avg (fun f ↦ 2+(m : ℝ)*bit (F f)) := avg_mono hr
    _ = _ := by rw [avg_add,avg_const]; simp only [avg,prob,← mul_sum,mul_div_assoc]
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have ha' : 0 < (A.card : ℝ)^3 := by exact_mod_cast pow_pos (Nat.pos_of_ne_zero hA) 3
  have h₁ : thin.card / (A.card : ℝ)^3 ≤ (2/(m : ℝ)) + prob F := by
    apply le_of_mul_le_mul_left (a := (m:ℝ)) _ hm'
    rwa [mul_add,mul_div_cancel₀ _ hm'.ne']
  have hb := failure_budget (I := Fin m × Fin 3) (A := A) bad D hd
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat] at hb
  rw [mul_comm (m:ℝ) 3] at hb
  have hh := (div_le_iff₀ ha').mp h₁
  dsimp only [F] at hh; rw [add_mul] at hh
  rw [add_assoc]; exact hh.trans (add_le_add_right hb _)

end
end Shadow713.Trace.Repeat
