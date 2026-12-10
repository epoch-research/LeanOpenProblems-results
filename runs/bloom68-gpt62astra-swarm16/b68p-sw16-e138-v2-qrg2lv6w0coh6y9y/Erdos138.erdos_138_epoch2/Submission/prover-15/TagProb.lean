import Mathlib

/-! Finite independent sparse table bits, with bounds via exponential score functions. -/

namespace Erdos138.TagProb

open Finset

variable {A : Type*} [Fintype A]

/-- Probability of a predicate on independent uniform labels. -/
noncomputable def Pr (R : ℕ) (P : (A → Fin R) → Prop) : ℝ := by
  classical
  exact (∑ x, if P x then (1 : ℝ) else 0) / (R:ℝ)^(Fintype.card A)

lemma pr_mono {R : ℕ} {P Q : (A → Fin R) → Prop} (h : ∀ σ, P σ → Q σ) :
    Pr R P ≤ Pr R Q := by
  classical
  unfold Pr
  gcongr with x hx
  by_cases h1 : P x
  · simp [h1, h x h1]
  · simp [h1]; split <;> norm_num

/-- Finite union bound in existence form. -/
lemma exists_avoid {R : ℕ} (hR : 2 ≤ R) {ι : Type*} (s : Finset ι)
    (bad : ι → (A → Fin R) → Prop) (hs : (∑ i ∈ s, Pr R (bad i)) < 1) :
    ∃ σ, ∀ i ∈ s, ¬ bad i σ := by
  classical
  by_contra! hn
  have hden : 0 < (R:ℝ)^(Fintype.card A) := by positivity
  simp only [Pr, ← Finset.sum_div] at hs
  rw [div_lt_iff₀ hden, one_mul, Finset.sum_comm] at hs
  apply hs.not_ge
  calc (R:ℝ)^(Fintype.card A) = ∑ _ : A → Fin R, (1:ℝ) := by simp
       _ ≤ _ := by
        apply sum_le_sum
        intro x _
        obtain ⟨i, hi, hbad⟩ := hn x
        simpa [hbad] using (Finset.single_le_sum (f := fun j ↦ if bad j x then (1:ℝ) else 0)
          (fun j _ ↦ by split <;> norm_num) hi)

/-- A multiplicative-score (Markov) bound. Empty-coordinate case is included. -/
private lemma markov {R : ℕ} (hR : 2 ≤ R) (P : (A → Fin R) → Prop) (t : ℝ) (ht : 0 < t)
    (w : A → Fin R → ℝ) (hn : ∀ i j, 0 ≤ w i j)
    (hP : ∀ σ, P σ → t ≤ ∏ i, w i (σ i)) :
    Pr R P ≤ (∏ i, ((∑ j, w i j) / (R:ℝ))) / t := by
  classical
  have hden : 0 < (R:ℝ)^(Fintype.card A) := by positivity
  rw [Pr, le_div_iff₀ ht, div_mul_eq_mul_div, div_le_iff₀ hden, Finset.sum_mul]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, div_mul_cancel₀ _ hden.ne', Fintype.prod_sum]
  apply sum_le_sum
  intro σ _
  split_ifs with h
  · simpa using hP σ h
  · simpa using Finset.prod_nonneg (s:=univ) (fun i _ ↦ hn i (σ i))

private lemma product_event_weight [DecidableEq A] {R : ℕ} (s : Finset A) (P : A → Fin R → Prop)
    [DecidableRel P] (c : ℝ) (σ : A → Fin R) :
    (∏ i, (if i ∈ s ∧ P i (σ i) then c else 1)) = c ^ (s.filter fun i ↦ P i (σ i)).card := by
  classical
  rw [Finset.prod_ite]
  simp only [prod_const, one_pow, mul_one]
  congr 2
  ext x
  simp

/-- An upper-tail bound for the number of zero labels in a finite set. -/
theorem pr_many_flips {R : ℕ} (hR : 2 ≤ R) (S : Finset A) (u : ℝ) :
    Pr R (fun σ ↦ u ≤ (((S.filter (fun x ↦ (σ x).val = 0)).card):ℝ)) ≤
    (2:ℝ)^S.card / (R:ℝ)^u := by
  classical
  let _ : NeZero R := ⟨by omega⟩
  have hR1 : (1:ℝ) ≤ R := by exact_mod_cast (by omega : 1 ≤ R)
  have hR' : (0:ℝ) < R := by positivity
  let w := fun (i : A) (y : Fin R) ↦ if i ∈ S ∧ y.val = 0 then (R:ℝ) else 1
  have hw : ∀ i j, 0 ≤ w i j := by intro _ _; dsimp [w]; split <;> positivity
  refine (markov hR _ _ (Real.rpow_pos_of_pos hR' u) w hw ?_).trans ?_
  · intro σ hp
    change (_:ℝ) ≤ ∏ i, if i ∈ S ∧ (σ i).val = 0 then (R:ℝ) else 1
    rw [product_event_weight S (fun _ (y : Fin R) ↦ y.val = 0) (R:ℝ) σ]
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hR1 hp
  · gcongr
    calc (∏ i, (∑ j, w i j) / (R:ℝ)) ≤ ∏ i, if i∈S then (2:ℝ) else 1 := by
           apply prod_le_prod
           · intro i _; exact div_nonneg (sum_nonneg fun j _ ↦ hw i j) hR'.le
           · intro i _
             by_cases hi : i ∈ S
             · rw [if_pos hi, div_le_iff₀ hR']
               calc ∑ j, w i j ≤ ∑ j : Fin R, ((1:ℝ) + if j = 0 then (R:ℝ) else 0) := by
                      apply sum_le_sum; intro j _
                      by_cases hj : j = 0 <;> simp [w, hi, Fin.val_eq_zero_iff, hj]
                    _ = 2*(R:ℝ) := by simp [Finset.sum_add_distrib]; ring
             · simp [w, hi, hR'.ne']
         _ = _ := by rw [Finset.prod_ite]; simp

/-- Lower-tail bound allowing an arbitrary desired bit at each distinct key. -/
theorem pr_few_matches {R : ℕ} (hR : 2 ≤ R) (S : Finset A) (desired : A → Bool) :
    Pr R (fun σ ↦ (((S.filter (fun x ↦ decide ((σ x).val = 0) = desired x)).card):ℝ) <
        (S.card:ℝ)/(4*(R:ℝ))) ≤ Real.exp (-(S.card:ℝ)/(4*(R:ℝ))) := by
  classical
  let _ : NeZero R := ⟨by omega⟩
  have hR' : (0:ℝ) < R := by positivity
  let P := fun (i:A) (y : Fin R) ↦ decide (y.val = 0) = desired i
  let w := fun (i:A) (y : Fin R) ↦ if i ∈ S ∧ P i y then (1/2:ℝ) else 1
  have hw : ∀ i j, 0 ≤ w i j := by intro _ _; dsimp [w]; split <;> norm_num
  let v := (S.card:ℝ)/(4*(R:ℝ))
  refine (markov hR _ (Real.exp (-v)) (Real.exp_pos _) w hw ?_).trans ?_
  · intro σ hp
    rw [show (∏ i, w i (σ i)) = (1/2:ℝ) ^ (S.filter (fun i ↦ P i (σ i))).card from
      product_event_weight S P (1/2) σ]
    let n := (S.filter (fun i ↦ P i (σ i))).card
    have hnv : (n:ℝ) ≤ v := le_of_lt hp
    have hhalf : Real.exp (-1) ≤ (1/2:ℝ) := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      norm_num
      exact_mod_cast Real.add_one_le_exp (1 : ℝ)
    calc Real.exp (-v) ≤ Real.exp ((n:ℝ)*(-1)) := by gcongr; linarith
         _ = (Real.exp (-1))^n := Real.exp_nat_mul _ _
         _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hhalf _
  · have hsingle (i:A) : (∑ j, w i j) / (R:ℝ) ≤
        if i∈S then Real.exp (-(1/(2*(R:ℝ)))) else 1 := by
      by_cases hi : i∈S
      · rw [if_pos hi]
        obtain ⟨a, ha⟩ : ∃ a : Fin R, P i a := by
          cases h : desired i with
          | false => exact ⟨⟨1, by omega⟩, by simp [P, h]⟩
          | true => exact ⟨0, by simp [P, h]⟩
        refine le_trans ?_ (Real.one_sub_le_exp_neg _)
        rw [div_le_iff₀ hR']
        calc ∑ j, w i j ≤ ∑ j : Fin R, ((1:ℝ) - if j = a then 1/2 else 0) := by
                refine sum_le_sum fun j _ ↦ ?_
                by_cases hja : j = a
                · subst j; simp [w, hi, ha]; norm_num
                · simp [w, hi, hja]; split <;> norm_num
             _ = _ := by simp [Finset.sum_sub_distrib]; field_simp
      · simp [w, hi, hR'.ne']
    rw [div_le_iff₀ (Real.exp_pos _), ← Real.exp_add]
    calc (∏ i, (∑ j, w i j)/(R:ℝ)) ≤ ∏ i, if i∈S then Real.exp (-(1/(2*(R:ℝ)))) else 1 := by
           exact prod_le_prod (fun i _ ↦ div_nonneg (sum_nonneg fun j _ ↦ hw i j) hR'.le) (fun i _ ↦ hsingle i)
         _ = _ := by
           rw [Finset.prod_ite]
           simp only [prod_const, one_pow, mul_one, filter_mem_eq_inter, univ_inter, ← Real.exp_nat_mul]
           congr 1; dsimp [v]; ring

end Erdos138.TagProb
