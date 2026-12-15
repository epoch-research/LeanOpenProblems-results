import Submission.PtBase

/-! # Expanding the marked weights with two trial divisors -/

open Finset Real
noncomputable section
namespace Erdos5.Av

variable {k l w X R z t h : ℕ} {P F : Finset ℕ} {x : Chart k}

/-- Outside `F` the indicator is always false; on `F` its two values are independent. -/
private lemma powerset_bool (hf : F ⊆ P) (g : ℕ → Bool → ℝ) :
    (∑ D ∈ F.powerset, ∏ p ∈ P, g p (decide (p ∈ D))) =
      ∏ p ∈ P, if p ∈ F then ∑ d, g p d else g p false := by
  simp_rw [Fintype.sum_bool]
  rw [← prod_sdiff hf,
      prod_ite_of_false (s := P \ F) (p := (· ∈ F)) (fun _ hp => (mem_sdiff.mp hp).2),
      prod_ite_of_true (s := F) (p := (· ∈ F)) (fun _ hp => hp), Finset.prod_add, mul_sum]
  refine sum_congr rfl fun D hD => ?_
  have hd := mem_powerset.mp hD
  rw [← prod_sdiff hf, ← prod_sdiff hd]
  refine congrArg₂ (· * ·) (prod_congr rfl fun p hp => ?_) ?_
  · simp [show p ∉ D from fun hm => (mem_sdiff.mp hp).2 (hd hm)]
  rw [mul_comm]
  exact congrArg₂ (· * ·) (prod_congr rfl fun p hp => by simp [hp])
    (prod_congr rfl fun p hp => by simp [(mem_sdiff.mp hp).2])

private lemma powerset_pair (hf : F ⊆ P) (g : ℕ → Bool → Bool → ℝ) :
    (∑ D ∈ F.powerset, ∑ E ∈ F.powerset,
      ∏ p ∈ P, g p (decide (p ∈ D)) (decide (p ∈ E))) =
      ∏ p ∈ P, if p ∈ F then ∑ d, ∑ e, g p d e else g p false false := by
  let u (p : ℕ) (d : Bool) := if p ∈ F then ∑ e, g p d e else g p d false
  calc
    _ = ∑ D ∈ F.powerset, ∏ p ∈ P, u p (decide (p ∈ D)) :=
      sum_congr rfl fun D _ => powerset_bool hf fun p => g p (decide (p ∈ D))
    _ = _ := by
      rw [powerset_bool hf u]
      exact prod_congr rfl fun p _ => by by_cases hp : p ∈ F <;> simp [u, hp]

private lemma pair_sum_mono {α : Type} {A B : Finset α} {f : α → α → ℝ}
    (hab : A ⊆ B) (hn : ∀ a b, 0 ≤ f a b) :
    (∑ a ∈ A, ∑ b ∈ A, f a b) ≤ ∑ a ∈ B, ∑ b ∈ B, f a b := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg hab ?_) ?_
  · exact fun a _ _ => sum_nonneg fun b _ => hn a b
  · exact sum_le_sum fun a _ => sum_le_sum_of_subset_of_nonneg hab fun b _ _ => hn a b

/-- Dropping both product cutoffs leaves only independent local choices. -/
private lemma cellAvg_sum (hf : F ⊆ P) (r s : Levels k l) :
    (∑ a ∈ cut P k R, ∑ b ∈ cut P k R, ∑ D ∈ trial F R, ∑ E ∈ trial F R,
      ∏ p ∈ P, cellAvg x z t h r s p (a p) (b p) (decide (p ∈ D)) (decide (p ∈ E))) ≤
      ∏ p ∈ P, ∑ a, ∑ b, cells x F z t h r s p a b := by
  have hc : cut P k R ⊆ box P k := filter_subset _ _
  have ht : trial F R ⊆ F.powerset := filter_subset _ _
  have hn (a b : Pick k) (D E : Finset ℕ) : 0 ≤
      ∏ p ∈ P, cellAvg x z t h r s p (a p) (b p) (decide (p ∈ D)) (decide (p ∈ E)) :=
    prod_nonneg fun p _ => div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  rw [← box_pair P (cells x F z t h r s)]
  refine le_trans (pair_sum_mono hc (fun a b => sum_nonneg fun D _ =>
    sum_nonneg fun E _ => hn a b D E)) ?_
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  exact (pair_sum_mono ht (hn a b)).trans_eq
    (powerset_pair hf fun p => cellAvg x z t h r s p (a p) (b p))

private lemma watch_expand (hf : F ⊆ P) (r s : Levels k l) :
    watch w X h (fun n => scale x P z R r n t * scale x P z R s n t * (polyY F R h n)^2) =
      ∑ a ∈ cut P k R, ∑ b ∈ cut P k R, ∑ D ∈ trial F R, ∑ E ∈ trial F R,
        watch w X h (fun n => ∏ p ∈ P,
          cell x z t h r s p (a p) (b p) (decide (p ∈ D)) (decide (p ∈ E)) n) := by
  have hsub {D : Finset ℕ} (hD : D ∈ trial F R) : D ⊆ P :=
    (mem_powerset.mp (mem_filter.mp hD).1).trans hf
  simp only [watch, scale, polyY, sq, sum_mul_sum (cut P k R) (cut P k R),
    sum_mul_sum (trial F R) (trial F R)]
  simp only [sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun D hD => ?_
  rw [sum_comm]
  refine sum_congr rfl fun E hE => sum_congr rfl fun n _ => ?_
  simp only [cell, prod_mul_distrib, decide_eq_true_eq, prod_ite_mem,
    inter_eq_right.mpr (hsub hD), inter_eq_right.mpr (hsub hE)]

/-- Sum the cellwise CRT bound and remove all four cutoffs from its main term. -/
theorem cell_expand {k l w X R z t h : ℕ} {P F : Finset ℕ} {x : Chart k}
    (hp : ∀ p ∈ P, p.Prime ∧ k < p) (hf : F ⊆ P) (r s : Levels k l)
    (hcrt : ∀ {a b : Pick k}, a ∈ cut P k R → b ∈ cut P k R →
    ∀ {D E : Finset ℕ}, D ∈ trial F R → E ∈ trial F R →
    watch w X h (fun n => ∏ p ∈ P, cell x z t h r s p (a p) (b p) (decide (p ∈ D)) (decide (p ∈ E)) n) ≤
      X * (Sift.den w)^2 * sing h * (∏ p ∈ P, cellAvg x z t h r s p (a p) (b p) (decide (p ∈ D)) (decide (p ∈ E))) +
        (primorial w:ℝ) * (R:ℝ)^4) :
    watch w X h (fun n => scale x P z R r n t * scale x P z R s n t * (polyY F R h n)^2) ≤
      X * (Sift.den w)^2 * sing h * (∏ p ∈ P, ∑ a, ∑ b, cells x F z t h r s p a b) +
        (primorial w:ℝ) * (R:ℝ)^10 := by
  let c := X * (Sift.den w)^2 * sing h
  let e := (primorial w:ℝ) * (R:ℝ)^4
  let M (a b : Pick k) (D E : Finset ℕ) :=
    ∏ p ∈ P, cellAvg x z t h r s p (a p) (b p) (decide (p ∈ D)) (decide (p ∈ E))
  rw [watch_expand hf r s]
  calc
    _ ≤ ∑ a ∈ cut P k R, ∑ b ∈ cut P k R, ∑ D ∈ trial F R, ∑ E ∈ trial F R,
          (c * M a b D E + e) :=
      sum_le_sum fun a ha => sum_le_sum fun b hb =>
        sum_le_sum fun D hD => sum_le_sum fun E hE => hcrt ha hb hD hE
    _ = c * (∑ a ∈ cut P k R, ∑ b ∈ cut P k R, ∑ D ∈ trial F R, ∑ E ∈ trial F R, M a b D E) +
        (cut P k R).card * ((cut P k R).card * ((trial F R).card * ((trial F R).card * e))) := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul]
      simp only [← mul_sum]
    _ ≤ _ := by
      have hs : 0 ≤ sing h := by
        refine prod_nonneg fun p hmem => inv_nonneg.mpr (sub_nonneg.mpr ?_)
        have h1 : 1 ≤ (p:ℝ) := Nat.one_le_cast.mpr (Nat.prime_of_mem_primeFactors hmem).pos
        simpa only [div_one] using one_div_le_one_div_of_le zero_lt_one h1
      have hc : 0 ≤ c := mul_nonneg (mul_nonneg (Nat.cast_nonneg X) (sq_nonneg _)) hs
      refine add_le_add (mul_le_mul_of_nonneg_left (cellAvg_sum hf r s) hc) ?_
      have ha : ((cut P k R).card:ℝ) ≤ (R:ℝ)^2 := by exact_mod_cast cut_card (R := R) hp
      have hd : ((trial F R).card:ℝ) ≤ R := by
        rw [Nat.cast_le]
        refine prime_sets_card fun D hD => ⟨?_, (mem_filter.mp hD).2⟩
        have hsub : D ⊆ F := mem_powerset.mp (mem_filter.mp hD).1
        exact fun p hmem => (hp p (hf (hsub hmem))).1
      calc
        _ ≤ (R:ℝ)^2 * ((R:ℝ)^2 * (R * (R * e))) := by unfold e; gcongr
        _ = _ := by unfold e; ring

end Erdos5.Av
