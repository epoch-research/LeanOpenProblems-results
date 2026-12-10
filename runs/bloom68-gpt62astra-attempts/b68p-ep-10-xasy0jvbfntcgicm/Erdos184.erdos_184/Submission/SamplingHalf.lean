import Submission.Core

/-! Finite half-sampling for a list of possibly overlapping test sets.  The
probability space is just the powerset, with each of its members counted once.
The exponential moment is a product of two rational weights. -/

open Finset
open scoped Classical
namespace EGSolve.Sampling

variable {V : Type*}

private noncomputable def moment (B S R : Finset V) (a b : ℝ) : ℝ :=
  (∏ x ∈ R, if x ∈ S then a else 1) * ∏ x ∈ B \ R, if x ∈ S then b else 1

private lemma moment_nonneg (B S R : Finset V) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ moment B S R a b := by
  unfold moment
  positivity

private lemma moment_sum {S B : Finset V} (hs : S ⊆ B) (a b : ℝ) :
    (∑ R ∈ B.powerset, moment B S R a b) = 2^B.card * ((a+b)/2)^S.card := by
  classical
  unfold moment
  rw [← prod_add]
  change (∏ x ∈ B, ((if x ∈ S then a else 1) + (if x ∈ S then b else 1))) = _
  simp_rw [show ∀ x : V, (if x ∈ S then a else 1) + (if x ∈ S then b else 1) =
    (if x ∈ S then a+b else 2) by intro x; split <;> norm_num]
  rw [prod_ite]
  simp only [prod_const, filter_mem_eq_inter, inter_eq_right.mpr hs]
  have hneg : B.filter (fun x => x ∉ S) = B \ S := by ext; simp
  rw [hneg, ← card_sdiff_add_card_eq_card hs, pow_add, div_pow]
  field_simp

private lemma moment_inter {B S R : Finset V} (hs : S ⊆ B) (a b : ℝ) :
    moment B S R a b = a^(S ∩ R).card * b^(S \ R).card := by
  classical
  simp only [moment, prod_ite, prod_const, one_pow, mul_one, filter_mem_eq_inter]
  rw [inter_comm R S]
  congr 3
  ext x
  simp only [mem_inter, mem_sdiff]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hs h.1,h.2⟩,h.1⟩⟩

private lemma lower_of_moment_lt_one {i j : ℕ}
    (h : ((4/5 : ℝ)^2)^i * (5/4 : ℝ)^j < 1) : j ≤ 2*i := by
  by_contra! hn
  have hmul : (1 : ℝ) ≤ ((4/5 : ℝ)^2)^i * (5/4 : ℝ)^j := calc
    _ = ((4/5 : ℝ)^2)^i * (5/4 : ℝ)^(2*i) := by
      rw [pow_mul, ← mul_pow]; norm_num
    _ ≤ _ := by gcongr; norm_num
  linarith

/-- Every sufficiently large test gets at least a third of its sites on each side. -/
def Balanced (F : Finset (Finset V)) (m : ℕ) (R : Finset V) : Prop :=
  ∀ S ∈ F, m ≤ S.card → S.card ≤ 3*(S ∩ R).card ∧ S.card ≤ 3*(S \ R).card

/-- A two-sided Chernoff/union bound for a fair vertex sample, in counting
form. The failure probability is at most `2*|F|/2^l` at test size `16*l`. -/
theorem half_sample_tail (B : Finset V) (F : Finset (Finset V)) (l : ℕ)
    (hsub : ∀ S ∈ F, S ⊆ B) :
    (B.powerset.filter (fun R => ¬ Balanced F (16*l) R)).card * 2^l ≤ 2*F.card*B.powerset.card := by
  classical
  let a : ℝ := (4/5)^2
  let b : ℝ := 5/4
  let r : ℝ := (a+b)/2
  let T := F.filter fun S => 16*l ≤ S.card
  let p := fun R : Finset V => ∑ S ∈ T, (moment B S R a b + moment B S R b a)
  have ha : 0 ≤ a := by norm_num [a]
  have hb : 0 ≤ b := by norm_num [b]
  have hsmall (S) (hS : S ∈ T) : r^S.card ≤ (1/2 : ℝ)^l := calc
    _ ≤ r^(16*l) := pow_le_pow_of_le_one (by norm_num [r,a,b]) (by norm_num [r,a,b])
      (mem_filter.mp hS).2
    _ = (r^16)^l := pow_mul ..
    _ ≤ _ := by gcongr; norm_num [r,a,b]
  have hav : (∑ R ∈ B.powerset, p R) ≤ 2*F.card * 2^B.card * (1/2 : ℝ)^l := calc
    _ = ∑ S ∈ T, (2^B.card * r^S.card + 2^B.card * r^S.card) := by
      dsimp only [p]; rw [sum_comm]
      apply sum_congr rfl; intro S hS
      rw [sum_add_distrib, moment_sum (hsub S (mem_filter.mp hS).1),
        moment_sum (hsub S (mem_filter.mp hS).1), add_comm b a]
    _ ≤ ∑ _S ∈ T, (2^B.card * (1/2 : ℝ)^l + 2^B.card * (1/2 : ℝ)^l) := by
      gcongr with S hS <;> exact hsmall S hS
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul]
      have ht : (T.card:ℝ) ≤ F.card := by exact_mod_cast card_filter_le (s := F) (p := fun S => 16*l ≤ S.card)
      calc _ ≤ (F.card:ℝ) * (2^B.card*(1/2 : ℝ)^l + 2^B.card*(1/2 : ℝ)^l) := by gcongr
           _ = _ := by ring
  have good (R : Finset V) (hp : p R < 1) : Balanced F (16*l) R := by
    intro S hS hs
    have hST : S ∈ T := mem_filter.mpr ⟨hS,hs⟩
    have hle := (single_le_sum (fun i (_ : i ∈ T) => add_nonneg (moment_nonneg B i R ha hb)
      (moment_nonneg B i R hb ha)) hST).trans_lt hp
    have h₁ : moment B S R a b < 1 := lt_of_le_of_lt (le_add_of_nonneg_right (moment_nonneg _ _ _ hb ha)) hle
    have h₂ : moment B S R b a < 1 := lt_of_le_of_lt (le_add_of_nonneg_left (moment_nonneg _ _ _ ha hb)) hle
    rw [moment_inter (hsub S hS)] at h₁ h₂
    rw [mul_comm] at h₂
    have := lower_of_moment_lt_one h₁
    have := lower_of_moment_lt_one h₂
    have := card_sdiff_add_card_inter S R
    omega
  let E := B.powerset.filter (fun R => ¬ Balanced F (16*l) R)
  have hbad : (E.card:ℝ) ≤ ∑ R ∈ B.powerset, p R := calc
    _ = ∑ _R ∈ E, (1:ℝ) := by simp
    _ ≤ ∑ R ∈ E, p R := sum_le_sum fun R hR => le_of_not_gt fun hp => (mem_filter.mp hR).2 (good R hp)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun R _ _ => sum_nonneg fun S _ =>
      add_nonneg (moment_nonneg B S R ha hb) (moment_nonneg B S R hb ha)
  have hh := hbad.trans hav
  rw [one_div_pow, ← div_eq_mul_one_div] at hh
  have hh' := (le_div_iff₀ (by positivity)).mp hh
  rw [card_powerset]
  exact_mod_cast hh'

/-- A fair two-coloring balances in *both* directions all tests of size at
least `16*l` provided there are fewer than `2^l / 2` tests. No independence
between tests is needed. -/
theorem exists_balanced {B : Finset V} (F : Finset (Finset V)) (l : ℕ)
    (hsub : ∀ S ∈ F, S ⊆ B) (hcount : 2*F.card < 2^l) :
    ∃ R ⊆ B, ∀ S ∈ F, 16*l ≤ S.card →
      S.card ≤ 3*(S ∩ R).card ∧ S.card ≤ 3*(S \ R).card := by
  classical
  by_contra hnone
  have hbad (R) (hR : R ∈ B.powerset) : ¬ Balanced F (16*l) R := fun h => hnone ⟨R,mem_powerset.mp hR,h⟩
  have ht := half_sample_tail B F l hsub
  rw [filter_true_of_mem hbad,mul_comm (B.powerset.card)] at ht
  exact (Nat.mul_lt_mul_of_pos_right hcount (by rw [card_powerset]; positivity)).not_ge ht

end EGSolve.Sampling
