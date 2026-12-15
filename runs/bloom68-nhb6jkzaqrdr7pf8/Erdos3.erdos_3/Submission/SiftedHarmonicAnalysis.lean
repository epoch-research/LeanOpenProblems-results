import Submission.CoprimeCyclicEmbedding
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Balance

/-!
# Sifted Harmonic Analysis and Pointwise Positivity of Smoothed Progressions on Finite Abelian Groups

This file develops the foundational tools on a finite abelian group `G`:
1. Translation and negation invariance of `𝔼 x : G, f x`.
2. Normalized convolution `nConv` and cross-correlation `nCorr`.
3. Normalized indicator measures `muSet A` and their exact identities (`expect_muSet = 1`,
   `muSet_sq_eq`, and `expect_mem_sub_eq_nConv_muSet`).
4. The elementary pointwise inequality `1 - ∑ i ∈ s, (1 - f i) ≤ ∏ i ∈ s, f i` for `f i ∈ [0, 1]`
   and its consequence: Pointwise Positivity of Smoothed `k`-APs.
5. Sifted intersection sets `siftedSet A t` and the `p`-th power expansion of `nCorr` / `nConv`.
-/

namespace Erdos3

open Finset Function
open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G]

/- ### 1. Translation and Negation Invariance of Expectation -/

lemma expect_add_right (f : G → ℝ) (b : G) :
    (𝔼 x : G, f (x + b)) = 𝔼 x : G, f x :=
  Fintype.expect_equiv (Equiv.addRight b) (fun x ↦ f (x + b)) f (fun _ ↦ rfl)

lemma expect_add_left (f : G → ℝ) (b : G) :
    (𝔼 x : G, f (b + x)) = 𝔼 x : G, f x :=
  Fintype.expect_equiv (Equiv.addLeft b) (fun x ↦ f (b + x)) f (fun _ ↦ rfl)

lemma expect_sub_right (f : G → ℝ) (b : G) :
    (𝔼 x : G, f (x - b)) = 𝔼 x : G, f x :=
  Fintype.expect_equiv (Equiv.subRight b) (fun x ↦ f (x - b)) f (fun _ ↦ rfl)

lemma expect_sub_left (f : G → ℝ) (b : G) :
    (𝔼 x : G, f (b - x)) = 𝔼 x : G, f x :=
  Fintype.expect_equiv (Equiv.subLeft b) (fun x ↦ f (b - x)) f (fun _ ↦ rfl)

lemma expect_neg_univ (f : G → ℝ) :
    (𝔼 x : G, f (-x)) = 𝔼 x : G, f x :=
  Fintype.expect_equiv (Equiv.neg G) (fun x ↦ f (-x)) f (fun _ ↦ rfl)

lemma expect_nonneg_of_forall {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ 𝔼 i ∈ s, f i := by
  rw [Finset.expect_eq_sum_div_card]
  exact div_nonneg (Finset.sum_nonneg hf) (Nat.cast_nonneg _)

lemma expect_le_expect_of_forall {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (h : ∀ i ∈ s, f i ≤ g i) : (𝔼 i ∈ s, f i) ≤ 𝔼 i ∈ s, g i := by
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum h) (Nat.cast_nonneg _)

/- ### 2. Normalized Convolution and Cross-Correlation -/

/-- Normalized convolution `(f ⋆ₙ g) x = 𝔼 y : G, f y * g (x - y)`. -/
noncomputable def nConv (f g : G → ℝ) (x : G) : ℝ :=
  𝔼 y : G, f y * g (x - y)

/-- Normalized cross-correlation `nCorr f g x = 𝔼 y : G, f y * g (y + x)`. -/
noncomputable def nCorr (f g : G → ℝ) (x : G) : ℝ :=
  𝔼 y : G, f y * g (y + x)

lemma nConv_comm (f g : G → ℝ) (x : G) :
    nConv f g x = nConv g f x := by
  dsimp [nConv]
  rw [← expect_sub_left (fun y ↦ f y * g (x - y)) x]
  refine Finset.expect_congr rfl fun y _ ↦ ?_
  rw [sub_sub_cancel, mul_comm]

lemma expect_nConv (f g : G → ℝ) :
    (𝔼 x : G, nConv f g x) = (𝔼 x : G, f x) * (𝔼 y : G, g y) := by
  dsimp [nConv]
  rw [Finset.expect_comm]
  simp_rw [← Finset.mul_expect, expect_sub_right, ← Finset.expect_mul]

lemma expect_nCorr (f g : G → ℝ) :
    (𝔼 x : G, nCorr f g x) = (𝔼 x : G, f x) * (𝔼 y : G, g y) := by
  dsimp [nCorr]
  rw [Finset.expect_comm]
  simp_rw [← Finset.mul_expect, expect_add_left, ← Finset.expect_mul]

lemma nCorr_self_zero (f : G → ℝ) :
    nCorr f f 0 = 𝔼 y : G, (f y) ^ 2 := by
  dsimp [nCorr]
  refine Finset.expect_congr rfl fun y _ ↦ ?_
  rw [add_zero, sq]

lemma nCorr_neg (f g : G → ℝ) (x : G) :
    nCorr f g (-x) = nCorr g f x := by
  dsimp [nCorr]
  rw [← expect_add_right (fun y ↦ f y * g (y + -x)) x]
  refine Finset.expect_congr rfl fun y _ ↦ ?_
  rw [add_assoc, add_neg_cancel, add_zero, mul_comm]

/- ### 3. Normalized Set Measures `muSet` -/

section MuSet

variable [DecidableEq G]

/-- The normalized probability measure of a subset `A : Finset G`, defined as
`|G| / |A|` on `A` and `0` outside `A`. -/
noncomputable def muSet (A : Finset G) (x : G) : ℝ :=
  if x ∈ A then (Fintype.card G : ℝ) / (A.card : ℝ) else 0

omit [AddCommGroup G] in
lemma muSet_nonneg (A : Finset G) (x : G) : 0 ≤ muSet A x := by
  dsimp [muSet]
  split_ifs <;> positivity

omit [AddCommGroup G] in
lemma muSet_le_card_div (A : Finset G) (x : G) :
    muSet A x ≤ (Fintype.card G : ℝ) / (A.card : ℝ) := by
  dsimp [muSet]
  split_ifs
  · exact le_rfl
  · positivity

omit [AddCommGroup G] in
lemma muSet_sq_eq (A : Finset G) (x : G) :
    (muSet A x) ^ 2 = ((Fintype.card G : ℝ) / (A.card : ℝ)) * muSet A x := by
  dsimp [muSet]
  split_ifs <;> ring

omit [AddCommGroup G] in
lemma expect_muSet_mul (A : Finset G) (f : G → ℝ) :
    (𝔼 x : G, muSet A x * f x) = 𝔼 x ∈ A, f x := by
  rw [Fintype.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card]
  obtain rfl | hA := A.eq_empty_or_nonempty
  · simp [muSet]
  have hG : (Fintype.card G : ℝ) ≠ 0 := by
    have : Nonempty G := ⟨hA.choose⟩
    positivity
  have hsum : (∑ x : G, muSet A x * f x) =
      ((Fintype.card G : ℝ) / (A.card : ℝ)) * ∑ x ∈ A, f x := by
    simp only [muSet, ite_mul, zero_mul]
    rw [Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const_zero,
      add_zero, Finset.mul_sum]
  rw [hsum]
  field_simp [hG]

omit [AddCommGroup G] in
lemma expect_muSet {A : Finset G} (hA : A.Nonempty) :
    (𝔼 x : G, muSet A x) = 1 := by
  simpa using (expect_muSet_mul A (fun _ ↦ (1 : ℝ))).trans (Finset.expect_const hA (1 : ℝ))

omit [AddCommGroup G] in
lemma expect_muSet_sq {A : Finset G} (hA : A.Nonempty) :
    (𝔼 x : G, (muSet A x) ^ 2) = (Fintype.card G : ℝ) / (A.card : ℝ) := by
  simp_rw [muSet_sq_eq, ← Finset.mul_expect, expect_muSet hA, mul_one]

lemma expect_mem_sub_eq_nConv_muSet (B : Finset G) (f : G → ℝ) (x : G) :
    (𝔼 b ∈ B, f (x - b)) = nConv (muSet B) f x := by
  rw [nConv, expect_muSet_mul]

lemma expect_mem_add_eq_nCorr_muSet (B : Finset G) (f : G → ℝ) (x : G) :
    (𝔼 b ∈ B, f (b + x)) = nCorr (muSet B) f x := by
  rw [nCorr, expect_muSet_mul]

end MuSet

/- ### 4. Pointwise Positivity of Smoothed `k`-APs -/

/-- For any finite collection of real numbers `f i ∈ [0, 1]`, we have the elementary inequality
`1 - ∑ i ∈ s, (1 - f i) ≤ ∏ i ∈ s, f i`. -/
lemma one_sub_sum_one_sub_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) {f : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    1 - (∑ i ∈ s, (1 - f i)) ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ 1 := hf1 a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∀ i ∈ s, f i ≤ 1 := fun i hi ↦ hf1 i (Finset.mem_insert_of_mem hi)
    have h_ih := ih hs0 hs1
    have h_sum_nonneg : 0 ≤ ∑ i ∈ s, (1 - f i) :=
      Finset.sum_nonneg fun i hi ↦ sub_nonneg.mpr (hs1 i hi)
    calc
      1 - ((1 - f a) + ∑ i ∈ s, (1 - f i))
        = f a * (1 - ∑ i ∈ s, (1 - f i)) - (1 - f a) * (∑ i ∈ s, (1 - f i)) := by ring
      _ ≤ f a * (1 - ∑ i ∈ s, (1 - f i)) :=
          sub_le_self _ (mul_nonneg (sub_nonneg.mpr ha1) h_sum_nonneg)
      _ ≤ f a * ∏ i ∈ s, f i := mul_le_mul_of_nonneg_left h_ih ha0

/-- If `f₁, ..., fₘ : G → ℝ` satisfy `0 ≤ f i y ≤ 1 + c` (with `c ≥ 0`), `𝔼 y : G, f i y = 1`,
and `φ i : G ≃ G` are bijections (e.g. `d ↦ x + r • d` when `r` is a unit), then the average of the
product `∏ i ∈ s, f i (φ i d)` is at least `(1 + c) ^ #s * (1 - #s * c / (1 + c))`. -/
theorem expect_prod_comp_equiv_ge {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → G → ℝ) (φ : ι → (G ≃ G)) {c : ℝ} (hc : 0 ≤ c)
    (hf0 : ∀ i ∈ s, ∀ y : G, 0 ≤ f i y)
    (hfc : ∀ i ∈ s, ∀ y : G, f i y ≤ 1 + c)
    (hf_mean : ∀ i ∈ s, (𝔼 y : G, f i y) = 1) :
    (1 + c) ^ s.card * (1 - (s.card : ℝ) * c / (1 + c)) ≤
      𝔼 d : G, ∏ i ∈ s, f i (φ i d) := by
  have hc1 : 0 < 1 + c := by linarith
  let g : ι → G → ℝ := fun i y ↦ f i y / (1 + c)
  have hg0 : ∀ d : G, ∀ i ∈ s, 0 ≤ g i (φ i d) := fun d i hi ↦
    div_nonneg (hf0 i hi (φ i d)) hc1.le
  have hg1 : ∀ d : G, ∀ i ∈ s, g i (φ i d) ≤ 1 := fun d i hi ↦
    (div_le_one hc1).mpr (hfc i hi (φ i d))
  have hpoint : ∀ d : G,
      (1 + c) ^ s.card * (1 - ∑ i ∈ s, (1 - g i (φ i d))) ≤ ∏ i ∈ s, f i (φ i d) := by
    intro d
    have hle := one_sub_sum_one_sub_le_prod s (hg0 d) (hg1 d)
    have hprod : (∏ i ∈ s, g i (φ i d)) = (∏ i ∈ s, f i (φ i d)) / (1 + c) ^ s.card := by
      simp only [g, Finset.prod_div_distrib, Finset.prod_const]
    rw [hprod, le_div_iff₀ (by positivity)] at hle
    linarith
  have hexp_le := expect_le_expect_of_forall (s := Finset.univ) (fun d _ ↦ hpoint d)
  refine le_trans ?_ hexp_le
  rw [← Finset.mul_expect]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hexp_g : ∀ i ∈ s, (𝔼 d : G, (1 - g i (φ i d))) = c / (1 + c) := by
    intro i hi
    have hbij : (𝔼 d : G, f i (φ i d)) = 𝔼 y : G, f i y :=
      Fintype.expect_equiv (φ i) (fun d ↦ f i (φ i d)) (f i) (fun _ ↦ rfl)
    have : Nonempty G := ⟨0⟩
    rw [Finset.expect_sub_distrib, Fintype.expect_one]
    simp only [g]
    rw [← Finset.expect_div, hbij, hf_mean i hi]
    field_simp [hc1.ne']
    ring
  have : Nonempty G := ⟨0⟩
  rw [Finset.expect_sub_distrib, Fintype.expect_one, Finset.expect_sum_comm]
  have hsum : (∑ i ∈ s, 𝔼 d : G, (1 - g i (φ i d))) = (s.card : ℝ) * (c / (1 + c)) := by
    rw [Finset.sum_congr rfl hexp_g, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, mul_div_assoc]

/- ### 5. Sifted Sets and `p`-th Power Expansion of Cross-Correlation -/

section Sifted

variable [DecidableEq G]

/-- The `p`-fold sifted subset `A_t = {y ∈ G | ∀ i : Fin p, y + t i ∈ A}`. -/
def siftedFinset (A : Finset G) {p : ℕ} (t : Fin p → G) : Finset G :=
  Finset.univ.filter (fun y : G ↦ ∀ i : Fin p, y + t i ∈ A)

lemma mem_siftedFinset {A : Finset G} {p : ℕ} {t : Fin p → G} {y : G} :
    y ∈ siftedFinset A t ↔ ∀ i : Fin p, y + t i ∈ A := by
  simp [siftedFinset]

lemma prod_muSet_eq_muSet_siftedFinset (A : Finset G) {p : ℕ} (t : Fin p → G) (y : G) :
    (∏ i : Fin p, muSet A (y + t i)) =
      (((siftedFinset A t).card : ℝ) / (Fintype.card G : ℝ)) *
        ((Fintype.card G : ℝ) / (A.card : ℝ)) ^ p * muSet (siftedFinset A t) y := by
  by_cases hy : ∀ i : Fin p, y + t i ∈ A
  · have hy_mem : y ∈ siftedFinset A t := mem_siftedFinset.mpr hy
    have hcard_pos : (0 : ℝ) < ((siftedFinset A t).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨y, hy_mem⟩
    have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by
      have : Nonempty G := ⟨y⟩
      positivity
    have hprod : (∏ i : Fin p, muSet A (y + t i)) = ((Fintype.card G : ℝ) / (A.card : ℝ)) ^ p := by
      calc
        (∏ i : Fin p, muSet A (y + t i))
          = ∏ _i : Fin p, ((Fintype.card G : ℝ) / (A.card : ℝ)) := by
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            simp [muSet, hy i]
        _ = ((Fintype.card G : ℝ) / (A.card : ℝ)) ^ p := by simp [div_pow]
    rw [hprod]
    simp only [muSet, if_pos hy_mem]
    field_simp [hcard_pos.ne', hG_pos.ne']
  · have hy_notMem : y ∉ siftedFinset A t := by simpa [mem_siftedFinset] using hy
    have h_ex : ∃ i : Fin p, y + t i ∉ A := not_forall.mp hy
    rcases h_ex with ⟨i₀, hi₀⟩
    have hprod_zero : (∏ i : Fin p, muSet A (y + t i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [muSet, hi₀])
    rw [hprod_zero]
    simp [muSet, if_neg hy_notMem]

end Sifted

/-- The `p`-th power of the cross-correlation `nCorr f g x` expands as an expectation over tuples
`t : Fin p → G`. -/
lemma nCorr_pow_eq_expect_pi (f g : G → ℝ) (p : ℕ) (x : G) :
    (nCorr f g x) ^ p = 𝔼 t : Fin p → G, ∏ i : Fin p, f (t i) * g (t i + x) := by
  simpa [nCorr, Fintype.piFinset_univ] using
    Finset.expect_pow (s := Finset.univ) (f := fun y : G ↦ f y * g (y + x)) p

end Erdos3
