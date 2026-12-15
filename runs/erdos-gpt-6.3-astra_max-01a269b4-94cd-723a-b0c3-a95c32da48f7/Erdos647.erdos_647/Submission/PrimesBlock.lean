import FormalConjecturesUtil

/-! # Choosing a short initial block of sieving primes

Removing multiples of `d` from a set closed under divisors decreases its
harmonic weight by a factor of at most `d/(d-1)`. This gives a lower
bound on a finite Euler product with arbitrary initial primes omitted. -/

namespace Erdos647.Interval
open Finset
noncomputable section

private def free (Z : ℕ) (P : Finset ℕ) : Finset ℕ :=
  (Icc 1 Z).filter fun n ↦ ∀ p ∈ P, ¬p ∣ n

private lemma harmonic_mul (Z p : ℕ) (hp : 2 ≤ p) (P : Finset ℕ) :
    (1 - (p:ℝ)⁻¹) * (∑ n ∈ free Z P, (n:ℝ)⁻¹) ≤
      ∑ n ∈ free Z (insert p P), (n:ℝ)⁻¹ := by
  let S := free Z P
  have hsub : S.filter (p ∣ ·) ⊆ S.image (p * ·) := by
    intro n hn
    obtain ⟨hs,m,he⟩ := mem_filter.mp hn
    obtain ⟨hI,hf⟩ := mem_filter.mp hs
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hI
    refine mem_image.mpr ⟨m,mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,?_⟩,he.symm⟩
    · by_contra! h0
      simp [show m = 0 by omega] at he
      omega
    · exact (Nat.le_mul_of_pos_left m (by omega : 0 < p)).trans (he.ge.trans h₂)
    · intro q hq hqm
      apply hf q hq
      rw [he]
      exact dvd_mul_of_dvd_right hqm p
  have hinj : Set.InjOn (p * ·) (↑S : Set ℕ) :=
    fun _ _ _ _ he ↦ Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) he
  have hbound : (∑ n ∈ S with p ∣ n, (n:ℝ)⁻¹) ≤ (p:ℝ)⁻¹ * ∑ n ∈ S, (n:ℝ)⁻¹ := by
    refine (sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ ↦ (n:ℝ)⁻¹) hsub
      (fun n _ _ ↦ by positivity)).trans_eq ?_
    rw [sum_image hinj, mul_sum]
    simp [mul_comm]
  have heq : S.filter (fun n ↦ ¬p ∣ n) = free Z (insert p P) := by
    ext x
    simp [S, free]
    tauto
  have hs := sum_filter_add_sum_filter_not S (p ∣ ·) (fun n : ℕ ↦ (n:ℝ)⁻¹)
  rw [← heq]
  change (1 - (p:ℝ)⁻¹) * ∑ n ∈ S, (n:ℝ)⁻¹ ≤ _
  linarith

private lemma harmonic_block (Z : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, 2 ≤ p) :
    (∏ p ∈ P, (1 - (p:ℝ)⁻¹)) * (harmonic Z : ℝ) ≤ ∑ n ∈ free Z P, (n:ℝ)⁻¹ := by
  induction P using Finset.induction_on with
  | empty => simp [free, harmonic_eq_sum_Icc]
  | @insert p P hp ih =>
    have h := hP p (mem_insert_self _ _)
    have h₁ : 0 ≤ 1 - (p:ℝ)⁻¹ := sub_nonneg.mpr
      (inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ p by omega)))
    rw [prod_insert hp, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih fun q hq ↦ hP q (mem_insert_of_mem hq)) h₁).trans
      (harmonic_mul Z p h P)

private lemma telescope (D : ℕ) (hD : 0 < D) :
    (∏ p ∈ Icc 2 D, (1 - (p:ℝ)⁻¹)) = (D:ℝ)⁻¹ := by
  induction D, hD using Nat.le_induction with
  | base => norm_num
  | succ D hD ih =>
    rw [← insert_Icc_right_eq_Icc_add_one (by omega : 2 ≤ D+1),
      prod_insert (by simp), ih]
    push_cast
    field_simp
    ring

private lemma euler (D Z : ℕ) (hD : 0 < D) (P : Finset ℕ)
    (hP : ∀ p ∈ P, D < p) (hL : ∀ p, Nat.Prime p → D < p → p ≤ Z → p ∈ P) :
    (∏ p ∈ P, (1 - (p:ℝ)⁻¹)) * (harmonic Z : ℝ) ≤ D := by
  let S := Icc 2 D ∪ P
  have hd : Disjoint (Icc 2 D) P := disjoint_left.mpr fun _ hi hp ↦
    (hP _ hp).not_ge (mem_Icc.mp hi).2
  have hs : free Z S ⊆ {1} := by
    intro n hn
    obtain ⟨hi,hf⟩ := mem_filter.mp hn
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
    apply mem_singleton.mpr
    by_contra he
    obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd he
    apply hf p _ hpn
    rcases le_or_gt p D with h | h
    · exact mem_union_left _ (mem_Icc.mpr ⟨hp.two_le,h⟩)
    · exact mem_union_right _ (hL p hp h ((Nat.le_of_dvd h₁ hpn).trans h₂))
  have hl := harmonic_block Z S (by
    intro p hp
    rcases mem_union.mp hp with hi | h
    · exact (mem_Icc.mp hi).1
    have := hP p h
    omega)
  have hu : (∑ n ∈ free Z S, (n:ℝ)⁻¹) ≤ 1 := by
    refine (sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ ↦ (n:ℝ)⁻¹) hs
      (fun n _ _ ↦ by positivity)).trans_eq ?_
    simp
  unfold S at hl
  rw [prod_union hd, telescope D hD, mul_assoc] at hl
  exact (inv_mul_le_iff₀ (by positivity : (0:ℝ)<D)).mp (hl.trans hu) |>.trans_eq (mul_one _)

/-- The product of the sieve densities is between `1/(2*T)` and `1/T`. -/
theorem prime_block (D T Z : ℕ) (hD : 0 < D) (hT : 1 < T) (hZ : Z = 2^(2*D*T)) :
    ∃ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p ∧ D < p ∧ p ≤ Z) ∧
      (∏ p ∈ P, (1 - (p:ℝ)⁻¹)) ∈ Set.Icc ((2*(T:ℝ))⁻¹) ((T:ℝ)⁻¹) := by
  let A := (Icc (D+1) Z).filter Nat.Prime
  let f := fun p : ℕ ↦ 1 - (p:ℝ)⁻¹
  have hprod : (∏ p ∈ A, f p) ≤ (T:ℝ)⁻¹ := by
    have hl : (D:ℝ)*T ≤ harmonic Z := by
      refine le_trans ?_ (log_add_one_le_harmonic Z)
      have hz : 0 < (Z:ℝ) := by rw [hZ]; positivity
      refine le_trans ?_ (Real.log_le_log hz (by simp))
      rw [hZ, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left
        (show (1:ℝ)/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
        (show 0 ≤ (D:ℝ)*T by positivity)]
    have hpos : 0 ≤ ∏ p ∈ A, f p := prod_nonneg fun p hp ↦
      sub_nonneg.mpr (inv_le_one_of_one_le₀ (by
        exact_mod_cast (mem_filter.mp hp).2.one_le))
    have hupper := euler D Z hD A
      (fun _ hp ↦ (mem_Icc.mp (mem_filter.mp hp).1).1)
      (fun p h h₁ h₂ ↦ mem_filter.mpr ⟨mem_Icc.mpr ⟨h₁,h₂⟩,h⟩)
    have hb := (mul_le_mul_of_nonneg_left hl hpos).trans hupper
    rw [← one_div, le_div_iff₀ (by positivity : (0:ℝ)<T)]
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<D)
    linarith
  let S := A.powerset.filter fun P ↦ (∏ p ∈ P, f p) ≤ (T:ℝ)⁻¹
  obtain ⟨P,hP,hmin⟩ := exists_min_image S Finset.card
    ⟨A,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hprod⟩⟩
  obtain ⟨hPA,hupper⟩ := mem_filter.mp hP
  have hpP (p : ℕ) (hp : p ∈ P) : Nat.Prime p ∧ D < p ∧ p ≤ Z := by
    obtain ⟨hi,hq⟩ := mem_filter.mp (mem_powerset.mp hPA hp)
    exact ⟨hq,mem_Icc.mp hi⟩
  refine ⟨P,hpP,?_,hupper⟩
  obtain ⟨p,hp⟩ : P.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, prod_empty] at hupper
    exact (inv_lt_one_of_one_lt₀ (by exact_mod_cast hT : (1:ℝ) < T)).not_ge hupper
  have hmin' : (T:ℝ)⁻¹ < ∏ q ∈ P.erase p, f q := by
    by_contra! h
    have hi := mem_powerset.mpr ((erase_subset p P).trans (mem_powerset.mp hPA))
    exact (card_erase_lt_of_mem hp).not_ge (hmin _ (mem_filter.mpr ⟨hi,h⟩))
  have hfp : (2:ℝ)⁻¹ ≤ f p := by
    have hl : (2:ℝ) ≤ p := by exact_mod_cast (hpP p hp).1.two_le
    unfold f
    linarith [inv_anti₀ (by norm_num : (0:ℝ)<2) hl]
  rw [← prod_erase_mul _ _ hp, mul_inv, mul_comm 2⁻¹]
  exact mul_le_mul hmin'.le hfp (by norm_num) (le_trans (by positivity) hmin'.le)

end
end Erdos647.Interval
