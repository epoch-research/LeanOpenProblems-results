import Submission.Index
import Mathlib.Data.Nat.Squarefree

/-! Separating a power from the label of each term. -/

namespace Erdos672

variable {a b d k l n q i j : ℕ}

/-- Delete all multiples of `l` from the prime exponents of `a`. -/
noncomputable def label (l a : ℕ) := (a.factorization.mapRange (· % l) (Nat.zero_mod _)).prod (· ^ ·)

theorem label_pos (l a : ℕ) : 0 < label l a := by
  unfold label
  rw [Finsupp.prod]
  refine Finset.prod_pos fun p hp => Nat.pow_pos ?_
  have h : p ∈ a.factorization.support := Finsupp.support_mapRange hp
  exact (Nat.prime_of_mem_primeFactors h).pos

@[simp] theorem label_val (l a p : ℕ) : (label l a).factorization p = a.factorization p % l := by
  have le : a.factorization.mapRange (· % l) (Nat.zero_mod _) ≤ a.factorization :=
    fun i => Nat.mod_le _ _
  unfold label
  rw [Nat.factorization_prod_pow_eq_self_of_le_factorization le]
  rfl

theorem label_spec (l : ℕ) (ha : 0 < a) : ∃ t : ℕ, a = label l a * t ^ l := by
  let f := a.factorization.mapRange (· / l) (Nat.zero_div _)
  have le : f ≤ a.factorization := fun i => Nat.div_le_self _ _
  have hd := Nat.prod_pow_dvd_of_le_factorization le
  have ht := Nat.pos_of_dvd_of_pos hd ha
  refine ⟨f.prod (· ^ ·), Nat.eq_of_factorization_eq ha.ne'
    (Nat.mul_pos (label_pos _ _) (Nat.pow_pos ht)).ne' (fun p => ?_)⟩
  rw [Nat.factorization_mul (label_pos _ _).ne' (Nat.pow_pos ht).ne', Nat.factorization_pow,
    Nat.factorization_prod_pow_eq_self_of_le_factorization le, Finsupp.add_apply, label_val,
    Finsupp.smul_apply, smul_eq_mul]
  exact (Nat.mod_add_div _ _).symm

theorem label_sqfree (a : ℕ) : Squarefree (label 2 a) := by
  refine Nat.squarefree_of_factorization_le_one (label_pos _ _).ne' fun p => ?_
  rw [label_val]
  omega

theorem label_dvd (l : ℕ) (ha : 0 < a) : label l a ∣ a := by
  obtain ⟨t, ht⟩ := label_spec l ha
  exact ⟨t ^ l, ht⟩

theorem cancel_power (hl : 0 < l) (hb : 0 < b) (h : a * b ^ l = q ^ l) :
    ∃ x : ℕ, a = x ^ l := by
  have hd : b ^ l ∣ q ^ l := h ▸ dvd_mul_left _ _
  obtain ⟨x, rfl⟩ := (Nat.pow_dvd_pow_iff hl.ne').mp hd
  rw [mul_pow, mul_comm (b ^ l)] at h
  exact ⟨x, Nat.mul_right_cancel (Nat.pow_pos hb) h⟩

/-- For a power product, every prime of a label must divide some other factor. -/
theorem label_dvd_other {p : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a * b = q ^ l)
    (hp : p.Prime) (hd : p ∣ label l a) : p ∣ b := by
  have hx := (hp.dvd_iff_one_le_factorization (label_pos _ _).ne').mp hd
  rw [label_val] at hx
  have hy := congrArg (fun x : ℕ => x.factorization p) h
  by_contra hn
  simp only [Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hn, add_zero, Nat.factorization_pow,
    Finsupp.smul_apply, smul_eq_mul] at hy
  rw [hy, Nat.mul_mod_right] at hx
  omega

theorem label_two_dvd_other (ha : 0 < a) (hb : 0 < b) (h : a * b = q ^ 2) : label 2 a ∣ b := by
  rw [← Nat.factorization_le_iff_dvd (label_pos _ _).ne' hb.ne']
  intro p
  by_cases hp : p.Prime
  · by_cases hd : p ∣ label 2 a
    · exact ((label_sqfree _).natFactorization_le_one p).trans
        ((hp.dvd_iff_one_le_factorization hb.ne').mp (label_dvd_other ha hb h hp hd))
    · rw [Nat.factorization_eq_zero_of_not_dvd hd]; exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _

open Finset

theorem progression_prime_dvd {p : ℕ} (hco : n.Coprime d) 
    (h₁ : p ∣ n + i * d) (h₂ : p ∣ n + j * d) (hlt : i < j) : p ∣ j - i := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hlt.le
  rw [Nat.add_sub_cancel_left]
  rw [add_mul, ← add_assoc] at h₂
  exact (((Nat.coprime_add_mul_right_left _ _ _).mpr hco).of_dvd_left h₁).dvd_of_dvd_mul_right
    ((Nat.dvd_add_iff_right h₁).mpr h₂)

theorem label_ap_bound {p : ℕ} (hn : 0 < n) (hco : n.Coprime d)
    (he : apProd n d k = q ^ l) (hi : i < k) (hp : p.Prime)
    (hd : p ∣ label l (n + i * d)) : p < k := by
  let f (i : ℕ) := n + i * d
  let s := (range k).erase i
  have hpos (i : ℕ) : 0 < f i := Nat.add_pos_left hn _
  have h : f i * ∏ j ∈ s, f j = q ^ l := by
    rw [← he]; exact mul_prod_erase _ _ (mem_range.mpr hi)
  have hd' : p ∣ ∏ j ∈ s, f j :=
    label_dvd_other (hpos i) (prod_pos fun j _ => hpos j) h hp hd
  obtain ⟨j, hj, hdj⟩ := (hp.prime.dvd_finsetProd_iff (g := f)).mp hd'
  obtain ⟨hne, hj⟩ := mem_erase.mp hj
  have hj' := mem_range.mp hj
  have hdi := hd.trans (label_dvd l (hpos i))
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hdiv := progression_prime_dvd hco hdj hdi hlt
    exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) hdiv) (by omega)
  · have hdiv := progression_prime_dvd hco hdi hdj hlt
    exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) hdiv) (by omega)

end Erdos672
