import Submission.Count

/-! A prime witness to the full odd support of a candidate exponent. -/
open Nat

namespace Erdos364
namespace Binary

variable {a q k j : ℕ} {s : Finset ℕ} {b : Bool}

lemma Witness.index (w : Witness a s b q) (hs : Valid s) (h : q ∣ (a ^ 2) ^ j - 1)
    {p : ℕ} (hp : p ∈ s) (hne : p ≠ q) : p ∣ j := by
  by_contra hn
  have hc := (hs p hp).1.coprime_iff_not_dvd.mpr hn
  have hg := Nat.dvd_gcd (show q ∣ (a ^ 2) ^ expo s - 1 from w.occurs) h
  have he : expo s = p * expo (s.erase p) := (Finset.mul_prod_erase s id hp).symm
  rw [Nat.pow_sub_one_gcd_pow_sub_one, he, hc.gcd_mul_left_cancel] at hg
  exact w.minimal p hp hne (hg.trans (Nat.pow_sub_one_dvd_pow_sub_one _ (Nat.gcd_dvd_left _ _)))

lemma Witness.fermat (w : Witness a s b q) (hs : Valid s) (ha : 1 < a) :
    q ∣ (a ^ 2) ^ (q - 1) - 1 := by
  have ht := (Nat.one_lt_pow hs.pos.ne' (Nat.one_lt_pow (by decide : 2 ≠ 0) ha)).le
  have hq : ¬ q ∣ a ^ 2 := by
    intro hd
    have hm := (Nat.modEq_iff_dvd' ht).mpr (show q ∣ (a ^ 2) ^ expo s - 1 from w.occurs)
    exact w.prime.not_dvd_one ((hm.dvd_iff (dvd_refl q)).mpr
      (hd.trans (dvd_pow_self _ hs.pos.ne')))
  exact Nat.dvd_of_mod_eq_zero (Nat.pow_card_sub_one_sub_one_mod_card w.prime
    (w.prime.coprime_iff_not_dvd.mpr hq).symm)

lemma Witness.larger (w : Witness a s b q) (hs : Valid s) (ha : 1 < a)
    {p : ℕ} (hp : p ∈ s) (hne : p ≠ q) : p < q := by
  have h2 := w.prime.two_le
  exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) (w.index hs (w.fermat hs ha) hp hne))
    (by omega)

/-- At most one of the signs can be witnessed by a member of `s`, because
    that member would have to be larger than every other member. -/
lemma external (hs : Valid s) (ha : a % 4 = 2) (hne : s.Nonempty) :
    ∃ q, q ∉ s ∧ ∃ b, Witness a s b q := by
  have ha' : 1 < a := by omega
  obtain ⟨p,wp⟩ := witness_exists ha hs hne false
  obtain ⟨q,wq⟩ := witness_exists ha hs hne true
  by_cases hp : p ∈ s
  · refine ⟨q,?_,true,wq⟩
    intro hq
    have hne' : p ≠ q := by
      rintro rfl
      exact Bool.false_ne_true (wp.uniq hs ha' (Finset.Subset.refl _) (Finset.Subset.refl _)
        wq Iff.rfl).2
    exact (wp.larger hs ha' hq hne'.symm).not_ge (wq.larger hs ha' hp hne').le
  · exact ⟨p,hp,false,wp⟩

lemma Witness.order_iff (w : Witness a s b q) (hs : Valid s) (hn : q ∉ s) (j : ℕ) :
    q ∣ (a ^ 2) ^ j - 1 ↔ expo s ∣ j := by
  constructor
  · intro h
    by_cases hj : j = 0
    · exact hj.symm ▸ dvd_zero _
    refine (expo_dvd (show s ⊆ j.primeFactors from ?_)).trans (prod_primeFactors_dvd j)
    intro p hp
    exact mem_primeFactors.mpr ⟨(hs p hp).1, w.index hs h hp (fun e ↦ hn (e ▸ hp)), hj⟩
  · exact fun hd ↦ dvd_trans w.occurs (Nat.pow_sub_one_dvd_pow_sub_one _ hd)

end Binary

theorem Center.cube_of_exact_order {a k : ℕ} (h : Center (a ^ k)) (ha : a % 4 = 2)
    (hne : (oddSupport k).Nonempty) :
    ∃ q, CubePrime a q ∧ q % 4 = 3 ∧ ¬q ∣ k ∧ 2 * Binary.expo (oddSupport k) ∣ q - 1 ∧
      ∀ j : ℕ, q ∣ (a ^ 2) ^ j - 1 ↔ Binary.expo (oddSupport k) ∣ j := by
  have hs := Binary.valid_oddSupport k
  obtain ⟨q,hn,b,w⟩ := Binary.external hs ha hne
  have h3 := w.mod4
  have hdk : ¬ q ∣ k := fun hd ↦ hn (Finset.mem_erase.mpr
    ⟨by omega, mem_primeFactors.mpr ⟨w.prime,hd,h.base.2.2.ne'⟩⟩)
  have hf := (w.order_iff hs hn _).mp (w.fermat hs h.base.1)
  have hc := (Nat.coprime_two_right.mpr hs.odd).symm
  exact ⟨q, w.cube hs h (Binary.expo_dvd_of_subset (Finset.Subset.refl _)) hdk, h3, hdk,
    hc.mul_dvd_of_dvd_of_dvd (by omega) hf, w.order_iff hs hn⟩

/-- For a least center with exponent greater than two we can use the exponent
    itself rather than its odd squarefree part. -/
theorem LeastCenter.cube_of_exact_order {a k : ℕ} (h : LeastCenter (a ^ k))
    (ha : a % 4 = 2) (hk : 2 < k) :
    ∃ q, CubePrime a q ∧ q % 4 = 3 ∧ 2 * k ∣ q - 1 ∧
      ∀ j : ℕ, q ∣ (a ^ 2) ^ j - 1 ↔ k ∣ j := by
  have hn : 2 ∉ k.primeFactors := by
    intro h2
    have he := (h.even_exponent (mem_primeFactors.mp h2).2.1).1
    omega
  have he : Binary.expo (oddSupport k) = k := by
    rw [Binary.expo, oddSupport, Finset.erase_eq_of_notMem hn,
      Nat.prod_primeFactors_of_squarefree h.squarefree_exponent]
  have hne : (oddSupport k).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro heq
    rw [heq, Binary.expo, Finset.prod_empty] at he
    omega
  obtain ⟨q,hq,hm,_,hd,hord⟩ := h.1.cube_of_exact_order ha hne
  rw [he] at hd hord
  exact ⟨q,hq,hm,hd,hord⟩

end Erdos364
