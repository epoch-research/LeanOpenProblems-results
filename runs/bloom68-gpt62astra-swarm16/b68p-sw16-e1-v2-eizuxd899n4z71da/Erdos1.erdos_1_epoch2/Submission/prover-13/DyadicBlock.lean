import FormalConjecturesUtil

/-! Conversion of bounded-coefficient kernel separation to ordinary distinct binary subset sums. -/
namespace DyadicBlock
open Finset

/-- No nontrivial relation with coefficient magnitudes below `Q`. -/
def Sep {n : ℕ} (a : Fin n → ℤ) (Q : ℕ) : Prop :=
  ∀ z : Fin n → ℤ, (∀ i, |z i| < (Q : ℤ)) → (∑ i, a i * z i) = 0 → ∀ i, z i = 0

private abbrev dom (n g : ℕ) := (univ : Finset (Fin n)) ×ˢ range g

private abbrev slice {n : ℕ} (g : ℕ) (S : Finset (Fin n × ℕ)) (i : Fin n) :=
  (range g).filter (fun j ↦ (i,j) ∈ S)

private abbrev digit {n : ℕ} (g : ℕ) (S : Finset (Fin n × ℕ)) (i : Fin n) : ℕ :=
  ∑ j ∈ slice g S i, 2 ^ j

private abbrev weight {n : ℕ} (a : Fin n → ℤ) (x : Fin n × ℕ) : ℕ :=
  (a x.1).natAbs * 2 ^ x.2

private lemma digit_bound {n : ℕ} (g : ℕ) (S : Finset (Fin n × ℕ)) (i : Fin n) :
    digit g S i < 2 ^ g :=
  Nat.geomSum_lt (by decide) (fun _ hj ↦ mem_range.mp (mem_filter.mp hj).1)

private lemma sum_by_rows {n g : ℕ} (a : Fin n → ℤ) {S : Finset (Fin n × ℕ)} (hS : S ⊆ dom n g) :
    S.sum (weight a) = ∑ i, (a i).natAbs * digit g S i := by
  rw [← inter_eq_right.mpr hS, ← sum_ite_mem, sum_product]
  refine sum_congr rfl (fun i _ ↦ ?_)
  simp only [digit, slice, sum_filter, mul_sum, weight]
  refine sum_congr rfl (fun j _ ↦ ?_)
  split <;> simp_all

private lemma digit_inj {n g : ℕ} {a : Fin n → ℤ} (hsep : Sep a (2 ^ g))
    {S T : Finset (Fin n × ℕ)} (hS : S ⊆ dom n g) (hT : T ⊆ dom n g)
    (hST : S.sum (weight a) = T.sum (weight a)) : S = T := by
  let w : Fin n → ℤ := fun i ↦ (digit g S i : ℤ) - (digit g T i : ℤ)
  let z : Fin n → ℤ := fun i ↦ if 0 ≤ a i then w i else -w i
  have hw (i : Fin n) : |w i| < ((2 ^ g : ℕ) : ℤ) := by
    have h₁ : (digit g S i : ℤ) < ((2 ^ g : ℕ) : ℤ) := by exact_mod_cast digit_bound g S i
    have h₂ : (digit g T i : ℤ) < ((2 ^ g : ℕ) : ℤ) := by exact_mod_cast digit_bound g T i
    rw [abs_lt]; unfold w; omega
  have hz (i : Fin n) : |z i| < ((2 ^ g : ℕ) : ℤ) := by
    by_cases h : 0 ≤ a i
    · simpa only [z, if_pos h] using hw i
    · simpa only [z, if_neg h, abs_neg] using hw i
  have hmul (i : Fin n) : a i * z i = (a i).natAbs * w i := by
    by_cases hs : 0 ≤ a i
    · simp [z, hs, abs_of_nonneg]
    · simp [z, hs, abs_of_neg (lt_of_not_ge hs)]
  have hsum : (∑ i, a i * z i) = 0 := by
    simp only [hmul, w, mul_sub, sum_sub_distrib, sub_eq_zero]
    exact_mod_cast (sum_by_rows a hS).symm.trans (hST.trans (sum_by_rows a hT))
  have same (i : Fin n) : digit g S i = digit g T i := by
    have h := hsep z hz hsum i
    have he : w i = 0 := by
      by_cases hs : 0 ≤ a i
      · simpa only [z, if_pos hs] using h
      · simpa only [z, if_neg hs, neg_eq_zero] using h
    exact_mod_cast sub_eq_zero.mp he
  have rows (i : Fin n) : slice g S i = slice g T i :=
    Finset.geomSum_injective (le_refl 2) (same i)
  ext ⟨i,j⟩
  by_cases hj : j < g
  · have hm := congrArg (fun F : Finset ℕ ↦ j ∈ F) (rows i)
    simpa [slice, hj] using (iff_of_eq hm)
  · constructor <;> intro h
    · exact False.elim (hj (mem_range.mp (mem_product.mp (hS h)).2))
    · exact False.elim (hj (mem_range.mp (mem_product.mp (hT h)).2))

/-- A row of length `n` with no kernel vector bounded by `2^g−1` gives `n*g` distinct-sum
    positive integers, by using `g` binary positions in each coordinate. -/
theorem witnesses {n g M : ℕ} (a : Fin n → ℤ) (hsep : Sep a (2 ^ g))
    (hM : ∀ i, (a i).natAbs ≤ M) :
    ∃ A : Finset ℕ, A.card = n*g ∧ A ⊆ Icc 1 (M * 2 ^ (g - 1)) ∧
      (fun (⟨S, _⟩ : A.powerset) ↦ S.sum id).Injective := by
  let D := dom n g
  let p := weight a
  have pinj : Set.InjOn p ↑D := by
    intro x hx y hy hxy
    have h : ({x} : Finset _) = {y} := digit_inj hsep (singleton_subset_iff.mpr hx)
      (singleton_subset_iff.mpr hy) (by simpa [p] using hxy)
    simpa using h
  refine ⟨D.image p, ?_, ?_, ?_⟩
  · rw [card_image_iff.mpr pinj]; simp [D, dom]
  · intro z hz
    obtain ⟨⟨i,j⟩, hij, rfl⟩ := mem_image.mp hz
    have hj : j < g := mem_range.mp (mem_product.mp hij).2
    refine mem_Icc.mpr ⟨?_, ?_⟩
    · by_contra! hn
      have h : ({(i,j)} : Finset _) = ∅ := digit_inj hsep (singleton_subset_iff.mpr hij) (empty_subset _)
        (by
          have hp : p (i,j) = 0 := by omega
          simpa only [sum_singleton, sum_empty, p] using hp)
      simp at h
    · exact Nat.mul_le_mul (hM i) (Nat.pow_le_pow_right (by decide) (by omega))
  · rintro ⟨S, hS⟩ ⟨T, hT⟩ hst
    apply Subtype.ext
    obtain ⟨S', hS', rfl⟩ := subset_image_iff.mp (mem_powerset.mp hS)
    obtain ⟨T', hT', rfl⟩ := subset_image_iff.mp (mem_powerset.mp hT)
    apply congrArg (image p)
    apply digit_inj hsep hS' hT'
    change (S'.image p).sum id = (T'.image p).sum id at hst
    simpa [sum_image (pinj.mono hS'), sum_image (pinj.mono hT'), p] using hst

/-- It suffices to exhibit bounded-digit rows of arbitrarily small normalized height. -/
theorem disproof_of_rows (h : ∀ C : ℝ, 0 < C → ∃ (n g M : ℕ) (a : Fin n → ℤ),
    0 < M ∧ Sep a (2 ^ g) ∧ (∀ i, (a i).natAbs ≤ M) ∧
    ((M * 2 ^ (g - 1) : ℕ) : ℝ) ≤ C * 2 ^ (n*g)) :
    ¬ (∃ C > (0 : ℝ), ∀ (N : ℕ) (A : Finset ℕ),
      (A ⊆ Icc 1 N ∧ (fun (⟨S, _⟩ : A.powerset) ↦ S.sum id).Injective) →
      N ≠ 0 → C * 2 ^ A.card < N) := by
  rintro ⟨C, hC, hbound⟩
  obtain ⟨n, g, M, a, hM, hsep, hrow, ht⟩ := h C hC
  obtain ⟨A, hA, hsub, hinj⟩ := witnesses a hsep hrow
  have hpos : 0 < M * 2 ^ (g-1) := Nat.mul_pos hM (pow_pos (by decide) _)
  have hbad := hbound _ A ⟨hsub, hinj⟩ hpos.ne'
  rw [hA] at hbad
  exact (not_lt_of_ge ht) hbad

end DyadicBlock
