import Submission.Core

/-! # From an injective encoding of bit vectors to distinct subset sums -/

namespace DSS.Radix

/-- An additive map injective on bit vectors yields a sum-distinct set, of size equal to
its number of input bits. The set elements are the images of the unit vectors. -/
theorem good_of_bits {I : Type} [Fintype I] [DecidableEq I] (f : (I → ℕ) →+ ℕ) (N : ℕ)
    (hinj : ∀ v w : I → ℕ, (∀ i, v i ≤ 1) → (∀ i, w i ≤ 1) → f v = f w → v = w)
    (hN : ∀ i, f (Pi.single i 1) ≤ N) :
    ∃ A : Finset ℕ, Good A N ∧ A.card = Fintype.card I := by
  classical
  let a (i : I) := f (Pi.single i 1)
  let v (s : Finset I) (i : I) : ℕ := if i ∈ s then 1 else 0
  have hv (s : Finset I) : v s = ∑ i ∈ s, Pi.single i (1 : ℕ) := by
    funext k
    simp [v, Finset.sum_apply, Pi.single_apply]
  have hs (s : Finset I) : f (v s) = s.sum a := by rw [hv, map_sum]
  have hv₁ (s : Finset I) (i : I) : v s i ≤ 1 := by simp [v]; split <;> decide
  have hsum (s t : Finset I) (h : s.sum a = t.sum a) : s = t := by
    have hst := hinj (v s) (v t) (hv₁ s) (hv₁ t) (by simpa only [hs] using h)
    ext i
    have hi := congrFun hst i
    by_cases h₁ : i ∈ s <;> by_cases h₂ : i ∈ t <;> simp_all [v]
  have ha : Function.Injective a := by
    intro i j hij
    have he := hsum {i} {j} (by simpa using hij)
    simpa using he
  have ha₀ (i : I) : 0 < a i := by
    by_contra! h
    have he := hsum {i} ∅ (by simpa using Nat.eq_zero_of_le_zero h)
    simp at he
  refine ⟨Finset.univ.image a, ⟨?_, ?_⟩, by simp [Finset.card_image_of_injective _ ha]⟩
  · intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_Icc.mpr ⟨ha₀ i, hN i⟩
  · rintro ⟨s, hs'⟩ ⟨t, ht'⟩ heq
    obtain ⟨p, rfl⟩ := Finset.subset_univ_image_iff.mp (Finset.mem_powerset.mp hs')
    obtain ⟨q, rfl⟩ := Finset.subset_univ_image_iff.mp (Finset.mem_powerset.mp ht')
    apply Subtype.ext
    apply congrArg (Finset.image a)
    apply hsum
    simpa only [Finset.sum_image ha.injOn, id_eq] using heq

end DSS.Radix
