import Submission.Base

/-! Passage from an independent indexed family of weights to a set with distinct subset sums. -/

namespace SplitDSS

private theorem index_sum_injective {ι : Type*} [Fintype ι] {a : ι → ℕ}
    (ha : Independent a) : (fun S : Finset ι => S.sum a).Injective := by
  classical
  intro S T h
  change S.sum a = T.sum a at h
  let c (i : ι) : ℤ := (if i ∈ S then 1 else 0) - (if i ∈ T then 1 else 0)
  have hc (i : ι) : Tri (c i) := by
    by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [c, Tri, hs, ht]
  have hsum : (∑ i, c i * (a i : ℤ)) = 0 := by
    simp only [c, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_mem_eq, sub_eq_zero]
    exact_mod_cast h
  ext i
  have hi := ha c hc hsum i
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [c, hs, ht] at hi ⊢

/-- The image of the weights has the full cardinality and distinct subset sums,
with its largest element as the endpoint of the interval. -/
theorem to_finset {ι : Type*} [Fintype ι] [Nonempty ι] (a : ι → ℕ) (ha : Independent a)
    (hp : ∀ i, 0 < a i) (W : ℝ) (hb : ∀ i, (a i : ℝ) ≤ W) :
    ∃ (N : ℕ) (A : Finset ℕ), A.card = Fintype.card ι ∧ N ≠ 0 ∧ (N : ℝ) ≤ W ∧
      A ⊆ Finset.Icc 1 N ∧ (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective := by
  classical
  have hsum := index_sum_injective ha
  have hinj : Function.Injective a := by
    intro i j hij
    apply Finset.singleton_inj.mp
    apply hsum
    simpa using hij
  let A := Finset.univ.image a
  have hA : A.Nonempty := Finset.univ_nonempty.image a
  let N := A.max' hA
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (show N ∈ A from A.max'_mem hA)
  refine ⟨N, A, Finset.card_image_of_injective _ hinj, hi ▸ (hp i).ne', hi ▸ hb i, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_Icc.mpr ⟨hp j, A.le_max' _ hx⟩
  · rintro ⟨S, hS⟩ ⟨T, hT⟩ heq
    apply Subtype.ext
    change S = T
    obtain ⟨s, _, rfl⟩ := Finset.image_surjOn_powerset (s := Finset.univ) (f := a) hS
    obtain ⟨t, _, rfl⟩ := Finset.image_surjOn_powerset (s := Finset.univ) (f := a) hT
    apply congrArg (fun u : Finset ι => u.image a) (hsum ?_)
    change (s.image a).sum id = (t.image a).sum id at heq
    simpa only [Finset.sum_image hinj.injOn, id_eq] using heq

end SplitDSS
