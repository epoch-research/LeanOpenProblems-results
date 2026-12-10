import Submission.Graft

/-! # From signed digit relations to distinct natural-number subset sums -/

namespace SumWalk

private theorem rowSumInjective {n : ℕ} {a : Fin n → ℤ} (hd : Dissoc a) :
    Function.Injective (fun S : Finset (Fin n) => S.sum a) := by
  intro S T hst
  let χ (I : Finset (Fin n)) (i : Fin n) : ℤ := if i ∈ I then 1 else 0
  let e i := χ S i - χ T i
  have he : Ternary e := by
    intro i
    by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [e, χ, hs, ht]
  have hdot (I : Finset (Fin n)) : dot (χ I) a = I.sum a := by
    simp [dot, χ, ite_mul]
  have hz : dot e a = 0 := by
    change S.sum a = T.sum a at hst
    rw [← hdot, ← hdot] at hst
    simp only [dot, e, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
    exact hst
  have heq := hd e he hz
  ext i
  have h := heq i
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [hs, ht, e, χ] at h ⊢

/-- Take the image of the row as a finite set, retaining its full cardinality. -/
theorem rowToFinset {n N : ℕ} {a : Fin n → ℤ} (ha : ∀ i, 0 < a i ∧ a i ≤ (N:ℤ))
    (hd : Dissoc a) : ∃ A : Finset ℕ, A.card = n ∧ A ⊆ Finset.Icc 1 N ∧
      (fun (S : A.powerset) => S.val.sum id).Injective := by
  let v (i : Fin n) := (a i).toNat
  have hva (i : Fin n) : (v i : ℤ) = a i := Int.toNat_of_nonneg (ha i).1.le
  have hv : Function.Injective v := by
    intro i j hij
    have h : a i = a j := by rw [← hva i, hij, hva]
    have he : ({i} : Finset (Fin n)).sum a = ({j} : Finset (Fin n)).sum a := by simpa using h
    exact Finset.singleton_inj.mp (rowSumInjective hd he)
  refine ⟨Finset.univ.image v, by simp [Finset.card_image_of_injective _ hv], ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    have h := ha i
    have hi := hva i
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · rintro ⟨S, hS⟩ ⟨T, hT⟩ h
    change S.sum id = T.sum id at h
    obtain ⟨I, _, hI⟩ := Finset.subset_image_iff.mp (Finset.mem_powerset.mp hS)
    obtain ⟨J, _, hJ⟩ := Finset.subset_image_iff.mp (Finset.mem_powerset.mp hT)
    rw [← hI, ← hJ, Finset.sum_image hv.injOn, Finset.sum_image hv.injOn] at h
    change I.sum v = J.sum v at h
    have h' := congrArg (fun x : ℕ => (x : ℤ)) h
    simp only [Nat.cast_sum, hva] at h'
    have hij := rowSumInjective hd h'
    apply Subtype.ext
    change S = T
    rw [← hI, ← hJ, hij]

end SumWalk
