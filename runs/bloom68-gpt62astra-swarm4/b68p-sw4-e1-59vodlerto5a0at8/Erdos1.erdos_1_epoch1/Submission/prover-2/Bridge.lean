import Submission.Defs

/-! # From a free family of integer weights to a sum-distinct finset of naturals -/

namespace DSS

/-- Flipping the sign of each negative weight preserves freeness: flip the same
coordinates of a putative signed relation. -/
private lemma free_natAbs {ι : Type*} [Fintype ι] (w : ι → ℤ) (hf : Free w) :
    Free (fun i => ((w i).natAbs : ℤ)) := by
  intro z hz h
  let z' i := if 0 ≤ w i then z i else -z i
  have hz' (i) : -1 ≤ z' i ∧ z' i ≤ 1 := by
    have := hz i
    dsimp only [z']
    split <;> omega
  have h' : ∑ i, z' i * w i = ∑ i, z i * ((w i).natAbs : ℤ) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Int.natCast_natAbs]
    by_cases hi : 0 ≤ w i
    · simp [z', hi, abs_of_nonneg hi]
    · simp [z', hi, abs_of_neg (lt_of_not_ge hi)]
  have h0 := hf z' hz' (h'.trans h)
  intro i
  by_cases hi : 0 ≤ w i <;> simpa [z', hi] using h0 i

/-- If two index sets have the same sum, the difference of their indicator
functions is a relation with coefficients in `{-1,0,1}`. -/
private lemma subsetSum_injective {ι : Type*} [Fintype ι] (a : ι → ℕ)
    (hf : Free (fun i => (a i : ℤ))) :
    Function.Injective (fun S : Finset ι => S.sum a) := by
  classical
  intro S T h
  change S.sum a = T.sum a at h
  let b (U : Finset ι) (i : ι) : ℤ := if i ∈ U then 1 else 0
  have hs (U : Finset ι) : ∑ i, b U i * (a i : ℤ) = ((U.sum a : ℕ) : ℤ) := by
    simp [b, ite_mul]
  let z i := b S i - b T i
  have hz (i) : -1 ≤ z i ∧ z i ≤ 1 := by
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [z, b, hS, hT]
  have h0 := hf z hz (by simp only [z, sub_mul, Finset.sum_sub_distrib, hs, h, sub_self])
  ext i
  have hi := h0 i
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [z, b, hS, hT] at hi ⊢

/-- The absolute weights of a nonempty bounded free family form a finset of
positive naturals of the same cardinality, with all subset sums distinct. -/
lemma free_to_finset {n : ℕ} (hn : 0 < n) (w : Fin n → ℤ) (hf : Free w) (B : ℝ)
    (hb : ∀ i, |(w i : ℝ)| ≤ B) :
    ∃ (N : ℕ) (A : Finset ℕ), A.card = n ∧ N ≠ 0 ∧ (N : ℝ) ≤ B ∧
      A ⊆ Finset.Icc 1 N ∧ (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective := by
  classical
  let a (i : Fin n) := (w i).natAbs
  have hsum := subsetSum_injective a (free_natAbs w hf)
  have hinj : Function.Injective a := by
    intro i j h
    have he : ({i} : Finset (Fin n)) = {j} := hsum (by simpa using h)
    simpa using he
  have hpos (i : Fin n) : 0 < a i := by
    apply Nat.pos_of_ne_zero
    intro h
    have he : ({i} : Finset (Fin n)) = ∅ := hsum (by simpa using h)
    simp at he
  let A := Finset.univ.image a
  have hA : A.Nonempty := ⟨_, Finset.mem_image_of_mem a (Finset.mem_univ (⟨0, hn⟩ : Fin n))⟩
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (A.max'_mem hA)
  refine ⟨A.max' hA, A, ?_, ?_, ?_, ?_, ?_⟩
  · simp [A, Finset.card_image_of_injective _ hinj]
  · rw [← hi]
    exact (hpos i).ne'
  · rw [← hi]
    simpa only [a, Nat.cast_natAbs, Int.cast_abs] using hb i
  · intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_Icc.mpr ⟨hpos j, A.le_max' _ hx⟩
  · rintro ⟨S, hS⟩ ⟨T, hT⟩ hST
    obtain ⟨U, rfl⟩ := Finset.subset_univ_image_iff.mp (Finset.mem_powerset.mp hS)
    obtain ⟨V, rfl⟩ := Finset.subset_univ_image_iff.mp (Finset.mem_powerset.mp hT)
    apply Subtype.ext
    apply congrArg (fun X : Finset (Fin n) => X.image a)
    apply hsum
    simpa only [Finset.sum_image hinj.injOn, id_eq] using hST

end DSS
