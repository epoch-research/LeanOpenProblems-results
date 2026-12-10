import Submission.CounterCore

namespace Erdos1.Counter

/-- Flip each coefficient at a negative weight to transfer a relation on the absolute values. -/
private theorem independent_abs {ι : Type*} [Fintype ι] {w : ι → ℤ} (hw : Independent w) :
    Independent (fun i => |w i|) := by
  intro e he hs
  let f (i : ι) := if 0 ≤ w i then e i else -e i
  have hf (i : ι) : |f i| ≤ 1 := by
    by_cases h : 0 ≤ w i <;> simpa [f, h] using he i
  have hmul (i : ι) : f i * w i = e i * |w i| := by
    by_cases h : 0 ≤ w i
    · simp [f, h, abs_of_nonneg h]
    · simp [f, h, abs_of_neg (lt_of_not_ge h)]
  have hzero := hw f hf (by simpa only [hmul] using hs)
  intro i
  by_cases h : 0 ≤ w i <;> simpa [f, h] using hzero i

/-- A difference of two subset indicators is a ternary coefficient vector. -/
private theorem subset_sum_injective {ι : Type*} [Fintype ι] {v : ι → ℤ} (hv : Independent v) :
    Function.Injective (fun s : Finset ι => s.sum v) := by
  classical
  intro s t h
  change s.sum v = t.sum v at h
  let e (i : ι) : ℤ := (if i ∈ s then 1 else 0) - (if i ∈ t then 1 else 0)
  have he (i : ι) : |e i| ≤ 1 := by
    by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [e, hs, ht]
  have hsum : (∑ i, e i * v i) = 0 := by
    simpa only [e, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_mem_eq, sub_eq_zero] using h
  ext i
  have hi := hv e he hsum i
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [e, hs, ht] at hi ⊢

theorem realize (n : ℕ) (hn : 0 < n) (w : Fin n → ℤ) (hw : Independent w) (B : ℝ)
    (hB : ∀ i, ((|w i| : ℤ) : ℝ) ≤ B) : ∃ (N : ℕ) (A : Finset ℕ),
    N ≠ 0 ∧ (N : ℝ) ≤ B ∧ A.card = n ∧ A ⊆ Finset.Icc 1 N ∧
    (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective := by
  classical
  let a (i : Fin n) := (w i).natAbs
  have ha : Independent (fun i => (a i : ℤ)) := by
    simpa only [a, Int.natCast_natAbs] using independent_abs hw
  have hsums : Function.Injective (fun s : Finset (Fin n) => s.sum a) := by
    intro s t h
    apply subset_sum_injective ha
    simpa only [Nat.cast_sum] using congrArg (fun x : ℕ => (x : ℤ)) h
  have hinj : Function.Injective a := by
    intro i j hij
    apply Finset.singleton_inj.mp
    apply hsums
    simpa using hij
  have hne (i : Fin n) : a i ≠ 0 := by
    intro hi
    apply Finset.singleton_ne_empty i
    apply hsums
    simpa using hi
  let A := Finset.univ.image a
  have hmem (i : Fin n) : a i ∈ A := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hA : A.Nonempty := ⟨_, hmem ⟨0, hn⟩⟩
  let N := A.max' hA
  obtain ⟨k, _, hk⟩ : ∃ i ∈ (Finset.univ : Finset (Fin n)), a i = N :=
    Finset.mem_image.mp (A.max'_mem hA)
  refine ⟨N, A, hk ▸ hne k, ?_, ?_, ?_, ?_⟩
  · rw [← hk]
    simpa only [a, Nat.cast_natAbs] using hB k
  · simp [A, Finset.card_image_of_injective _ hinj]
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (hne i), A.le_max' _ (hmem i)⟩
  · rintro ⟨s, hs⟩ ⟨t, ht⟩ h
    apply Subtype.ext
    change s.sum id = t.sum id at h
    change s = t
    obtain ⟨s', rfl⟩ := Finset.subset_univ_image_iff.mp (Finset.mem_powerset.mp hs)
    obtain ⟨t', rfl⟩ := Finset.subset_univ_image_iff.mp (Finset.mem_powerset.mp ht)
    have hst : s' = t' := hsums (by simpa only [Finset.sum_image hinj.injOn, id_eq] using h)
    rw [hst]

end Erdos1.Counter
