import FormalConjecturesUtil

/-! # Passing from signed independent weight families to finite sets of naturals -/

namespace DSS1

/-- Taking magnitudes and forgetting the indexing preserves distinct subset sums
for a weight family with no nonzero ternary relation. -/
theorem free_finset {ι : Type*} [Fintype ι] {w : ι → ℤ} {B : ℕ}
    (hw : ∀ (e : ι → ℤ), (∀ i, -1 ≤ e i ∧ e i ≤ 1) →
      ∑ i, e i * w i = 0 → ∀ i, e i = 0)
    (hb : ∀ i, (w i).natAbs ≤ B) :
    ∃ A : Finset ℕ, A.card = Fintype.card ι ∧ A ⊆ Finset.Icc 1 B ∧
      Function.Injective (fun (⟨S, _⟩ : A.powerset) => S.sum id) := by
  classical
  let u : ι → ℕ := fun i => (w i).natAbs
  have hfree (e : ι → ℤ) (he : ∀ i, -1 ≤ e i ∧ e i ≤ 1)
      (hz : ∑ i, e i * (u i : ℤ) = 0) : ∀ i, e i = 0 := by
    let e' (i : ι) := if 0 ≤ w i then e i else -e i
    have he' (i : ι) : -1 ≤ e' i ∧ e' i ≤ 1 := by
      unfold e'; split <;> have := he i <;> omega
    have heq (i : ι) : e' i * w i = e i * (u i : ℤ) := by
      dsimp [u, e']
      rw [Int.natCast_natAbs]
      split_ifs with hi
      · rw [abs_of_nonneg hi]
      · rw [abs_of_neg (lt_of_not_ge hi)]; ring
    have hh := hw e' he' (by simpa only [heq] using hz)
    intro i
    have := hh i
    dsimp [e'] at this
    split at this <;> omega
  have hsub (s t : Finset ι) (h : s.sum u = t.sum u) : s = t := by
    let e (i : ι) : ℤ := (if i ∈ s then 1 else 0) - (if i ∈ t then 1 else 0)
    have he (i : ι) : -1 ≤ e i ∧ e i ≤ 1 := by
      unfold e; split_ifs <;> decide
    have hz : ∑ i, e i * (u i : ℤ) = 0 := by
      simp only [e, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
        Finset.sum_ite_mem, Finset.univ_inter]
      exact sub_eq_zero.mpr (by exact_mod_cast h)
    have hh := hfree e he hz
    ext i
    have := hh i
    unfold e at this
    split_ifs at this <;> simp_all
  have hu : Function.Injective u := by
    intro i j h
    have := hsub {i} {j} (by simpa using h)
    simpa using this
  have hp (i : ι) : 0 < u i := by
    by_contra! hn
    have : ({i} : Finset ι) = ∅ := hsub {i} ∅ (by simp; omega)
    simp at this
  let A := Finset.univ.image u
  refine ⟨A, ?_, ?_, ?_⟩
  · simp [A, Finset.card_image_of_injective _ hu]
  · intro n hn
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_Icc.mpr ⟨hp i, hb i⟩
  · intro s t h
    let pre (a : Finset ℕ) := Finset.univ.filter (fun i => u i ∈ a)
    have hi (a : A.powerset) : (pre a.val).image u = a.val := by
      ext n
      constructor
      · rintro hn
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
        exact (Finset.mem_filter.mp hi).2
      · intro hn
        have hA := (Finset.mem_powerset.mp a.property) hn
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hA
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hn⟩, rfl⟩
    have hv (a : A.powerset) : (pre a.val).sum u = a.val.sum id := by
      calc
        _ = ((pre a.val).image u).sum id := (Finset.sum_image (fun _ _ _ _ h => hu h)).symm
        _ = _ := by rw [hi a]
    have hpre := hsub (pre s.val) (pre t.val) (by rw [hv, hv]; exact h)
    apply Subtype.ext
    calc
      s.val = (pre s.val).image u := (hi s).symm
      _ = (pre t.val).image u := congrArg (Finset.image u) hpre
      _ = t.val := hi t

end DSS1
