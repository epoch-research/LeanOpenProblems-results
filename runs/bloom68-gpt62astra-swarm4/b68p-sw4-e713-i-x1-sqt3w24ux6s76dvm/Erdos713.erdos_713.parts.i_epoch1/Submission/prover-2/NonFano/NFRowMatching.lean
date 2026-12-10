import Submission.NonFano.NFRowCounts

/-! Turn estimates on a set of good row *labels* into the separated set of
permutations and the actual functions witnessing its partial matchings. -/
namespace NonFano.RowReduction
open Finset

variable {N : ℕ}

lemma near_of_labels (hN : 0 < N) (F : Fin N → Perm N) (U : Finset (Fin N))
    (few : 1000 * failures (fun b => b ∈ U) ≤ N)
    (sep : ∀ ⦃a b⦄, a ∈ U → b ∈ U → a ≠ b → 9*N ≤ 10*hdist (F a) (F b))
    (squares : ∀ a ∈ U, 1000*sqErr (F a) ≤ N)
    (products : ∀ a ∈ U, 1000 * failures (fun b =>
      1000 * hdist (F a * F b) (F (F a b)) ≤ N) ≤ N) : Nonempty (NearSystem N) := by
  classical
  have hU : U.card + failures (fun b => b ∈ U) = N := by simpa using card_pass (· ∈ U)
  have inj : Set.InjOn F (↑U) := by
    intro a ha b hb he
    by_contra hne
    have hs := sep ha hb hne
    rw [he] at hs
    simp [hdist] at hs
    omega
  have hsize : (U.image F).card = U.card := card_image_of_injOn inj
  -- Recover the unique label on the image; the value elsewhere is irrelevant.
  let label (f : Perm N) : Fin N :=
    if h : f ∈ U.image F then (mem_image.mp h).choose else ⟨0,hN⟩
  have label_row {a : Fin N} (ha : a ∈ U) : label (F a) = a := by
    have hm := mem_image_of_mem F ha
    simp only [label, dif_pos hm]
    exact inj (mem_image.mp hm).choose_spec.1 ha (mem_image.mp hm).choose_spec.2
  refine ⟨{ rows := U.image F, high := by omega, low := ?_, sep := ?_, inv := ?_, mul := ?_ }⟩
  · simpa only [hsize, Fintype.card_fin] using U.card_le_univ
  · intro f hf g hg hfg
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hf
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hg
    exact sep ha hb (fun e => hfg (congrArg F e))
  · intro f hf
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hf
    exact squares a ha
  · intro f hf
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hf
    let ok (b : Fin N) := 1000 * hdist (F a * F b) (F (F a b)) ≤ N
    let good (b : Fin N) := b ∈ U ∧ F a b ∈ U ∧ ok b
    let D := univ.filter good
    have hD {b : Fin N} (hb : b ∈ D) : b ∈ U ∧ F a b ∈ U ∧ ok b := (mem_filter.mp hb).2
    have hmiss : failures good ≤ failures (· ∈ U) + failures (· ∈ U) + failures ok := by
      have reindex : failures (fun b => F a b ∈ U) = failures (· ∈ U) := by
        simp only [failures_sum]; exact Equiv.sum_comp (F a) (fun b => miss (b ∈ U))
      calc
        _ ≤ failures (· ∈ U) + failures (fun b => F a b ∈ U) + failures ok := by
          simp only [failures_sum, ← sum_add_distrib]
          exact sum_le_sum fun b _ => miss_three (fun h₁ h₂ h₃ => And.intro h₁ ⟨h₂,h₃⟩)
        _ = _ := by rw [reindex]
    have hcard : 99*N ≤ 100*D.card := by
      have h₁ : D.card + failures good = N := card_pass _
      have h₂ : 1000*failures ok ≤ N := products a ha
      omega
    let j (g : Perm N) := F (F a (label g))
    have hj {b : Fin N} (hb : b ∈ U) : j (F b) = F (F a b) := by simp only [j, label_row hb]
    refine ⟨D.image F, j, ?_, ?_, ?_, ?_⟩
    · exact image_subset_image (fun b hb => (hD hb).1)
    · rwa [card_image_of_injOn (inj.mono (fun b hb => (hD hb).1))]
    · intro g hg g' hg' he
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hg
      obtain ⟨b',hb',rfl⟩ := mem_image.mp hg'
      rw [hj (hD hb).1, hj (hD hb').1] at he
      exact congrArg F ((F a).injective (inj (hD hb).2.1 (hD hb').2.1 he))
    · intro g hg
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hg
      rw [hj (hD hb).1]
      exact ⟨mem_image_of_mem F (hD hb).2.1, (hD hb).2.2⟩

end NonFano.RowReduction
