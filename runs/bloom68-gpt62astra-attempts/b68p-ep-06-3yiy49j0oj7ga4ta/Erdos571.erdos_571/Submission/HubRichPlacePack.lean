import Submission.HubReservoir

namespace Hub.RichPlace
open Finset Function

/-- Greedily choose a block for each label, keeping all its marked entries
fresh. Only the marked entries (indexed by `A`) take up buffer space. -/
theorem pack {K A T V : Type} [Fintype K] [Fintype A] [Nonempty T]
    (entry : T → A → V) (P : K → T → Prop) (B : Finset V)
    (step : ∀ k (S : Finset V), S.card ≤ B.card + Fintype.card K * Fintype.card A →
      ∃ t, P k t ∧ Injective (entry t) ∧ ∀ a, entry t a ∉ S) :
    ∃ f : K → T, (∀ k, P k (f k)) ∧
      Injective (fun q : K × A => entry (f q.1) q.2) ∧
      ∀ q : K × A, entry (f q.1) q.2 ∉ B := by
  classical
  have aux (s : Finset K) : ∃ f : K → T,
      (∀ k ∈ s, P k (f k) ∧ ∀ a, entry (f k) a ∉ B) ∧
      ∀ k ∈ s, ∀ l ∈ s, ∀ a b, entry (f k) a = entry (f l) b → k = l ∧ a = b := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => Classical.arbitrary T, by simp, by simp⟩
    | @insert c s hc ih =>
      obtain ⟨f, hf, hinj⟩ := ih
      let used := (s ×ˢ (univ : Finset A)).image (fun q => entry (f q.1) q.2)
      have hcused : used.card ≤ Fintype.card K * Fintype.card A := calc
        _ ≤ (s ×ˢ (univ : Finset A)).card := card_image_le
        _ = s.card * Fintype.card A := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ (card_le_univ s)
      obtain ⟨t, ht, htinj, htav⟩ := step c (B ∪ used)
        ((card_union_le ..).trans (Nat.add_le_add_left hcused _))
      have hdiff (a : A) (l : K) (hl : l ∈ s) (b : A) : entry t a ≠ entry (f l) b := by
        intro he
        apply htav a
        exact mem_union_right _ (he ▸ mem_image_of_mem _ (mem_product.mpr ⟨hl, mem_univ b⟩ : (l,b) ∈ _))
      let F (k : K) := if k = c then t else f k
      have hFc : F c = t := if_pos rfl
      have hFs (k : K) (hk : k ∈ s) : F k = f k := if_neg (ne_of_mem_of_not_mem hk hc)
      refine ⟨F, ?_, ?_⟩
      · intro k hk
        rcases mem_insert.mp hk with rfl | hk
        · rw [hFc]; exact ⟨ht, fun a h => htav a (mem_union_left _ h)⟩
        · rw [hFs k hk]; exact hf k hk
      · intro k hk l hl a b he
        rcases mem_insert.mp hk with hkc | hks <;> rcases mem_insert.mp hl with hlc | hls
        · subst k; subst l; rw [hFc] at he; exact ⟨rfl, htinj he⟩
        · subst k; rw [hFc, hFs l hls] at he; exact (hdiff a l hls b he).elim
        · subst l; rw [hFs k hks, hFc] at he; exact (hdiff b k hks a he.symm).elim
        · rw [hFs k hks, hFs l hls] at he; exact hinj k hks l hls a b he
  obtain ⟨f, hf, hi⟩ := aux univ
  refine ⟨f, fun k => (hf k (mem_univ _)).1, ?_, fun q => (hf q.1 (mem_univ _)).2 q.2⟩
  rintro ⟨k,a⟩ ⟨l,b⟩ h
  obtain ⟨rfl, rfl⟩ := hi k (mem_univ _) l (mem_univ _) a b h
  rfl

end Hub.RichPlace
