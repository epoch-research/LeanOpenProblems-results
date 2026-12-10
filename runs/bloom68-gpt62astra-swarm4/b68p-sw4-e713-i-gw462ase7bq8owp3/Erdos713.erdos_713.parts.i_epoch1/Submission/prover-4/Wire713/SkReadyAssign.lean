import Submission.Wire713.CoreReady

/-! Assign disjoint finite blocks of new vertices, keeping a previously assigned block fixed. -/

namespace Wire713.SkBuild

open Finset Function

/-- Combine embeddings whose ranges are disjoint. -/
def join {D E V : Type*} (f : D ↪ V) (g : E ↪ V) (h : ∀ d e, f d ≠ g e) : D ⊕ E ↪ V :=
  ⟨Sum.elim f g, f.injective.sumElim g.injective h⟩

/-- A request indexed by `i` asks for a whole `K`-block with specification `Q i`.
At each step the forbidden set is the image of the seed together with the images
of just the blocks already assigned. -/
theorem extendBlocks {D I K V : Type*} [Fintype D] [Fintype I] [Fintype K] [Nonempty V]
    (seed : D ↪ V) (Q : I → (K → V) → Prop) (b : ℕ)
    (cost : Fintype.card (D ⊕ (I × K)) ≤ b)
    (chooseBlock : ∀ i (S : Finset V), S.card ≤ b →
      ∃ f : K ↪ V, (∀ k, f k ∉ S) ∧ Q i f) :
    ∃ e : D ⊕ (I × K) ↪ V, (∀ d, e (.inl d) = seed d) ∧
      ∀ i, Q i (fun k ↦ e (.inr (i,k))) := by
  classical
  let Good (t : Finset I) (g : I → K → V) :=
    (∀ i ∈ t, Q i (g i)) ∧ (∀ i ∈ t, ∀ d k, seed d ≠ g i k) ∧
    ∀ i ∈ t, ∀ j ∈ t, ∀ k l, g i k = g j l → i = j ∧ k = l
  have partials (t : Finset I) : ∃ g, Good t g := by
    induction t using Finset.induction_on with
    | empty => exact ⟨fun _ _ ↦ Classical.arbitrary V, by simp [Good]⟩
    | @insert a t hat ih =>
      obtain ⟨g, hspec, hsep, hinj⟩ := ih
      let S := univ.map seed ∪ (t ×ˢ (univ : Finset K)).image (Function.uncurry g)
      have hcard : S.card ≤ b := calc
        _ ≤ (univ.map seed).card + ((t ×ˢ (univ : Finset K)).image (Function.uncurry g)).card :=
          card_union_le ..
        _ ≤ Fintype.card D + t.card * Fintype.card K := by
          simpa only [card_map, card_product, card_univ] using
            Nat.add_le_add_left (card_image_le (s := t ×ˢ (univ : Finset K))
              (f := Function.uncurry g)) (Fintype.card D)
        _ ≤ Fintype.card (D ⊕ (I × K)) := by
          simpa using Nat.add_le_add_left (Nat.mul_le_mul_right (Fintype.card K) t.card_le_univ)
            (Fintype.card D)
        _ ≤ b := cost
      obtain ⟨f, hf, hQa⟩ := chooseBlock a S hcard
      have avoidD (d k) : seed d ≠ f k := by
        intro h
        apply hf k
        exact h ▸ mem_union_left _ (mem_map.mpr ⟨d, mem_univ _, rfl⟩)
      have avoidOld (i) (hi : i ∈ t) (k l) : g i k ≠ f l := by
        intro h
        apply hf l
        exact h ▸ mem_union_right _ (mem_image.mpr
          ⟨(i,k), mem_product.mpr ⟨hi, mem_univ _⟩, rfl⟩)
      refine ⟨Function.update g a (f : K → V), ?_, ?_, ?_⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · simpa using hQa
        · simpa [Function.update_of_ne (ne_of_mem_of_not_mem hi hat)] using hspec i hi
      · intro i hi d k
        rcases mem_insert.mp hi with rfl | hi
        · simpa using avoidD d k
        · simpa [Function.update_of_ne (ne_of_mem_of_not_mem hi hat)] using hsep i hi d k
      · intro i hi j hj k l h
        rcases mem_insert.mp hi with rfl | hi₀ <;> rcases mem_insert.mp hj with rfl | hj₀
        · exact ⟨rfl, f.injective (by simpa using h)⟩
        · exact False.elim (avoidOld j hj₀ l k (by
            simpa [Function.update_of_ne (ne_of_mem_of_not_mem hj₀ hat)] using h.symm))
        · exact False.elim (avoidOld i hi₀ k l (by
            simpa [Function.update_of_ne (ne_of_mem_of_not_mem hi₀ hat)] using h))
        · apply hinj i hi₀ j hj₀ k l
          simpa [Function.update_of_ne (ne_of_mem_of_not_mem hi₀ hat),
            Function.update_of_ne (ne_of_mem_of_not_mem hj₀ hat)] using h
  obtain ⟨g, hspec, hsep, hinj⟩ := partials univ
  let blocks : I × K ↪ V := ⟨Function.uncurry g, by
    rintro ⟨i,k⟩ ⟨j,l⟩ h
    obtain ⟨rfl, rfl⟩ := hinj i (mem_univ _) j (mem_univ _) k l h
    rfl⟩
  exact ⟨join seed blocks (fun d p ↦ hsep p.1 (mem_univ _) d p.2),
    fun _ ↦ rfl, fun i ↦ hspec i (mem_univ _)⟩

end Wire713.SkBuild
