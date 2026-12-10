import Submission.BipInterface

/-! A common two-coloring of the row pairs and the column pairs. -/

namespace EG184.BI
open Finset

/-- Two partitions of the same finite set into pairs have a common transversal.
The pairs are the two parts of a regular bipartite multigraph of degree two. -/
theorem pairColor {R C D : Type*} [Fintype R] [Fintype C]
    (l : R × Bool ≃ D) (r : C × Bool ≃ D) : ∃ c : D → Bool,
    (∀ i, Function.Injective (fun b => c (l (i, b)))) ∧
    (∀ j, Function.Injective (fun b => c (r (j, b)))) := by
  classical
  let h := l.trans r.symm
  let N (i : R) := univ.image fun b : Bool => (h (i, b)).1
  have hall (s : Finset R) : s.card ≤ (s.biUnion N).card := by
    have hs : (s ×ˢ (univ : Finset Bool)).map h.toEmbedding ⊆ s.biUnion N ×ˢ univ := by
      intro y hy
      obtain ⟨⟨i,b⟩, hm, rfl⟩ := mem_map.mp hy
      exact mem_product.mpr ⟨mem_biUnion.mpr ⟨i, (mem_product.mp hm).1,
        mem_image.mpr ⟨b, mem_univ _, rfl⟩⟩, mem_univ _⟩
    have hh := card_le_card hs
    simp only [card_map, card_product, card_univ, Fintype.card_bool] at hh
    omega
  obtain ⟨f, hf, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  have hcard := Fintype.card_congr h
  simp only [Fintype.card_prod, Fintype.card_bool] at hcard
  have hsur : Function.Surjective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf, by omega⟩ |>.2
  have hex (i : R) : ∃ b : Bool, (h (i, b)).1 = f i := by
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp (hmem i)
    exact ⟨b, hb⟩
  choose u hu using hex
  let c (e : D) := decide ((l.symm e).2 = u (l.symm e).1)
  have hc (i : R) (b : Bool) : c (l (i,b)) = decide (b = u i) := by simp [c]
  have hc' (j : C) (b : Bool) : c (r (j,b)) = true ↔ ∃ i, h (i,u i) = (j,b) := by
    constructor
    · intro hit
      let x := l.symm (r (j,b))
      have hx : x.2 = u x.1 := of_decide_eq_true hit
      refine ⟨x.1, ?_⟩
      rw [← hx]; change r.symm (l x) = (j,b); simp [x]
    · rintro ⟨i, hi⟩
      have hh : l (i,u i) = r (j,b) := r.symm_apply_eq.mp hi
      rw [← hh, hc]; simp
  refine ⟨c, ?_, ?_⟩
  · intro i b d eq
    simp only [hc] at eq
    cases b <;> cases d <;> cases u i <;> simp_all
  · intro j
    obtain ⟨i, rfl⟩ := hsur j
    let bit := (h (i,u i)).2
    have hbit (b : Bool) : c (r (f i,b)) = true ↔ b = bit := by
      rw [hc']
      constructor
      · rintro ⟨k, hk⟩
        have he : f k = f i := (hu k).symm.trans (congrArg Prod.fst hk)
        obtain rfl := hf he
        exact (congrArg Prod.snd hk).symm
      · rintro rfl
        exact ⟨i, Prod.ext (hu i) rfl⟩
    intro b d eq
    change c (r (f i,b)) = c (r (f i,d)) at eq
    have hh : (b = bit ↔ d = bit) := by rw [← hbit, ← hbit, eq]
    cases b <;> cases d <;> cases bit <;> simp_all

end EG184.BI
