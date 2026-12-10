import FormalConjecturesUtil

/-! A bounded greedy choice lemma, used to pick all the edge-paths in a subdivided graph. -/

namespace Erdos571.HighLift

open Finset Fintype Function

/-- Given finite indices `e : E`, choose one object `f e : C e` for each index. Each object
occupies `card I` ordered sites via `φ`. If an object at each index can avoid an arbitrary
forbidden set of `T.card + card E * card I` sites, there is a choice simultaneously disjoint
across all indices and avoiding the reserved sites `T`. -/
lemma disjointSelection {V E I : Type*} [Fintype E] [Fintype I] {C : E → Type*}
    (φ : ∀ e, C e → I → V) (T : Finset V)
    (h : ∀ e (Z : Finset V), Z.card ≤ T.card + card E * card I →
      ∃ c, Injective (φ e c) ∧ ∀ i, φ e c i ∉ Z) :
    ∃ f : ∀ e, C e, Injective (fun ei : E × I => φ ei.1 (f ei.1) ei.2) ∧
      ∀ e i, φ e (f e) i ∉ T := by
  classical
  have seed (e : E) : C e := (h e ∅ (by simp)).choose
  have aux (S : Finset E) : ∃ f : ∀ e, C e,
      (∀ u ∈ S, ∀ v ∈ S, ∀ i j, φ u (f u) i = φ v (f v) j → u = v ∧ i = j) ∧
      ∀ u ∈ S, ∀ i, φ u (f u) i ∉ T := by
    induction S using Finset.induction_on with
    | empty => exact ⟨seed, by simp, by simp⟩
    | @insert e S hes ih =>
      obtain ⟨f, hf, hf'⟩ := ih
      let z : E × I → V := fun ei => φ ei.1 (f ei.1) ei.2
      let Z := T ∪ univ.image z
      have hZ : Z.card ≤ T.card + card E * card I :=
        (card_union_le T _).trans <| Nat.add_le_add_left (by
          simpa only [card_univ, Fintype.card_prod] using card_image_le (s := univ) (f := z)) _
      obtain ⟨c, hc, hn⟩ := h e Z hZ
      let g := Function.update f e c
      have ge : g e = c := Function.update_self ..
      have go (u) (hu : u ≠ e) : g u = f u := Function.update_of_ne hu ..
      have dis (i : I) (v : E) (j : I) : φ e c i ≠ φ v (f v) j := fun h => hn i <|
        Finset.mem_union_right T (Finset.mem_image.mpr ⟨(v,j), mem_univ _, h.symm⟩)
      refine ⟨g, ?_, ?_⟩
      · intro u hu v hv i j hij
        by_cases hue : u = e <;> by_cases hve : v = e
        · subst u; subst v; exact ⟨rfl, hc (ge ▸ hij)⟩
        · subst u; rw [ge, go _ hve] at hij; exact (dis i v j hij).elim
        · subst v; rw [go _ hue, ge] at hij; exact (dis j u i hij.symm).elim
        · rw [go _ hue, go _ hve] at hij
          exact hf _ ((mem_insert.mp hu).resolve_left hue) _ ((mem_insert.mp hv).resolve_left hve) _ _ hij
      · intro u hu i
        by_cases hue : u = e
        · subst u; rw [ge]; exact fun h => hn i (mem_union_left _ h)
        · rw [go u hue]; exact hf' _ ((mem_insert.mp hu).resolve_left hue) _
  obtain ⟨f, hi, hd⟩ := aux univ
  refine ⟨f, ?_, fun e i => hd _ (mem_univ _) _⟩
  rintro ⟨u,i⟩ ⟨v,j⟩ heq
  obtain ⟨rfl,rfl⟩ := hi u (mem_univ _) v (mem_univ _) i j heq
  rfl

end Erdos571.HighLift
