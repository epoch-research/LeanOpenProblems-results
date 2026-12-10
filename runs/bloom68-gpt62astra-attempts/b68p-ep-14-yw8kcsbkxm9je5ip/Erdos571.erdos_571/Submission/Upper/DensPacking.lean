import Submission.Upper.DensTemplate

/-! # Packing mutually nonadjacent pieces -/

open SimpleGraph Finset

namespace Erdos571.Densify

/-- If each piece embeds even when the previously used vertices are forbidden,
then the whole graph embeds. The partition need only be constant on edges. -/
theorem pack {W V I : Type*} [Fintype W] [Fintype I] (H : SimpleGraph W) (G : SimpleGraph V)
    (key : W → I) (hkey : ∀ ⦃v w⦄, H.Adj v w → key v = key w)
    (one : ∀ (i : I) (F : Finset V), F.card ≤ Fintype.card W →
      H.induce {v | key v = i} ⊑ G.induce (↑F : Set V)ᶜ) : H ⊑ G := by
  classical
  let S (s : Finset I) := {v | key v ∈ s}
  have build (s : Finset I) : H.induce (S s) ⊑ G := by
    induction s using Finset.induction_on with
    | empty =>
      have he (x : S ∅) : False := Finset.notMem_empty _ x.property
      exact ⟨⟨⟨fun x ↦ (he x).elim, fun {x} ↦ (he x).elim⟩, fun {x} ↦ (he x).elim⟩⟩
    | insert i s _ prev =>
      obtain ⟨p⟩ := prev
      let F := univ.image (fun x : S s ↦ p x)
      have hF : F.card ≤ Fintype.card W := card_image_le.trans (by
        rw [card_univ]; apply Fintype.card_subtype_le)
      obtain ⟨q⟩ := one i F hF
      have old (x : S (insert i s)) (h : key x.val ≠ i) : x.val ∈ S s :=
        (mem_insert.mp x.property).resolve_left h
      let f (x : S (insert i s)) := if h : key x.val = i then (q ⟨x.val,h⟩).val else p ⟨x.val,old x h⟩
      have pF (x : S s) : p x ∈ F := mem_image_of_mem _ (mem_univ x)
      refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
      · intro x y had
        have heq := hkey (show H.Adj x.val y.val from had)
        by_cases h : key x.val = i
        · have h' := heq.symm.trans h
          simp only [f,dif_pos h,dif_pos h']
          exact (q.toHom.map_adj (v := ⟨x.val,h⟩) (w := ⟨y.val,h'⟩) had)
        · have h' : key y.val ≠ i := fun h' ↦ h (heq.trans h')
          simp only [f,dif_neg h,dif_neg h']
          exact (p.toHom.map_adj (v := ⟨x.val,old x h⟩) (w := ⟨y.val,old y h'⟩) had)
      · intro x y hxy
        change f x = f y at hxy
        by_cases hx : key x.val = i <;> by_cases hy : key y.val = i <;> simp only [f,hx,hy,dif_pos] at hxy
        · exact Subtype.ext (congrArg (fun v : {w : W // key w = i} ↦ v.val) (q.injective (Subtype.ext hxy)))
        · exact ((q ⟨x.val,hx⟩).property (hxy ▸ pF _)).elim
        · exact ((q ⟨y.val,hy⟩).property (hxy.symm ▸ pF _)).elim
        · exact Subtype.ext (congrArg (fun v : S s ↦ v.val) (p.injective hxy))
  obtain ⟨p⟩ := build univ
  let e : Copy H (H.induce (S univ)) :=
    ⟨⟨fun x ↦ ⟨x,mem_univ _⟩, fun h ↦ h⟩, fun _ _ h ↦ congrArg Subtype.val h⟩
  exact ⟨p.comp e⟩

end Erdos571.Densify
