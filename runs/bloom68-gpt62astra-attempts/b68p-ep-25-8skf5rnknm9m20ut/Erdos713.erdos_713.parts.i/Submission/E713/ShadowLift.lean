import Submission.E713.ShadowGood

/-! # Collision of two good trajectories at the same three roots

The last colors are filled from the two original closing groups. Injectivity
is on all 29 labels, not merely separately on the two bipartition classes.
-/
namespace E713.Shadow.Rows
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℝ} {R : Rows G r}

private def key : Fin 5 → Fin 3 ⊕ Fin 2 := ![.inl 0,.inl 1,.inl 2,.inr 0,.inr 1]
private def slot : VJ → (Fin 2 × Slot) ⊕ (Fin 3 ⊕ Fin 2)
  | .inl (.inl (j,i)) => .inl (j,.inl i)
  | .inl (.inr c) => .inr (key c)
  | .inr ((j,i),k) => .inl (j,.inr (i,k))
private lemma slot_inj : Function.Injective slot := by
  have ki : Function.Injective key := by intro i j e; fin_cases i <;> fin_cases j <;> simp_all [key]
  rintro ((s|c)|⟨g,k⟩) ((s'|c')|⟨g',k'⟩) e <;>
    first | exact congrArg (Sum.inl ∘ Sum.inr) (ki (Sum.inr.inj e)) | simp_all [slot,Prod.ext_iff]

theorem good_collision (hr : 30 ≤ r) (hf : J.Free G) {h : Roots V} {x y : States V}
    (hx : R.Good h x) (hy : R.Good h y) : ∃ u v, R.label x u = R.label y v := by
  let : Nonempty V := ⟨h 0⟩
  by_contra! sep
  let X : Fin 2 → States V := ![x,y]
  have hg (j : Fin 2) : R.Good h (X j) := by fin_cases j <;> assumption
  let A (p : Fin 2 × Slot) := R.label (X p.1) p.2
  have ai : Function.Injective A := by
    rintro ⟨j,u⟩ ⟨j',v⟩ huv; by_cases he : j = j'
    · subst j'; exact Prod.ext rfl ((hg j).state.2 huv)
    · fin_cases j <;> fin_cases j' <;> first | exact (he rfl).elim | exact (sep _ _ huv).elim | exact (sep _ _ huv.symm).elim
  let S := univ.image A ∪ univ.image h
  have sc : S.card ≤ 27 := (card_union_le ..).trans (by exact (Nat.add_le_add card_image_le card_image_le).trans (by simp [Slot]))
  have isS (p) : A p ∈ S := mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  have inS (i) : h i ∈ S := mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  let C j := R.bag (X j 3) (X j 0)
  have cc (j) : 30 ≤ (C j).card := by exact_mod_cast hr.trans (R.big _ _ ((hg j).state.1 3).1)
  obtain ⟨t₀,hm₀,hn₀⟩ := exists_mem_notMem_of_card_lt_card (s := S) (t := C 0) (by have := cc 0; omega)
  obtain ⟨t₁,hm₁,hn₁⟩ := exists_mem_notMem_of_card_lt_card (s := insert t₀ S) (t := C 1) (by have := cc 1; have := card_insert_le t₀ S; omega)
  rw [mem_insert,not_or] at hn₁
  let t : Fin 2 → V := ![t₀,t₁]
  have ti : Function.Injective t := by intro i j e; fin_cases i <;> fin_cases j <;> first | rfl | exact (hn₁.1 e).elim | exact (hn₁.1 e.symm).elim
  have fresh (j) : t j ∉ S := by fin_cases j; exact hn₀; exact hn₁.2
  have term (j) : t j ∈ C j := by fin_cases j <;> assumption
  let B := Sum.elim h t
  have bi : Function.Injective B := Sum.elim_injective.mpr ⟨hx.inj,ti,fun i j he ↦ fresh j (he ▸ inS i)⟩
  let f := (Sum.elim A B) ∘ slot
  have fi : Function.Injective f := by
    apply Function.Injective.comp _ slot_inj
    refine Sum.elim_injective.mpr ⟨ai,bi,?_⟩
    rintro ⟨j,u⟩ (i|j') e
    · change R.label (X j) u = h i at e; exact (hg j).away i (e ▸ R.label_mem (X j) u)
    · change A (j,u) = t j' at e; exact fresh j' (e ▸ isS (j,u))
  have adj (a : Anchor) (g : Gate) (k : Fin 2) (ha : AtGate a g) : G.Adj (f (.inr (g,k))) (f (.inl a)) := by
    obtain ⟨j,i⟩ := g
    cases a with
    | inl s =>
      change s = (j,i) ∨ s = (j,i+1) at ha
      rcases ha with rfl|rfl
      · exact R.left _ _ ((hg j).state.1 i).1 k
      · exact R.right _ _ _ ((hg j).state.1 i).1 k
    | inr c =>
      change c = color (j,i) at ha; subst c
      fin_cases i
      · exact R.right _ _ _ ((hg j).live 0) k
      · exact R.right _ _ _ ((hg j).live 1) k
      · exact R.right _ _ _ ((hg j).live 2) k
      · have hterm := R.right _ _ _ (term j) k
        fin_cases j <;> exact hterm
  apply hf; refine ⟨⟨⟨f,?_⟩,fi⟩⟩
  rintro (a|⟨g,k⟩) (a'|⟨g',k'⟩) e
  · exact e.elim
  · exact (adj _ _ _ e).symm
  · exact adj _ _ _ e
  · exact e.elim

end
end E713.Shadow.Rows
