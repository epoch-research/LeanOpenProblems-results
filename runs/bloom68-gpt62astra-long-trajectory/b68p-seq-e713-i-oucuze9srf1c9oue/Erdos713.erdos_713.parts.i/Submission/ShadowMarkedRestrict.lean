import Submission.ShadowMarkedBoard

/-! Restrict the dense-removal vertex type to the entries at a single pole.
Subtype passage here is injective and preserves the two local counts. -/
namespace Shadow713.Marked
open Finset Function SimpleGraph
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {R : Finset (V × V)} (p : Prescription G R)

def nodes (c : V → Fin 5) (o : V) := univ.filter fun x ↦ (x,o) ∈ R ∧ c o = 0 ∧ c (p.m x o) = 1 ∧ c x = 2

private theorem block_sub {L : ℕ} {c : V → Fin 5} {o z : V} : block p L c o z ⊆ nodes p c o := by
  intro x hx; have h := info p hx; exact mem_filter.mpr ⟨mem_univ _,h.radial,h.co,h.cg,h.cx⟩

def atPole (L : ℕ) (c : V → Fin 5) (o : V) : Board G R (nodes p c o) where
  o := o
  e := Embedding.subtype _
  g x := p.m x o
  h z x := p.m x z
  S z := univ.filter fun x : nodes p c o ↦ x.val ∈ block p L c o z
  col := c
  shade x := (mem_filter.mp x.2).2.2
  ray x := p.edge _ _ (mem_filter.mp x.2).2.1
  rod z x hx := by
    have h := info p (mem_filter.mp hx).2; have hh := p.edge _ _ h.spoke
    exact ⟨hh.1,hh.2,h.spoke,h.ch,h.cz⟩

theorem atPole_card (L : ℕ) (c : V → Fin 5) (o z : V) : ((atPole p L c o).S z).card = (block p L c o z).card := by
  apply card_bij (fun x _ ↦ x.val)
  · intro x hx; exact (mem_filter.mp hx).2
  · exact fun _ _ _ _ e ↦ Subtype.ext e
  · intro x hx; exact ⟨⟨x,block_sub p hx⟩,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩

theorem atPole_bad (L T : ℕ) (c : V → Fin 5) (o z : V) :
    ((atPole p L c o).bad T z).card = (fails p L T c o z).card := by
  apply card_bij (fun xy _ ↦ (xy.1.val,xy.2.val))
  · intro a ha; obtain ⟨hm,hf⟩ := mem_filter.mp ha; obtain ⟨hx,hy⟩ := mem_product.mp hm
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hx).2,(mem_filter.mp hy).2⟩,hf⟩
  · exact fun _ _ _ _ e ↦ Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))
  · rintro ⟨x,y⟩ h; obtain ⟨hm,hf⟩ := mem_filter.mp h; obtain ⟨hx,hy⟩ := mem_product.mp hm
    exact ⟨(⟨x,block_sub p hx⟩,⟨y,block_sub p hy⟩),mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hx⟩,mem_filter.mpr ⟨mem_univ _,hy⟩⟩,hf⟩,rfl⟩

theorem nodes_cap {d : ℕ} (hd : ∀ v, deg G v ≤ d) (c : V → Fin 5) (o : V) :
    Fintype.card (nodes p c o) ≤ d^2 := by
  rw [Fintype.card_coe]; refine (card_le_card (t := ball₂ G o) ?_).trans (ball₂_card hd _)
  intro x hx; have h := p.edge _ _ (mem_filter.mp hx).2.1; exact mem_ball₂ h.2 h.1

end
end Shadow713.Marked
