import FormalConjecturesUtil

/-! Double counting for sparse transitive comparison graphs. -/

open Finset

namespace OrderedLayer20

variable {α β : Type*}

/-- All comparable pairs of sites. -/
noncomputable def comps (P : Finset α) (r : α → α → Prop) : Finset (α × α) := by
  classical exact (P ×ˢ P).filter (fun w => r w.1 w.2)

/-- All sites below the second seed or above the first. -/
noncomputable def seedBlock (P : Finset α) (r : α → α → Prop) (w : α × α) : Finset α := by
  classical exact P.filter (fun u => r u w.2 ∨ r w.1 u)

/-- A direct size bound in terms of two degrees. -/
theorem seedBlock_card_le (P : Finset α) (r : α → α → Prop) [DecidableRel r] (w : α × α) :
    (seedBlock P r w).card ≤ (P.filter (fun a => r a w.2)).card + (P.filter (r w.1)).card := by
  classical
  have he : seedBlock P r w = P.filter (fun a => r a w.2) ∪ P.filter (r w.1) := by
    ext z
    simp [seedBlock, and_or_left]
  rw [he]
  exact card_union_le ..

/-- Restrict to triples entirely in one block. -/
noncomputable def insideBlock (E : Finset β) (x y z : β → α) (B : Finset α) : Finset β := by
  classical exact E.filter (fun e => x e ∈ B ∧ y e ∈ B ∧ z e ∈ B)

/-- Multiplicity of the middle coordinate of a triple. -/
noncomputable def midFiber (E : Finset β) (y : β → α) (e : β) : Finset β := by
  classical exact E.filter (fun f => y f = y e)

/-- A densely occupied block from many pair-injective 3-chains. If `r` has max
in- and out-degree `d`, the output block has at most `2 * d` sites. -/
theorem dense_transitive_block (P : Finset α) (E : Finset β) (hE : E.Nonempty)
    (r : α → α → Prop) (hrt : ∀ {a b c}, r a b → r b c → r a c)
    (x y z : β → α) (hP : ∀ e ∈ E, x e ∈ P ∧ y e ∈ P ∧ z e ∈ P)
    (hchain : ∀ e ∈ E, r (x e) (y e) ∧ r (y e) (z e))
    (hxy : Set.InjOn (fun e => (x e,y e)) (↑E))
    (hyz : Set.InjOn (fun e => (y e,z e)) (↑E))
    (k : ℕ) (hk : ∀ e ∈ E, k ≤ (midFiber E y e).card) :
    ∃ w ∈ comps P r, E.card * k^2 ≤ (comps P r).card *
      (insideBlock E x y z (seedBlock P r w)).card := by
  classical
  let I (e : β) (w : α × α) :=
    x e ∈ seedBlock P r w ∧ y e ∈ seedBlock P r w ∧ z e ∈ seedBlock P r w
  have hInc (e) (he : e ∈ E) : k^2 ≤ ((comps P r).bipartiteAbove I e).card := by
    let F := midFiber E y e
    let g (d : β × β) : α × α := (x d.1, z d.2)
    have memF (t : β) (ht : t ∈ F) : t ∈ E ∧ y t = y e := mem_filter.mp ht
    have hle := Finset.card_le_card_of_injOn (s := F ×ˢ F)
      (t := (comps P r).bipartiteAbove I e) g (fun d hd => by
        obtain ⟨hl,hr⟩ := mem_product.mp hd
        obtain ⟨hL,hLY⟩ := memF d.1 hl
        obtain ⟨hR,hRY⟩ := memF d.2 hr
        have h1 := (hchain d.1 hL).1
        have h2 := (hchain d.2 hR).2
        rw [hLY] at h1
        rw [hRY] at h2
        refine (mem_bipartiteAbove I).mpr ⟨?_, ?_⟩
        · exact mem_filter.mpr ⟨mem_product.mpr ⟨(hP d.1 hL).1, (hP d.2 hR).2.2⟩,
            hrt h1 h2⟩
        · exact ⟨mem_filter.mpr ⟨(hP e he).1, Or.inl (hrt (hchain e he).1 h2)⟩,
            mem_filter.mpr ⟨(hP e he).2.1, Or.inl h2⟩,
            mem_filter.mpr ⟨(hP e he).2.2, Or.inr (hrt h1 (hchain e he).2)⟩⟩) (by
        intro d hd b hb heq
        obtain ⟨hd1,hd2⟩ := mem_product.mp hd
        obtain ⟨hb1,hb2⟩ := mem_product.mp hb
        obtain ⟨hD1,hDY1⟩ := memF d.1 hd1
        obtain ⟨hD2,hDY2⟩ := memF d.2 hd2
        obtain ⟨hB1,hBY1⟩ := memF b.1 hb1
        obtain ⟨hB2,hBY2⟩ := memF b.2 hb2
        have hx : x d.1 = x b.1 := Prod.mk.inj heq |>.1
        have hz : z d.2 = z b.2 := Prod.mk.inj heq |>.2
        exact Prod.ext (hxy hD1 hB1 (Prod.ext hx (hDY1.trans hBY1.symm)))
          (hyz hD2 hB2 (Prod.ext (hDY2.trans hBY2.symm) hz)))
    calc
      k^2 ≤ F.card^2 := Nat.pow_le_pow_left (hk e he) _
      _ = (F ×ˢ F).card := by simp [pow_two]
      _ ≤ _ := hle
  have hn : (comps P r).Nonempty := by
    obtain ⟨e,he⟩ := hE
    exact ⟨(x e,z e),mem_filter.mpr ⟨mem_product.mpr ⟨(hP e he).1,(hP e he).2.2⟩,
      hrt (hchain e he).1 (hchain e he).2⟩⟩
  obtain ⟨w,hw,hm⟩ := (comps P r).exists_max_image
    (fun v => (insideBlock E x y z (seedBlock P r v)).card) hn
  refine ⟨w,hw,?_⟩
  exact card_mul_le_card_mul I hInc (fun v hv => hm v hv)

end OrderedLayer20
