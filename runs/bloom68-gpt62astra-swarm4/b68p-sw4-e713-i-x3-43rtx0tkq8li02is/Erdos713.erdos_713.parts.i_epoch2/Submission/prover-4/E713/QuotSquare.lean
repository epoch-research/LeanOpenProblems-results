import Submission.E713.PortStats

open SimpleGraph Finset
open scoped Classical BigOperators

noncomputable section
namespace E713.Port.Quotient

variable {A B : Type*}

/-- Three other sides of a square, oriented from `i` to `j`. -/
def Detour (W : SimpleGraph A) (i j : A) : Prop :=
  ∃ z w, z ≠ j ∧ w ≠ i ∧ W.Adj i z ∧ W.Adj z w ∧ W.Adj w j

theorem detour_flip {W : SimpleGraph A} {i j : A} : Detour W i j → Detour W j i := by
  rintro ⟨z,w,hz,hw,hiz,hzw,hwj⟩
  exact ⟨w,z,hw,hz,hwj.symm,hzw.symm,hiz.symm⟩

/-- Delete all edges that are on a square of the original support. -/
def trim (W : SimpleGraph A) : SimpleGraph A where
  Adj i j := W.Adj i j ∧ ¬ Detour W i j
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun d => h.2 (detour_flip d)⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem trim_linear [Fintype A] (W : SimpleGraph A) (i j : A) (hij : i ≠ j) :
    C (trim W) i j ≤ 1 := by
  apply card_le_one_iff.mpr
  intro a b ha hb
  obtain ⟨hia,hja⟩ := mem_inter.mp ha
  obtain ⟨hib,hjb⟩ := mem_inter.mp hb
  simp only [mem_neighborFinset] at hia hja hib hjb
  by_contra hab
  exact hia.2 ⟨b,j,Ne.symm hab,hij.symm,hib.1,hjb.1.symm,hja.1⟩

theorem trim_lift {W : SimpleGraph A} {G : SimpleGraph B} (F : Copy (Blow4 W) G) :
    Blow4 (trim W) ⊑ G := F.isContained.mono_left (fun _ _ h => h.1)

theorem rich_copy {W : SimpleGraph A} {G : SimpleGraph B} (F : Copy W G) {a b : A}
    (h : Rich W a b) : Rich G (F a) (F b) := by
  obtain ⟨f,g,hm,hp⟩ := h
  obtain ⟨hf,hg,hfg⟩ := Sum.elim_injective.mp hm
  refine ⟨F ∘ f, F ∘ g, (F.injective.comp hf).sumElim (F.injective.comp hg)
    (fun i j => F.injective.ne (hfg i j)), ?_⟩
  intro i
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hp i
  exact ⟨F.injective.ne h₁, F.injective.ne h₂, F.injective.ne h₃, F.injective.ne h₄,
    F.toHom.map_adj h₅, F.toHom.map_adj h₆, F.toHom.map_adj h₇⟩

private theorem sep₁ {i j : A} {b c : Fin 4} (h : i ≠ j) : (i,b) ≠ (j,c) :=
  fun e => h (congrArg Prod.fst e)

private theorem sep₂ {i j : A} {b c : Fin 4} (h : b ≠ c) : (i,b) ≠ (j,c) :=
  fun e => h (congrArg Prod.snd e)

private def interior (j z : A) (c : Fin 4) : Fin 3 ⊕ Fin 4 → A × Fin 4 :=
  Sum.elim (fun k => (j,c.succAbove k)) (fun k => (z,k))

private theorem interior_inj {j z : A} (h : j ≠ z) (c : Fin 4) :
    Function.Injective (interior j z c) :=
  Sum.elim_injective.mpr ⟨fun _ _ e => Fin.succAbove_right_injective (congrArg Prod.snd e),
    fun _ _ e => congrArg Prod.snd e, fun _ _ => sep₁ h⟩

/-- Four disjoint paths go around the square. Three more go through the unused slots of
`j` and `i` inside their full block; hence no degree assumption on the support is needed. -/
theorem rich_on_square {W : SimpleGraph A} {i j : A} (hij : W.Adj i j) (h : Detour W i j)
    (b c : Fin 4) : Rich (Blow4 W) (i,b) (j,c) := by
  obtain ⟨z,w,hz,hw,hiz,hzw,hwj⟩ := h
  let e : Fin 7 ≃ Fin 3 ⊕ Fin 4 := (finSumFinEquiv (m := 3) (n := 4)).symm
  let f := interior j z c
  let g := interior i w b
  have hfg (s t : Fin 3 ⊕ Fin 4) : f s ≠ g t := by
    cases s <;> cases t
    · exact sep₁ hij.ne.symm
    · exact sep₁ hwj.ne.symm
    · exact sep₁ hiz.ne.symm
    · exact sep₁ hzw.ne
  refine ⟨f ∘ e, g ∘ e, ((interior_inj hz.symm c).comp e.injective).sumElim
    ((interior_inj hw.symm b).comp e.injective) (fun s t => hfg (e s) (e t)), ?_⟩
  intro t
  simp only [Function.comp_apply]
  cases e t with
  | inl k => exact ⟨sep₁ hij.ne.symm, sep₂ (c.succAbove_ne k), sep₂ (b.succAbove_ne k),
                      sep₁ hij.ne, hij, hij.symm, hij⟩
  | inr k => exact ⟨sep₁ hiz.ne.symm, sep₁ hz, sep₁ hw, sep₁ hwj.ne, hiz, hzw, hwj⟩

variable [Fintype A] [Fintype B]

def dartSet (W : SimpleGraph A) : Finset (A × A) := univ.filter (fun p => W.Adj p.1 p.2)

theorem mem_dartSet {W : SimpleGraph A} {p : A × A} : p ∈ dartSet W ↔ W.Adj p.1 p.2 := by
  simp [dartSet]

theorem card_dartSet (W : SimpleGraph A) : (dartSet W).card = Darts W := by
  rw [Darts, W.sum_degrees_eq_twice_card_edges, W.two_mul_card_edgeFinset]
  congr 1

/-- All sixteen fine darts of each deleted support dart inject into the surplus over the
poor darts. Both counts are directed. -/
theorem trim_budget {W : SimpleGraph A} {G : SimpleGraph B} (F : Copy (Blow4 W) G) :
    Darts (trim W) ≤ Darts W ∧ 16 * Darts W + PoorDarts G ≤ 16 * Darts (trim W) + Darts G := by
  let D := dartSet W \ dartSet (trim W)
  let P := univ.filter (fun p : B × B => G.Adj p.1 p.2 ∧ ¬Rich G p.1 p.2)
  have hD : dartSet (trim W) ⊆ dartSet W := fun _ hp => mem_dartSet.mpr (mem_dartSet.mp hp).1
  have hP : P ⊆ dartSet G := fun _ hp => mem_dartSet.mpr (mem_filter.mp hp).2.1
  have dCount : D.card + Darts (trim W) = Darts W := by
    rw [← card_dartSet, ← card_dartSet]; exact card_sdiff_add_card_eq_card hD
  have pCount : (dartSet G \ P).card + PoorDarts G = Darts G := by
    rw [← card_dartSet]; exact card_sdiff_add_card_eq_card hP
  let send (t : (A × A) × (Fin 4 × Fin 4)) : B × B :=
    (F (t.1.1, t.2.1), F (t.1.2, t.2.2))
  have hi : Function.Injective send := by
    rintro ⟨⟨i,j⟩,⟨b,c⟩⟩ ⟨⟨i',j'⟩,⟨b',c'⟩⟩ he
    have h₁ : (i,b) = (i',b') := F.injective (congrArg Prod.fst he)
    have h₂ : (j,c) = (j',c') := F.injective (congrArg Prod.snd he)
    cases h₁; cases h₂; rfl
  have hm : Set.MapsTo send ↑(D ×ˢ (univ : Finset (Fin 4 × Fin 4))) ↑(dartSet G \ P) := by
    rintro ⟨⟨i,j⟩,⟨b,c⟩⟩ ht
    have hd := mem_sdiff.mp (mem_product.mp ht).1
    have hij : W.Adj i j := mem_dartSet.mp hd.1
    have hsq : Detour W i j := by
      by_contra e
      exact hd.2 (mem_dartSet.mpr (show (trim W).Adj i j from ⟨hij,e⟩))
    have rich := rich_copy F (rich_on_square hij hsq b c)
    have adj := F.toHom.map_adj (show (Blow4 W).Adj (i,b) (j,c) from hij)
    exact mem_sdiff.mpr ⟨mem_dartSet.mpr adj, fun hp => (mem_filter.mp hp).2.2 rich⟩
  have cost := card_le_card_of_injOn send hm hi.injOn
  simp only [card_product, card_univ, Fintype.card_prod, Fintype.card_fin] at cost
  omega

end E713.Port.Quotient
