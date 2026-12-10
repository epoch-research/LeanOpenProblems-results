import Submission.E713.TableRecords

/-! # Two separated cycles with equal prefix colors lift the actual graph J -/
namespace E713.Table.Menu
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V} (M : Menu G)

/-- The restricted end of a cross collision must be a state or a physical
witness. A specified closing color alone need not have small multiplicity. -/
def conflict (x y : States V) := ∃ t s u v, M.label t x u = M.label s y (offSlot v)

private abbrev PrivateSlot := Off ⊕ Unit
private def priv : PrivateSlot → Slot
  | .inl u => offSlot u
  | .inr _ => .inr (3,none)
private lemma priv_inj : Function.Injective priv := by decide
private lemma priv_not_root (u : PrivateSlot) (i : Fin 3) : priv u ≠ .inr (i.castSucc,none) := by
  revert u i; decide
private abbrev Layout := (Fin 2 × PrivateSlot) ⊕ Fin 3
private def colSlot : Fin 5 → Layout := ![.inr 0,.inr 1,.inr 2,.inl (0,.inr ()),.inl (1,.inr ())]
private def layout : VJ → Layout
  | .inl (.inl (j,i)) => .inl (j,.inl (.inl i))
  | .inl (.inr c) => colSlot c
  | .inr ((j,i),k) => .inl (j,.inl (.inr (i,k)))
private lemma layout_inj : Function.Injective layout := by decide

theorem clean_collision (hf : J.Free G) {x y : States V} (hx : M.clean x) (hy : M.clean y)
    (hr : M.roots x = M.roots y) : M.conflict x y ∨ M.conflict y x := by
  by_contra! h
  obtain ⟨hn,hn'⟩ := h
  have inj := M.pick_inj (hy.1 3)
  obtain ⟨s,hs⟩ : ∃ s, M.terminal 0 x ≠ M.terminal s y := by
    by_cases he : M.terminal 0 x = M.terminal 0 y
    · exact ⟨1,fun h ↦ (by decide : (0:Fin 2) ≠ 1) (inj (he.symm.trans h))⟩
    · exact ⟨0,he⟩
  let X : Fin 2 → States V := ![x,y]
  let T : Fin 2 → Fin 2 := ![0,s]
  have good (j : Fin 2) : M.clean (X j) := by fin_cases j <;> assumption
  have same (j : Fin 2) : M.roots (X j) = M.roots x := by fin_cases j; rfl; exact hr.symm
  let A (p : Fin 2 × PrivateSlot) := M.label (T p.1) (X p.1) (priv p.2)
  have cross (u v : PrivateSlot) : A (0,u) ≠ A (1,v) := by
    rintro eq
    cases u with
    | inl u => exact hn' ⟨s,0,priv v,u,eq.symm⟩
    | inr u => cases v with
      | inl v => exact hn ⟨0,s,priv (.inr u),v,eq⟩
      | inr v => exact hs eq
  have ai : Function.Injective A := by
    rintro ⟨j,u⟩ ⟨l,v⟩ e; by_cases he : j = l
    · subst l; exact Prod.ext rfl (priv_inj ((good j).2 (T j) e))
    · fin_cases j <;> fin_cases l <;> first | exact (he rfl).elim | exact (cross _ _ e).elim | exact (cross _ _ e.symm).elim
  let f := (Sum.elim A (M.roots x)) ∘ layout
  have fi : Function.Injective f := by
    apply Function.Injective.comp _ layout_inj
    refine Sum.elim_injective.mpr ⟨ai,?_,?_⟩
    · intro i j eq; rw [← M.root_eq 0,← M.root_eq 0] at eq
      simpa using (hx.2 0 eq)
    · rintro ⟨j,u⟩ i eq
      rw [← same j,← M.root_eq (T j)] at eq
      exact priv_not_root u i ((good j).2 _ eq)
  have adj (a : Anchor) (g : Gate) (k : Fin 2) (ha : AtGate a g) : G.Adj (f (.inr (g,k))) (f (.inl a)) := by
    obtain ⟨j,i⟩ := g
    have hw := (M.wit_spec (idx (T j) i) ((good j).1 i)).2 k
    cases a with
    | inl q =>
      change q = (j,i) ∨ q = (j,i+1) at ha
      rcases ha with rfl|rfl; exact hw.1; exact hw.2.1
    | inr c =>
      change c = color (j,i) at ha; subst c
      have eq : f (.inl (.inr (color (j,i)))) = M.pick (idx (T j) i) (X j i) (X j (i+1)) := by
        fin_cases i
        · exact congrFun (same j).symm 0
        · exact congrFun (same j).symm 1
        · exact congrFun (same j).symm 2
        · fin_cases j <;> rfl
      rw [eq]; exact hw.2.2
  apply hf; refine ⟨⟨⟨f,?_⟩,fi⟩⟩
  rintro (a|⟨g,k⟩) (a'|⟨g',k'⟩) e
  · exact e.elim
  · exact (adj _ _ _ e).symm
  · exact adj _ _ _ e
  · exact e.elim

end
end E713.Table.Menu
