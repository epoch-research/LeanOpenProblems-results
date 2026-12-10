import Submission.E713.WordRecords

/-! # Two clean cycles with common roots and distinct terminals lift `J`

The restricted end of a collision is a state or a physical witness. In
particular, a terminal on the unrestricted end causes no loss of control.
-/
namespace E713.Word
open SimpleGraph Round
noncomputable section
variable {V : Type*} [Fintype V] (G : SimpleGraph V) (D : Steiner V)

def Clash (x y : States V) := ∃ u v, label G D x u = label G D y (offSlot v)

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

theorem distinct_clash (hs : Cert G D) (hf : J.Free G) {x y : States V}
    (hx : Clean G D x) (hy : Clean G D y) (hr : roots D x = roots D y)
    (ht : terminal D x ≠ terminal D y) : Clash G D x y ∨ Clash G D y x := by
  classical
  by_contra! h
  obtain ⟨hn,hn'⟩ := h
  let X : Fin 2 → States V := ![x,y]
  have good (j : Fin 2) : Clean G D (X j) := by fin_cases j <;> assumption
  have same (j : Fin 2) : roots D (X j) = roots D x := by fin_cases j; rfl; exact hr.symm
  let A (p : Fin 2 × PrivateSlot) := label G D (X p.1) (priv p.2)
  have cross (u v : PrivateSlot) : A (0,u) ≠ A (1,v) := by
    rintro eq
    cases u with
    | inl u => exact hn' ⟨priv v,u,eq.symm⟩
    | inr u => cases v with
      | inl v => exact hn ⟨priv (.inr u),v,eq⟩
      | inr v => exact ht eq
  have ai : Function.Injective A := by
    rintro ⟨j,u⟩ ⟨l,v⟩ e; by_cases he : j = l
    · subst l; exact Prod.ext rfl (priv_inj ((good j).2 e))
    · fin_cases j <;> fin_cases l <;> first | exact (he rfl).elim | exact (cross _ _ e).elim | exact (cross _ _ e.symm).elim
  let f := (Sum.elim A (roots D x)) ∘ layout
  have fi : Function.Injective f := by
    apply Function.Injective.comp _ layout_inj
    refine Sum.elim_injective.mpr ⟨ai,?_,?_⟩
    · intro i j eq; rw [← root_label G D,← root_label G D] at eq
      simpa using hx.2 eq
    · rintro ⟨j,u⟩ i eq
      rw [← same j,← root_label G D] at eq
      exact priv_not_root u i ((good j).2 eq)
  have adj (a : Anchor) (g : Gate) (k : Fin 2) (ha : AtGate a g) : G.Adj (f (.inr (g,k))) (f (.inl a)) := by
    obtain ⟨j,i⟩ := g
    obtain ⟨z,hz⟩ := (good j).1 i
    have hw := (witness_spec G D hs hz).2 k
    cases a with
    | inl q =>
      change q = (j,i) ∨ q = (j,i+1) at ha
      rcases ha with rfl|rfl; exact hw.1; exact hw.2.1
    | inr c =>
      change c = color (j,i) at ha; subst c
      have eq : f (.inl (.inr (color (j,i)))) = D.row (X j i) (X j (i+1)) := by
        fin_cases i
        · exact congrFun (same j).symm 0
        · exact congrFun (same j).symm 1
        · exact congrFun (same j).symm 2
        · fin_cases j <;> rfl
      rw [eq,D.row_of_eq hz]; exact hw.2.2
  apply hf; refine ⟨⟨⟨f,?_⟩,fi⟩⟩
  rintro (a|⟨g,k⟩) (a'|⟨g',k'⟩) e
  · exact e.elim
  · exact (adj _ _ _ e).symm
  · exact adj _ _ _ e
  · exact e.elim

end
end E713.Word
