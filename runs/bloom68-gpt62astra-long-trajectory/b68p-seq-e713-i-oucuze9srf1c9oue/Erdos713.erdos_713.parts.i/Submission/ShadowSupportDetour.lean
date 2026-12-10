import Submission.ShadowLiftAPI

/-! Restore the split flag of `J` on actual host labels. The old middle of slot
20 is no longer reserved; in particular it may be the last interior of the
four-path, as happens when replacing just the first edge of the short join. -/
namespace Shadow713.Support
open SimpleGraph Function
noncomputable section

private abbrev OldMid := {j : Fin 28 // j ≠ 20}
private abbrev Old := Fin 15 ⊕ OldMid
private abbrev Label := Old ⊕ Fin 3

private def branchIx : Fin 16 → Label := Fin.lastCases (.inr 1) (fun i ↦ .inl (.inl i))
private def middleIx : Fin 29 → Label := Fin.lastCases (.inr 0) (fun j ↦
  if hj : j = 20 then .inr 2 else .inl (.inr ⟨j,hj⟩))

private theorem branch_inj : Injective branchIx := by decide
private theorem middle_inj : Injective middleIx := by decide
private theorem disjoint_ix : ∀ i j, branchIx i ≠ middleIx j := by decide
private theorem kept_ix : ∀ j : Fin 28, ∀ hj : j ≠ 20,
    branchIx (fst j.castSucc) = .inl (.inl (closedFst j)) ∧
    branchIx (snd j.castSucc) = .inl (.inl (closedSnd j)) ∧
    middleIx j.castSucc = .inl (.inr ⟨j,hj⟩) := by decide

variable {V : Type*} {G H : SimpleGraph V}

/-- Replace the short join by the four-edge path through `t 0, t 1, t 2`,
checking the two modified slots and all the unchanged slots of `fst,snd`. -/
theorem restore (f : ClosedLift H) (hHG : H ≤ G) (t : Fin 3 → V) (hit : Injective t)
    (hr : ∀ i j, f.role i ≠ t j) (hm : ∀ i : {j : Fin 28 // j ≠ 20}, ∀ j, f.mid i ≠ t j)
    (e₀ : G.Adj (f.role 6) (t 0)) (e₁ : G.Adj (t 0) (t 1))
    (e₂ : G.Adj (t 1) (t 2)) (e₃ : G.Adj (f.role 13) (t 2)) : J ⊑ G := by
  let old : Old → V := Sum.elim f.role (fun j : OldMid ↦ f.mid j)
  let g := Sum.elim old t
  have ho : Injective old := f.injRole.sumElim (f.injMid.comp Subtype.val_injective) (fun i j ↦ f.disjoint i j)
  have hg : Injective g := ho.sumElim hit (by rintro (i|i) j; exact hr i j; exact hm i j)
  refine contains_iff.mpr ⟨g ∘ branchIx,g ∘ middleIx,hg.comp branch_inj,hg.comp middle_inj,
    fun i j ↦ hg.ne (disjoint_ix i j),?_⟩
  intro j; simp only [comp_apply]; cases j using Fin.lastCases with
  | last => exact ⟨e₀,e₁.symm⟩
  | cast j =>
    by_cases hj : j = 20
    · subst j; exact ⟨e₂,e₃⟩
    · obtain ⟨h₁,h₂,h₃⟩ := kept_ix j hj
      rw [h₁,h₂,h₃]; exact ⟨hHG (f.flags j).1,hHG (f.flags j).2⟩

/-- A copy has no isolated labels. Thus even on a spanning graph with
isolates every label of the lift belongs to the active colors. -/
theorem active (f : ClosedLift H) {P : V → Prop} (he : ∀ ⦃x y⦄, H.Adj x y → P x ∧ P y) :
    (∀ i, P (f.role i)) ∧ ∀ j, P (f.mid j) := by
  have used : ∀ i : Fin 15, ∃ j, closedFst j = i ∨ closedSnd j = i := by decide
  refine ⟨?_,fun j ↦ (he (f.flags j).1).2⟩
  intro i; obtain ⟨j,h|h⟩ := used i
  · exact h ▸ (he (f.flags j).1).1
  · exact h ▸ (he (f.flags j).2).1

end
end Shadow713.Support
