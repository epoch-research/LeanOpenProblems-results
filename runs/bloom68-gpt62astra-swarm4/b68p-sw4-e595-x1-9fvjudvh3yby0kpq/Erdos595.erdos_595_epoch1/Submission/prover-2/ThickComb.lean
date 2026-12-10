import Submission.MasterDefs

/-! # End-homogeneous branches in a well-ordered tree of levels

At each level we select one candidate branch for each possible earlier color
history. A letter diagonalizing against this entire pool is put on the final
branch. After the branch is built, its earlier colors recursively identify the
appropriate candidate at each level.
-/
namespace E595
namespace ThickAux
open Set Function

private abbrev Letter (I C : Type) := Set (I → C)
private abbrev Branch (I C : Type) := I → Letter I C

variable {I C : Type} [LinearOrder I] [WellFoundedLT I]

private abbrev History (C : Type) (i : I) := Iio i → C

private abbrev State (C : Type) (i : I) :=
  Letter I C × (History C i → Branch I C)

private def cut {j i : I} (hji : j < i) (σ : History C i) : History C j :=
  fun k => σ ⟨k, lt_trans k.2 hji⟩

private def Wants (h : Branch I C → Branch I C → C) (i : I)
    (past : (j : I) → j < i → State C j) (σ : History C i) (x : Branch I C) : Prop :=
  ∀ j (hji : j < i), x j = (past j hji).1 ∧
      h ((past j hji).2 (cut hji σ)) x = σ ⟨j, hji⟩

private noncomputable def pick (h : Branch I C → Branch I C → C) (i : I)
    (past : (j : I) → j < i → State C j) (σ : History C i) : Branch I C := by
  classical
  exact if e : ∃ x, Wants h i past σ x then e.choose else fun _ => ∅

omit [WellFoundedLT I] in
private theorem pick_ok (h : Branch I C → Branch I C → C) (i : I)
    (past : (j : I) → j < i → State C j) (σ : History C i)
    (e : ∃ x, Wants h i past σ x) : Wants h i past σ (pick h i past σ) := by
  classical
  simp only [pick, dif_pos e]
  exact e.choose_spec

private def diagonal {β : Type} (p : β → Set β) : Set β := {s | s ∉ p s}

private theorem diag_ne {β : Type} (p : β → Set β) (s : β) : diagonal p ≠ p s := by
  intro he
  have h : s ∉ p s ↔ s ∈ p s := Set.ext_iff.mp he s
  exact not_iff_self h

private noncomputable def next (h : Branch I C → Branch I C → C) (i : I)
    (past : (j : I) → j < i → State C j) : State C i :=
  let y := pick h i past
  ⟨diagonal (fun f : I → C => y (fun k => f k) i), y⟩

private noncomputable def st (h : Branch I C → Branch I C → C) (i : I) : State C i :=
  wellFounded_lt.fix (C := State C) (next h) i

private theorem st_eq (h : Branch I C → Branch I C → C) (i : I) :
    st h i = next h i (fun j _ => st h j) := by
  exact WellFounded.fix_eq wellFounded_lt _ _

private theorem endhom (h : Branch I C → Branch I C → C) :
    ∃ (z : Branch I C) (e : I → Branch I C),
      (∀ i, e i i ≠ z i) ∧ ∀ j i, j < i → e i j = z j ∧ h (e j) (e i) = h (e j) z := by
  let z : Branch I C := fun i => (st h i).1
  let read (i : I) (s : (j : I) → j < i → C) := h ((st h i).2 (fun j => s j j.2)) z
  let f : I → C := wellFounded_lt.fix (C := fun _ => C) read
  let e : I → Branch I C := fun i => (st h i).2 (fun j => f j)
  have hf (i : I) : f i = h (e i) z := WellFounded.fix_eq wellFounded_lt read i
  refine ⟨z, e, ?_, ?_⟩
  · intro i
    change (st h i).2 (fun j => f j) i ≠ (st h i).1
    rw [st_eq h i]
    exact (diag_ne (fun γ : I → C => pick h i (fun k _ => st h k) (fun j => γ j) i) f).symm
  · intro j i hji
    have hw : Wants h i (fun k _ => st h k) (fun k => f k) z :=
      fun k _ => ⟨rfl, (hf k).symm⟩
    have hp := pick_ok h i (fun k _ => st h k) (fun k => f k) ⟨_, hw⟩ j hji
    have he (k : I) : e k = pick h k (fun l _ => st h l) (fun j => f j) := by
      change (st h k).2 (fun j => f j) = _
      rw [st_eq h k]
      rfl
    rw [he i]
    exact ⟨hp.1, hp.2.trans (hf j)⟩

private noncomputable def first {J X : Type} [LinearOrder J] [WellFoundedLT J] [Nonempty J]
    (p q : J → X) : J := by
  classical
  exact if h : ({i | p i ≠ q i} : Set J).Nonempty then wellFounded_lt.min _ h else Classical.arbitrary J

private theorem first_eq {J X : Type} [LinearOrder J] [WellFoundedLT J] [Nonempty J]
    {p q : J → X} {i : J} (before : ∀ j < i, p j = q j) (diff : p i ≠ q i) : first p q = i := by
  classical
  have hne : ({j | p j ≠ q j} : Set J).Nonempty := ⟨i, diff⟩
  simp only [first, dif_pos hne]
  apply le_antisymm
  · exact le_of_not_gt <| wellFounded_lt.not_lt_min _ diff
  · apply le_of_not_gt
    intro hl
    exact (wellFounded_lt.min_mem _ hne : p _ ≠ q _) (before _ hl)

private theorem first_symm {J X : Type} [LinearOrder J] [WellFoundedLT J] [Nonempty J]
    (p q : J → X) : first p q = first q p := by
  classical
  have hs : {j | p j ≠ q j} = {j | q j ≠ p j} := Set.ext fun j => ne_comm
  simp only [first, hs]

/-- Produce the bounded-table thick comb required by the marked-shift reduction. -/
theorem existsThickComb (K T : Type) [LinearOrder K] [WellFoundedLT K] [Nonempty K]
    [LinearOrder T] [WellFoundedLT T] [Nonempty T] : Nonempty (ThickComb K T) := by
  let J := K ×ₗ T
  let C := K → Set ℕ
  let Z := Branch J C
  refine ⟨⟨Z, fun p q => (ofLex (first p q)).1, fun p q => congrArg (fun j : J => (ofLex j).1) (first_symm p q), ?_⟩⟩
  intro h
  obtain ⟨z, e, hdiff, hpair⟩ := endhom h
  have hfirst {u v : J} (huv : u < v) : first (e u) (e v) = u := by
    apply first_eq
    · intro j hju
      exact (hpair j u hju).1.trans (hpair j v (hju.trans huv)).1.symm
    · rw [(hpair u v huv).1]
      exact hdiff u
  have hne {u v : J} (huv : u < v) : e u ≠ e v := by
    intro he
    exact hdiff u ((congrFun he u).trans (hpair u v huv).1)
  have hi : Injective e := by
    intro u v he
    exact le_antisymm (le_of_not_gt (fun h => hne h he.symm)) (le_of_not_gt (fun h => hne h he))
  refine ⟨z, ⟨e, hi⟩, fun u v huv => ⟨congrArg (fun j : J => (ofLex j).1) (hfirst huv), (hpair u v huv).2⟩⟩

end ThickAux
export ThickAux (existsThickComb)
end E595
