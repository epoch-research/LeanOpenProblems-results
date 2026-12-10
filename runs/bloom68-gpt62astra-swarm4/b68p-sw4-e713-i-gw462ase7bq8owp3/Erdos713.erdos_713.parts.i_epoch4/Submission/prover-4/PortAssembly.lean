import Submission.PortLayout

/-! # Assembling the spaced-port graph from its core and rooted books -/

namespace E713.Ports

open Finset SimpleGraph

@[simp] theorem RootBook.card_foot {V : Type*} {G : SimpleGraph V} {r : V} (p : RootBook G r) :
    p.foot.card = 29 := by simp [RootBook.foot, BookSlots]

@[simp] theorem RootBook.root_notMem_foot {V : Type*} {G : SimpleGraph V} {r : V}
    (p : RootBook G r) : r ∉ p.foot := by
  intro hr
  obtain ⟨j, hj⟩ := p.mem_foot.mp hr
  exact p.root_ne j hj.symm

/-- The core has 56 ports, 57 book roots (old lines or first witnesses),
and 49 second witnesses. Dummy lines are not part of the core. -/
inductive CoreSlot
  | port (p : Fin 7) (a : Fin 8)
  | root (r : Rt)
  | second (e : Link)
  deriving Fintype, DecidableEq

structure CorePlacement {V : Type*} (G : SimpleGraph V) where
  label : CoreSlot ↪ V
  old_inc : ∀ p l, incB p l → G.Adj (label (.port p (portAt p l))) (label (.root (.inl l)))
  first_inc : ∀ e p a, atLink e p a → G.Adj (label (.port p a)) (label (.root (.inr e)))
  second_inc : ∀ e p a, atLink e p a → G.Adj (label (.port p a)) (label (.second e))

/-- A book's root stays in the core; its hub and the two rows of leaves are
indexed by `BookSlots`. -/
private def nameSlot : JV → CoreSlot ⊕ Rt × BookSlots
  | .inl (.port p a) => .inl (.port p a)
  | .inl (.hub r) => .inr (r, hubIx)
  | .inl (.bookA r i) => .inr (r, nearIx i)
  | .inr (.old l) => .inl (.root (.inl l))
  | .inr (.first e) => .inl (.root (.inr e))
  | .inr (.second e) => .inl (.second e)
  | .inr (.bookB r i) => .inr (r, farIx i)

private theorem nameSlot_injective : Function.Injective nameSlot := by
  let readSlot : CoreSlot ⊕ Rt × BookSlots → JV
    | .inl (.port p a) => .inl (.port p a)
    | .inl (.root (.inl l)) => .inr (.old l)
    | .inl (.root (.inr e)) => .inr (.first e)
    | .inl (.second e) => .inr (.second e)
    | .inr (r, .inl _) => .inl (.hub r)
    | .inr (r, .inr (.inl i)) => .inl (.bookA r i)
    | .inr (r, .inr (.inr i)) => .inr (.bookB r i)
  have inv : Function.LeftInverse readSlot nameSlot := by
    rintro (p|l)
    · cases p <;> rfl
    · cases l <;> rfl
  exact inv.injective

/-- A core placement together with fresh, pairwise disjoint books gives an
ordinary injective (not necessarily induced) copy of the encoded graph. -/
theorem CorePlacement.contains {V : Type*} {G : SimpleGraph V} (c : CorePlacement G)
    (books : ∀ r, RootBook G (c.label (.root r)))
    (fresh : ∀ r i, c.label i ∉ (books r).foot)
    (separate : Pairwise fun r s => Disjoint (books r).foot (books s).foot) : J ⊑ G := by
  let g : CoreSlot ⊕ Rt × BookSlots → V := Sum.elim c.label (fun u => (books u.1).site u.2)
  have mem (r i) : (books r).site i ∈ (books r).foot := ((books r).mem_foot).mpr ⟨i, rfl⟩
  have hg : Function.Injective g := by
    rintro (u|⟨r,i⟩) (v|⟨s,j⟩) he
    · exact congrArg Sum.inl (c.label.injective he)
    · change c.label u = (books s).site j at he
      exact False.elim (fresh s u (he.symm ▸ mem s j))
    · change (books r).site i = c.label v at he
      exact False.elim (fresh r v (he ▸ mem r i))
    · change (books r).site i = (books s).site j at he
      by_cases hrs : r = s
      · subst s
        exact congrArg (fun t => Sum.inr (r, t)) ((books r).site.injective he)
      · exact False.elim (disjoint_left.mp (separate hrs) (mem r i) (he.symm ▸ mem s j))
  let f := g ∘ nameSlot
  have vroot (r) : f (.inr (rootLine r)) = c.label (.root r) := by cases r <;> rfl
  have hub_root (r l) (he : rootLine r = l) : G.Adj (f (.inl (.hub r))) (f (.inr l)) := by
    subst l; rw [vroot]; exact (books r).central.symm
  have near_root (r i l) (he : rootLine r = l) :
      G.Adj (f (.inl (.bookA r i))) (f (.inr l)) := by
    subst l; rw [vroot]; exact ((books r).near_adj i).symm
  have cross (p l) (hi : incJ p l) : G.Adj (f (.inl p)) (f (.inr l)) := by
    cases p with
    | port p a =>
      cases l with
      | old l => obtain ⟨hi', rfl⟩ := hi; exact c.old_inc p l hi'
      | first e => exact c.first_inc e p a hi
      | second e => exact c.second_inc e p a hi
      | bookB _ _ => exact False.elim hi
    | hub r =>
      cases l with
      | old _ | first _ | second _ => exact hub_root r _ hi
      | bookB s j =>
        change r = s at hi
        subst s; exact ((books r).far_adj j).symm
    | bookA r i =>
      cases l with
      | old _ | first _ | second _ => exact near_root r i _ hi
      | bookB s j => obtain ⟨rfl, rfl⟩ := hi; exact (books r).rung i
  refine ⟨⟨⟨f, ?_⟩, hg.comp nameSlot_injective⟩⟩
  rintro (p|l) (p'|l') hi
  · exact False.elim hi
  · exact cross p l' hi
  · exact (cross p' l hi).symm
  · exact False.elim hi

end E713.Ports
