import Submission.TransformRooted

/-! # From a two-apex model to a colored copy of the clean expanded power -/

namespace E571

namespace Rooted.Expansion

variable (F : Rooted) (l t : ℕ)

/-- Reindex a clean expanded power in the slots of the model of the old power.
In particular, an interior in petal `j` on edge `e` uses edge `(j,e)` of the model. -/
def powerSlot : ((F.expand l).power t).V → Slots (F.power t) l
  | .inl (.inl s) => apex (F.power t) l s
  | .inl (.inr v) => branch (F.power t) l (.inl v)
  | .inr (j, .inl u) => branch (F.power t) l (.inr (j,u))
  | .inr (j, .inr (e,i)) => middle (F.power t) l (j,e) i

/-- Because we keep both apex roots (even if isolated), no slot is left over. -/
def powerSlotEquiv : ((F.expand l).power t).V ≃ Slots (F.power t) l where
  toFun := powerSlot F l t
  invFun
    | .inl s => .inl (.inl s)
    | .inr (.inl (.inl v)) => .inl (.inr v)
    | .inr (.inl (.inr (j,u))) => .inr (j, .inl u)
    | .inr (.inr ((j,e),i)) => .inr (j, .inr (e,i))
  left_inv := by rintro ((s|v) | ⟨j, u|⟨e,i⟩⟩) <;> rfl
  right_inv := by rintro (s | ((v|⟨j,u⟩) | ⟨⟨j,e⟩,i⟩)) <;> rfl

@[simp] theorem powerSlot_oldV (j : Fin t) (v : F.Root ⊕ F.Inn) :
    powerSlot F l t (liftV j (oldV F l v)) = branch (F.power t) l (liftV j v) := by
  cases v <;> rfl

@[simp] theorem powerSlot_midV (j : Fin t) (e : F.E) (i : Fin l) :
    powerSlot F l t (liftV j (midV F l e i)) = middle (F.power t) l (j,e) i := rfl

@[simp] theorem modelPos_zero (S : Shape) (e : S.E) :
    pos S l e 0 = branch S l (S.left e) := rfl

@[simp] theorem modelPos_last (S : Shape) (e : S.E) :
    pos S l e (Fin.last (l+1)) = branch S l (S.right e) := by
  rw [← Fin.succ_last]; simp only [pos, Fin.cases_succ, Fin.lastCases_last]

@[simp] theorem modelPos_inside (S : Shape) (e : S.E) (i : Fin l) :
    pos S l e i.castSucc.succ = middle S l e i := by simp [pos]

@[simp] theorem powerSlot_pathPos (j : Fin t) (e : F.E) (r : Fin (l+2)) :
    powerSlot F l t (liftV j (pathPos F l e r)) = pos (F.power t) l (j,e) r := by
  rcases position_cases l r with rfl | rfl | ⟨i,rfl⟩ <;> simp [Rooted.power]

/-- Reference coloring on model slots: start at `false` on every old left
branch, alternate along the paths, and take opposite colors on the apices. -/
def slotSide (S : Shape) : Slots S l → Bool
  | .inl s => !(branchSide l s)
  | .inr (.inl v) => branchSide l (S.side v)
  | .inr (.inr (_,i)) => (i.val+1).bodd

@[simp] theorem slotSide_powerSlot (w : ((F.expand l).power t).V) :
    slotSide l (F.power t) (powerSlot F l t w) = ((F.expand l).power t).side w := by
  rcases w with ((s|v) | ⟨j, u|⟨e,i⟩⟩) <;> rfl

/-- One full path relates the two apex colors. This fixes the orientation for
*all* slots, without needing the old shape to be connected or to lack isolates. -/
theorem model_orientation (S : Shape) {V : Type} {G : SimpleGraph V} {c : V → Bool}
    (hc : Proper G c) (e₀ : S.E) (f : Slots S l ↪ V)
    (ha : ∀ v, G.Adj (f (apex S l (S.side v))) (f (branch S l v)))
    (hp : ∀ (e : S.E) (r : Fin (l+1)), G.Adj (f (pos S l e r.castSucc)) (f (pos S l e r.succ))) :
    ∃ b : Bool, ∀ w, c (f w) = (slotSide l S w).xor b := by
  let A (s : Bool) := c (f (apex S l s))
  let b := !(A false)
  have hbr (v : S.V) : c (f (branch S l v)) = !(A (S.side v)) :=
    Bool.eq_not_of_ne (hc (ha v)).symm
  have hpath (e : S.E) (r : Fin (l+2)) : c (f (pos S l e r)) = r.val.bodd.xor b := by
    induction r using Fin.induction with
    | zero => simp [hbr, S.left_side, b]
    | succ i ih =>
      rw [Bool.eq_not_of_ne (hc (hp e i)).symm, ih]
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.bodd_succ, Bool.not_xor]
  have hs (s : Bool) : (!(A s)) = (branchSide l s).xor b := by
    cases s with
    | false => simp [branchSide, b]
    | true => simpa [hbr, S.right_side, branchSide] using hpath e₀ (Fin.last (l+1))
  refine ⟨b, ?_⟩
  rintro (s | (v | ⟨e,i⟩))
  · change A s = (!(branchSide l s)).xor b
    rw [Bool.not_xor, ← hs, Bool.not_not]
  · exact (hbr v).trans (hs (S.side v))
  · change c (f (middle S l e i)) = (i.val+1).bodd.xor b
    simpa only [modelPos_inside, Fin.val_succ, Fin.val_castSucc] using hpath e i.castSucc.succ

/-- Each incidence in the expanded power is an adjacency required by the
model. Path edges use consecutive positions; an apex edge uses an old nonroot. -/
theorem model_edges {V : Type} {G : SimpleGraph V} (f : Slots (F.power t) l ↪ V)
    (ha : ∀ v, G.Adj (f (apex (F.power t) l ((F.power t).side v))) (f (branch (F.power t) l v)))
    (hp : ∀ (e : (F.power t).E) (r : Fin (l+1)),
      G.Adj (f (pos (F.power t) l e r.castSucc)) (f (pos (F.power t) l e r.succ)))
    (i : ((F.expand l).power t).E) :
    G.Adj (f (powerSlot F l t (((F.expand l).power t).left i)))
          (f (powerSlot F l t (((F.expand l).power t).right i))) := by
  rcases i with ⟨j,a⟩
  have h : G.Adj (f (powerSlot F l t (liftV j (start F l a))))
                 (f (powerSlot F l t (liftV j (finish F l a)))) := by
    rcases a with u | ⟨e,r⟩
    · exact (ha (.inr (j,u))).symm
    · simpa only [start, finish, powerSlot_pathPos] using hp (j,e) r
  change G.Adj (f (powerSlot F l t (liftV j (ends F l a).1)))
               (f (powerSlot F l t (liftV j (ends F l a).2)))
  cases hs : side F l (start F l a)
  · simpa only [ends, hs, Bool.false_eq_true, if_false] using h
  · simpa only [ends, hs, if_true] using h.symm

end Rooted.Expansion

open Rooted.Expansion

/-- A model of the subdivided old power with its two apices contains a clean
expanded power with one global choice of orientation in any properly colored host. -/
theorem fits_expand_of_model (F : Rooted) {l t : ℕ} {V : Type} {G : SimpleGraph V} {c : V → Bool}
    (hc : Proper G c) (hE : Nonempty F.E) (ht : 0 < t) :
    Model (F.power t) l G → Fits ((F.expand l).power t) G c := by
  rintro ⟨f,ha,hp⟩
  obtain ⟨e⟩ := hE
  obtain ⟨b,hb⟩ := model_orientation l (F.power t) hc (⟨0,ht⟩,e) f ha hp
  refine ⟨(powerSlotEquiv F l t).toEmbedding.trans f, b, ?_, model_edges F l t f ha hp⟩
  intro w
  change c (f (powerSlot F l t w)) = _
  simpa only [slotSide_powerSlot] using hb (powerSlot F l t w)

end E571
