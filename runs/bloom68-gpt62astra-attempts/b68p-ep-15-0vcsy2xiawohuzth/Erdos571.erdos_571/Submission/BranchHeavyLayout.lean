import Submission.BranchInterfaces

/-! # Coordinates for the concentrated-case subdivision

Write the number of jumps as `a+1`, their length as `b+1`, and the tail
length as `w`. `Frame` indexes the vertices reserved *before* realizing
jumps. `Full` adds private interiors for those jumps. The reindexing below
reads each jump forwards and the terminal fan word backwards. -/

noncomputable section
namespace Erdos571.Branch.HeavyAux

variable {P Q E V : Type} {a b w h : ℕ}

abbrev FanNodes (Q E : Type) (w : ℕ) := Option (Q ⊕ E × Fin w)
abbrev Base (P Q E : Type) (w : ℕ) := Option P ⊕ FanNodes Q E w
abbrev Joint (E : Type) (a : ℕ) := E × Fin a
abbrev Frame (P Q E : Type) (a w : ℕ) := Base P Q E w ⊕ Joint E a
abbrev Jump (E : Type) (a : ℕ) := E × Fin (a+1)
abbrev Full (P Q E : Type) (a b w : ℕ) := Frame P Q E a w ⊕ Jump E a × Fin b

abbrev lk (x : Option P) : Frame P Q E a w := .inl (.inl x)
abbrev rk (x : FanNodes Q E w) : Frame P Q E a w := .inl (.inr x)

def fanPt (r : E → Q) (e : E) : Word (FanNodes Q E w) w :=
  Fin.cons (some (.inl (r e))) (fun z => some (.inr (e,z)))

/-- A word specified by its two ends and its private interior. -/
def segment {X : Type} {t : ℕ} (x : X) (f : Fin t → X) (y : X) : Word X (t+1) :=
  Fin.cons x (Fin.snoc f y)

@[simp] lemma segment_zero {X : Type} {t : ℕ} (x : X) (f : Fin t → X) (y : X) :
    segment x f y 0 = x := Fin.cons_zero ..
@[simp] lemma segment_last {X : Type} {t : ℕ} (x : X) (f : Fin t → X) (y : X) :
    segment x f y (Fin.last (t+1)) = y := by simp [segment]
@[simp] lemma segment_inside {X : Type} {t : ℕ} (x : X) (f : Fin t → X) (y : X) (z : Fin t) :
    segment x f y z.castSucc.succ = f z := by simp [segment]

def joints (l : E → P) (r : E → Q) (e : E) : Word (Frame P Q E a w) (a+1) :=
  segment (lk (some (l e))) (fun t => .inr (e,t)) (rk (fanPt r e (Fin.last w)))

def jumpWord (l : E → P) (r : E → Q) (e : E) (t : Fin (a+1)) : Word (Full P Q E a b w) (b+1) :=
  segment (.inl (joints l r e t.castSucc)) (fun z => .inr ((e,t),z)) (.inl (joints l r e t.succ))

/-- Natural-coordinate version of `route`; only times `0,...,h+1` are needed. -/
private def atTime (l : E → P) (r : E → Q) (e : E) (i : ℕ) : BV P Q E h :=
  if i = 0 then .left (l e) else if hi : i-1 < h then .mid e ⟨i-1, hi⟩ else .right (r e)

private lemma atTime_route (l : E → P) (r : E → Q) (e : E) (i : Fin (h+2)) :
    atTime l r e i.val = route (h := h) l r e i := by
  cases i using Fin.cases with
  | zero => simp [atTime, route]
  | succ i =>
    cases i using Fin.lastCases with
    | last => simp [atTime, route]
    | cast z => simp [atTime, route]

/-- Decode the label of a vertex by its time on the concatenated route. No
injectivity of the incidence maps is required. -/
private def decode (l : E → P) (r : E → Q) : Full P Q E a b w → BV P Q E h
  | .inl (.inl (.inl none)) => .a
  | .inl (.inl (.inl (some p))) => .left p
  | .inl (.inl (.inr none)) => .b
  | .inl (.inl (.inr (some (.inl q)))) => .right q
  | .inl (.inl (.inr (some (.inr (e,z))))) => atTime l r e (h-z.val)
  | .inl (.inr (e,t)) => atTime l r e ((t.val+1)*(b+1))
  | .inr ((e,t),z) => atTime l r e (t.val*(b+1)+z.val+1)

private lemma decode_tail (l : E → P) (r : E → Q) (e : E) (i : Fin (w+1)) :
    decode (a := a) (b := b) l r (.inl (rk (fanPt r e i))) = atTime (h := h) l r e (h+1-i.val) := by
  cases i using Fin.cases with
  | zero => simp [fanPt, decode, atTime]
  | succ z => simp [fanPt, decode]

private lemma decode_joint (l : E → P) (r : E → Q) (len : (a+1)*(b+1)+w = h+1)
    (e : E) (t : Fin (a+2)) :
    decode (b := b) l r (.inl (joints (w := w) l r e t)) = atTime (h := h) l r e (t.val*(b+1)) := by
  cases t using Fin.cases with
  | zero => simp [joints, decode, atTime]
  | succ t =>
    cases t using Fin.lastCases with
    | last =>
      change decode l r (.inl (joints l r e (Fin.last (a+1)))) = _
      rw [joints, segment_last, decode_tail]
      congr 1
      simp only [Fin.val_last, Fin.val_succ]; omega
    | cast t => simp [joints, decode]

private lemma decode_jump (l : E → P) (r : E → Q) (len : (a+1)*(b+1)+w = h+1)
    (e : E) (t : Fin (a+1)) (z : Fin (b+2)) :
    decode l r (jumpWord (w := w) l r e t z) = atTime (h := h) l r e (t.val*(b+1)+z.val) := by
  cases z using Fin.cases with
  | zero => simp [jumpWord, decode_joint l r len]
  | succ z =>
    cases z using Fin.lastCases with
    | last =>
      change decode l r (jumpWord l r e t (Fin.last (b+1))) = _
      rw [jumpWord, segment_last, decode_joint l r len]
      simp [Nat.succ_mul]
    | cast z => simp [jumpWord, decode, Nat.add_assoc]

/-- Each step is either a step of a jump or a backwards step of a tail. -/
private lemma split_step (len : (a+1)*(b+1)+w = h+1) (i : Fin (h+1)) :
    (∃ t : Fin (a+1), ∃ z : Fin (b+1), i.val = t.val*(b+1)+z.val) ∨
    (∃ z : Fin w, i.val + z.val = h) := by
  by_cases hi : i.val < (a+1)*(b+1)
  · exact Or.inl ⟨⟨i.val/(b+1), (Nat.div_lt_iff_lt_mul (by omega)).2 hi⟩,
      ⟨i.val%(b+1), Nat.mod_lt _ (by omega)⟩, (Nat.div_add_mod' ..).symm⟩
  · have := i.isLt
    exact Or.inr ⟨⟨h-i.val, by omega⟩, by dsimp; omega⟩

private lemma onto (l : E → P) (r : E → Q) (len : (a+1)*(b+1)+w = h+1) :
    Function.Surjective (decode (a := a) (b := b) (w := w) (h := h) l r) := by
  intro x
  cases x with
  | a => exact ⟨.inl (lk none), rfl⟩
  | b => exact ⟨.inl (rk none), rfl⟩
  | left p => exact ⟨.inl (lk (some p)), rfl⟩
  | right q => exact ⟨.inl (rk (some (.inl q))), rfl⟩
  | mid e i =>
    have hm : atTime l r e i.succ.val = BV.mid e i := by simp [atTime]
    rcases split_step len i.succ with ⟨t,z,ht⟩ | ⟨z,hz⟩
    · refine ⟨jumpWord l r e t z.castSucc, ?_⟩
      rw [decode_jump l r len, Fin.val_castSucc, ← ht, hm]
    · refine ⟨.inl (rk (fanPt r e z.succ)), ?_⟩
      rw [decode_tail, show h+1-z.succ.val = i.succ.val by simp only [Fin.val_succ] at *; omega, hm]

private def bvEquiv : BV P Q E h ≃ Base P Q E h where
  toFun
    | .a => .inl none
    | .b => .inr none
    | .left p => .inl (some p)
    | .right q => .inr (some (.inl q))
    | .mid e i => .inr (some (.inr (e,i)))
  invFun
    | .inl none => .a
    | .inr none => .b
    | .inl (some p) => .left p
    | .inr (some (.inl q)) => .right q
    | .inr (some (.inr (e,i))) => .mid e i
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (_ | p) | (_ | q | ⟨e,i⟩) <;> rfl

variable [Fintype P] [Fintype Q] [Fintype E]

private theorem card_full (len : (a+1)*(b+1)+w = h+1) :
    Fintype.card (Full P Q E a b w) = Fintype.card (BV P Q E h) := by
  have hl : h = a*b+b+a+w := by nlinarith only [len]
  rw [Fintype.card_congr bvEquiv, hl]
  simp [Full, Frame, Base, Jump, Joint, FanNodes]; ring

/-- Assemble the layout. The inverse of `decode` is single-valued even for
zero residue: in that case a terminal is the shared right branch itself. -/
theorem anchoredOfFull {G : SimpleGraph V} (l : E → P) (r : E → Q)
    (len : (a+1)*(b+1)+w = h+1) (F : Full P Q E a b w ↪ V)
    (hL : ∀ p, G.Adj (F (.inl (lk none))) (F (.inl (lk (some p)))))
    (hR : ∀ q, G.Adj (F (.inl (rk none))) (F (.inl (rk (some (.inl q))))))
    (ht : ∀ e (z : Fin w), G.Adj (F (.inl (rk (fanPt r e z.castSucc))))
      (F (.inl (rk (fanPt r e z.succ)))))
    (hj : ∀ e t (z : Fin (b+1)), G.Adj (F (jumpWord l r e t z.castSucc))
      (F (jumpWord l r e t z.succ))) : Anchored G l r h := by
  let d := Equiv.ofBijective (decode l r) ((Fintype.bijective_iff_surjective_and_card _).2
    ⟨onto l r len, card_full len⟩)
  let f := d.symm.toEmbedding.trans F
  have hf (x : Full P Q E a b w) : f (decode l r x) = F x := by
    change F (d.symm (d x)) = F x
    rw [d.symm_apply_apply]
  refine ⟨f, ?_, ?_, ?_⟩
  · intro p
    simpa only [← hf, lk, decode] using hL p
  · intro q
    simpa only [← hf, rk, decode] using hR q
  · intro e i
    rw [← atTime_route, ← atTime_route]
    rcases split_step len i with ⟨t,z,he⟩ | ⟨z,he⟩
    · have H := hj e t z
      rw [← hf, ← hf, decode_jump l r len, decode_jump l r len] at H
      simpa only [Fin.val_castSucc, Fin.val_succ, he, Nat.add_assoc] using H
    · have H := (ht e z).symm
      rw [← hf, ← hf, decode_tail, decode_tail] at H
      simpa only [Fin.val_succ, Fin.val_castSucc, show h+1-(z.val+1) = i.val by omega,
        show h+1-z.val = i.val+1 by omega] using H

end Erdos571.Branch.HeavyAux
