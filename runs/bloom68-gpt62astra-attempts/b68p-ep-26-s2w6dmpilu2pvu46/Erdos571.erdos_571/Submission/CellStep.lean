import Submission.Interfaces

/-! The pruned subdivision step. Each old edge gets its own chain, and only
old private vertices are joined to hooks. -/

namespace E571
open Function
noncomputable section

private abbrev Hook (F : Cell) := {b : Bool // ∃ u : F.U, F.col (.inr u) = b}
private abbrev Root (F : Cell) := F.R ⊕ Hook F
private abbrev Priv (F : Cell) (k : ℕ) := F.U ⊕ (F.E × Fin k)
private abbrev Vertex (F : Cell) (k : ℕ) := Root F ⊕ Priv F k
private abbrev Edge (F : Cell) (k : ℕ) := (F.E × Fin (k+1)) ⊕ F.U

private def old (F : Cell) (k : ℕ) : F.R ⊕ F.U → Vertex F k
  | .inl r => .inl (.inl r)
  | .inr u => .inr (.inl u)

private theorem old_inj (F : Cell) (k : ℕ) : Injective (old F k) := by
  rintro (a|u) (b|v) h <;> simp_all [old]

private def innerV (F : Cell) (k : ℕ) (e : F.E) (j : Fin k) : Vertex F k :=
  .inr (.inr (e,j))

private def hookOf (F : Cell) (u : F.U) : Hook F := ⟨F.col (.inr u), u, rfl⟩

/-- Position on a chain, indexed from the old left endpoint. -/
private def pos (F : Cell) (k : ℕ) (e : F.E) (j : Fin (k+2)) : Vertex F k :=
  if h : j.val = 0 then old F k (F.l e) else if h' : j.val = k+1 then old F k (F.r e)
  else innerV F k e ⟨j.val-1, by have := j.isLt; omega⟩

@[simp] private theorem pos_zero (F : Cell) (k : ℕ) (e : F.E) :
    pos F k e 0 = old F k (F.l e) := by simp [pos]

@[simp] private theorem pos_last (F : Cell) (k : ℕ) (e : F.E) :
    pos F k e (Fin.last (k+1)) = old F k (F.r e) := by simp [pos]

@[simp] private theorem pos_inner (F : Cell) (k : ℕ) (e : F.E) (j : Fin k) :
    pos F k e j.castSucc.succ = innerV F k e j := by
  simp [pos, Nat.ne_of_lt j.isLt]

private def raw (F : Cell) (k : ℕ) : Edge F k → Vertex F k × Vertex F k
  | .inl (e,i) => (pos F k e i.castSucc, pos F k e i.succ)
  | .inr u => (old F k (.inr u), .inl (.inr (hookOf F u)))

/-- The height makes every raw edge increasing, even when its color orientation is reversed. -/
private def oldHeight (k : ℕ) (b : Bool) : ℕ := if b then k+1 else 0

private def height (F : Cell) (k : ℕ) : Vertex F k → ℕ
  | .inl (.inl r) => oldHeight k (F.col (.inl r))
  | .inl (.inr _) => k+2
  | .inr (.inl u) => oldHeight k (F.col (.inr u))
  | .inr (.inr (_,j)) => j.val+1

@[simp] private theorem height_old (F : Cell) (k : ℕ) (a : F.R ⊕ F.U) :
    height F k (old F k a) = oldHeight k (F.col a) := by cases a <;> rfl

@[simp] private theorem height_pos (F : Cell) (k : ℕ) (e : F.E) (x : Fin (k+2)) :
    height F k (pos F k e x) = x.val := by
  refine Fin.cases ?_ (fun j => Fin.lastCases ?_ (fun i => ?_) j) x
  · simp [oldHeight, F.cl]
  · simp [oldHeight, F.cr]
  · simp [innerV, height]

private theorem raw_increases (F : Cell) (k : ℕ) (a : Edge F k) :
    height F k (raw F k a).1 < height F k (raw F k a).2 := by
  rcases a with ⟨e,i⟩|u
  · simp [raw]
  · change oldHeight k (F.col (.inr u)) < k+2
    unfold oldHeight
    split <;> omega

/-- The phase at distance `n` from the left (whose color is false). -/
private def phase : ℕ → Bool
  | 0 => false
  | n+1 => !(phase n)

private def color (F : Cell) (k : ℕ) : Vertex F k → Bool
  | .inl (.inl r) => phase (oldHeight k (F.col (.inl r)))
  | .inl (.inr h) => !(phase (oldHeight k h.val))
  | .inr (.inl u) => phase (oldHeight k (F.col (.inr u)))
  | .inr (.inr (_,j)) => phase (j.val+1)

@[simp] private theorem color_old (F : Cell) (k : ℕ) (a : F.R ⊕ F.U) :
    color F k (old F k a) = phase (oldHeight k (F.col a)) := by cases a <;> rfl

@[simp] private theorem color_pos (F : Cell) (k : ℕ) (e : F.E) (x : Fin (k+2)) :
    color F k (pos F k e x) = phase x.val := by
  refine Fin.cases ?_ (fun j => Fin.lastCases ?_ (fun i => ?_) j) x
  · simp [oldHeight, F.cl]
  · simp [oldHeight, F.cr]
  · simp [innerV, color]

private theorem raw_opposite (F : Cell) (k : ℕ) (a : Edge F k) :
    color F k (raw F k a).2 = !(color F k (raw F k a).1) := by
  rcases a with ⟨e,i⟩|u
  · simp only [raw, color_pos]; rfl
  · rfl

/-- Unless the entire segment is the old edge (length one), at least one of its
ends is an interior vertex which identifies the old edge. -/
private theorem segment_kinds (F : Cell) (k : ℕ) (i : Fin (k+1)) :
    ((∀ e, pos F k e i.castSucc = old F k (F.l e)) ∧
     (∀ e, pos F k e i.succ = old F k (F.r e))) ∨
    (∃ j : Fin k, ∀ e, pos F k e i.castSucc = innerV F k e j) ∨
    (∃ j : Fin k, ∀ e, pos F k e i.succ = innerV F k e j) := by
  cases i using Fin.cases with
  | zero =>
    cases k with
    | zero => exact Or.inl ⟨pos_zero F 0, pos_last F 0⟩
    | succ k => exact Or.inr (.inr ⟨0, fun e => pos_inner F _ e 0⟩)
  | succ j => exact Or.inr (.inl ⟨j, fun e => pos_inner F k e j⟩)

private theorem raw_private (F : Cell) (k : ℕ) (a : Edge F k) :
    (∃ u, (raw F k a).1 = .inr u) ∨ (∃ u, (raw F k a).2 = .inr u) := by
  rcases a with ⟨e,i⟩|u
  · rcases segment_kinds F k i with ⟨hl,hr⟩ | ⟨j,h⟩ | ⟨j,h⟩
    · rcases F.privateEnd e with ⟨u,hu⟩ | ⟨u,hu⟩
      · exact .inl ⟨.inl u, by simp [raw, hl, hu, old]⟩
      · exact .inr ⟨.inl u, by simp [raw, hr, hu, old]⟩
    · exact .inl ⟨.inr (e,j), h e⟩
    · exact .inr ⟨.inr (e,j), h e⟩
  · exact .inl ⟨.inl u, rfl⟩

private theorem segment_inj (F : Cell) (k : ℕ) {e f : F.E} {i j : Fin (k+1)}
    (ha : pos F k e i.castSucc = pos F k f j.castSucc)
    (hb : pos F k e i.succ = pos F k f j.succ) : (e,i) = (f,j) := by
  have hij : i = j := Fin.ext <| by simpa using congrArg (height F k) ha
  subst j
  suffices h : e = f by rw [h]
  rcases segment_kinds F k i with ⟨hl,hr⟩ | ⟨j,h⟩ | ⟨j,h⟩
  · exact F.inj (Prod.ext (old_inj F k (by simpa only [hl] using ha))
      (old_inj F k (by simpa only [hr] using hb)))
  · simpa [h, innerV] using ha
  · simpa [h, innerV] using hb

private theorem raw_inj (F : Cell) (k : ℕ) : Injective (raw F k) := by
  have disjoint (e : F.E) (i : Fin (k+1)) (u : F.U) :
      raw F k (.inl (e,i)) ≠ raw F k (.inr u) := by
    intro h
    have h' := congrArg (fun p => height F k p.2) h
    change height F k (pos F k e i.succ) = k+2 at h'
    rw [height_pos, Fin.val_succ] at h'
    have := i.isLt
    omega
  rintro (⟨e,i⟩|u) (⟨f,j⟩|v) h
  · exact congrArg Sum.inl (segment_inj F k (congrArg Prod.fst h) (congrArg Prod.snd h))
  · exact (disjoint _ _ _ h).elim
  · exact (disjoint _ _ _ h.symm).elim
  · exact congrArg Sum.inr (by simpa [raw, old] using congrArg Prod.fst h)

private def orient {α : Type} (c : α → Bool) (p : α × α) : α × α :=
  if c p.1 then p.swap else p

private theorem orient_colors {α : Type} (c : α → Bool) (p : α × α)
    (h : c p.2 = !(c p.1)) : c (orient c p).1 = false ∧ c (orient c p).2 = true := by
  cases hc : c p.1 <;> simp [orient, hc, h]

private theorem orient_cancel {α : Type} (c : α → Bool) (level : α → ℕ) (p : α × α)
    (hp : level p.1 < level p.2) :
    (if level (orient c p).1 < level (orient c p).2 then orient c p else (orient c p).swap) = p := by
  cases h : c p.1 <;> simp [orient, h, hp, Nat.not_lt_of_ge hp.le]

private def stepped (F : Cell) (k : ℕ) : Cell := by
  classical
  exact {
    R := Root F
    U := Priv F k
    E := Edge F k
    col := color F k
    l := fun a => (orient (color F k) (raw F k a)).1
    r := fun a => (orient (color F k) (raw F k a)).2
    cl := fun a => (orient_colors _ _ (raw_opposite F k a)).1
    cr := fun a => (orient_colors _ _ (raw_opposite F k a)).2
    inj := by
      intro a b h
      change orient (color F k) (raw F k a) = orient (color F k) (raw F k b) at h
      apply raw_inj F k
      rw [← orient_cancel (color F k) _ _ (raw_increases F k a), h,
        orient_cancel _ _ _ (raw_increases F k b)]
    privateEnd := by
      intro a
      have h := raw_private F k a
      unfold orient
      split
      · exact h.symm
      · exact h }

private abbrev PowerV (F : Cell) (k t : ℕ) := Root F ⊕ (Fin t × Priv F k)

/-- Symmetric relations can be tested in the raw chain/hook order. -/
private theorem lifted_edge_iff (F : Cell) (k : ℕ) {t : ℕ} (Q : PowerV F k t → PowerV F k t → Prop)
    (hs : ∀ ⦃x y⦄, Q x y → Q y x) (s : Fin t) (a : Edge F k) :
    Q (((stepped F k).pow t).l (s,a)) (((stepped F k).pow t).r (s,a)) ↔
    Q ((stepped F k).lift s (raw F k a).1) ((stepped F k).lift s (raw F k a).2) := by
  let p := raw F k a
  let g := (stepped F k).lift s
  change Q (g (orient (color F k) p).1) (g (orient (color F k) p).2) ↔ Q (g p.1) (g p.2)
  cases h : color F k p.1 with
  | false => simp [orient, h]
  | true => simpa [orient, h] using (show Q (g p.2) (g p.1) ↔ Q (g p.1) (g p.2) from ⟨fun h => hs h, fun h => hs h⟩)

private def oldPower (F : Cell) (k t : ℕ) : (F.pow t).V → PowerV F k t
  | .inl r => .inl (.inl r)
  | .inr (s,u) => .inr (s,.inl u)

@[simp] private theorem lift_old (F : Cell) (k : ℕ) {t : ℕ} (s : Fin t) (a : F.R ⊕ F.U) :
    (stepped F k).lift s (old F k a) = oldPower F k t (F.lift s a) := by cases a <;> rfl

/-- Twisting by the given coloring converts proper colorings into assignments
which agree across every edge, and converts a global swap into a constant. -/
private theorem rigid_iff_constants (P : Pattern) : P.Rigid ↔
    ∀ d : P.V → Bool, (∀ e, d (P.l e) = d (P.r e)) → ∃ b, ∀ v, d v = b := by
  constructor
  · intro hr d hd
    let c := fun v => d v ^^ P.col v
    have hc : ∀ e, c (P.l e) ≠ c (P.r e) := by
      intro e
      dsimp only [c]
      rw [hd e, P.cl, P.cr, Bool.xor_false, Bool.xor_true]
      exact (Bool.not_ne_self _).symm
    rcases hr c hc with he | he
    · refine ⟨false, fun v => (Bool.xor_left_inj (z := P.col v)).mp ?_⟩
      rw [Bool.false_xor]
      exact congrFun he v
    · refine ⟨true, fun v => (Bool.xor_left_inj (z := P.col v)).mp ?_⟩
      rw [Bool.true_xor]
      exact congrFun he v
  · intro h c hc
    let d := fun v => c v ^^ P.col v
    have hd : ∀ e, d (P.l e) = d (P.r e) := by
      intro e
      simpa only [d, P.cl, P.cr, Bool.xor_false, Bool.xor_true] using Bool.eq_not_of_ne (hc e)
    obtain ⟨b,hb⟩ := h d hd
    cases b with
    | false =>
      left; funext v
      apply (Bool.xor_left_inj (z := P.col v)).mp
      rw [Bool.xor_self]
      exact hb v
    | true =>
      right; funext v
      apply (Bool.xor_left_inj (z := P.col v)).mp
      rw [Bool.not_xor_self]
      exact hb v

private theorem stepped_rigid (F : Cell) (k t : ℕ) (ht : 0 < t) (hr : (F.pow t).Rigid) :
    ((stepped F k).pow t).Rigid := by
  let C := stepped F k
  apply (rigid_iff_constants _).mpr
  intro d hd
  have same (s : Fin t) (a : Edge F k) : d (C.lift s (raw F k a).1) = d (C.lift s (raw F k a).2) :=
    (lifted_edge_iff F k (fun x y => d x = d y) (fun ⦃_ _⦄ h => h.symm) s a).mp (hd (s,a))
  -- Agreement propagates to both old ends, independently of the length parity.
  have chain (s : Fin t) (e : F.E) (j : Fin (k+2)) :
      d (C.lift s (pos F k e j)) = d (C.lift s (pos F k e 0)) := by
    induction j using Fin.induction with
    | zero => rfl
    | succ i ih => exact (same s (.inl (e,i))).symm.trans ih
  obtain ⟨b,hb⟩ := (rigid_iff_constants _).mp hr (fun v => d (oldPower F k t v)) (by
    rintro ⟨s,e⟩
    change d (oldPower F k t (F.lift s (F.l e))) = d (oldPower F k t (F.lift s (F.r e)))
    simpa only [C, pos_last, pos_zero, lift_old] using (chain s e (Fin.last (k+1))).symm)
  refine ⟨b, ?_⟩
  rintro ((r|h) | ⟨s,(u|⟨e,j⟩)⟩)
  · exact hb (.inl r)
  · obtain ⟨u,hu⟩ := h.property
    let s : Fin t := ⟨0,ht⟩
    have eh : hookOf F u = h := Subtype.ext hu
    have he := same s (.inr u)
    change d (.inr (s, .inl u)) = d (.inl (.inr (hookOf F u))) at he
    rw [eh] at he
    exact he.symm.trans (hb (.inr (s,u)))
  · exact hb (.inr (s,u))
  · have he : d (C.lift s (innerV F k e j)) = d (oldPower F k t (F.lift s (F.l e))) := by
      simpa only [C, pos_inner, pos_zero, lift_old] using chain s e j.castSucc.succ
    exact he.trans (hb _)

/-- In the cable of the old power, a chain interior is indexed by its whole
old power edge `(s,e)`, whereas a hook is shared by all sheets. -/
private def layout (F : Cell) (k t : ℕ) : PowerV F k t → CV (F.pow t) k
  | .inl (.inl r) => .inr (.inl (.inl r))
  | .inl (.inr h) => .inl h.val
  | .inr (s,.inl u) => .inr (.inl (.inr (s,u)))
  | .inr (s,.inr (e,j)) => .inr (.inr ((s,e),j))

private theorem layout_inj (F : Cell) (k t : ℕ) : Injective (layout F k t) := by
  rintro ((r|b) | ⟨s,(u|⟨e,j⟩)⟩) ((r'|b') | ⟨s',(u'|⟨e',j'⟩)⟩) <;>
    simp [layout, Cell.pow, Subtype.ext_iff, and_assoc]

@[simp] private theorem layout_oldPower (F : Cell) (k t : ℕ) (a : (F.pow t).V) :
    layout F k t (oldPower F k t a) = .inr (.inl a) := by rcases a with r|⟨s,u⟩ <;> rfl

private theorem layout_pos (F : Cell) (k : ℕ) {t : ℕ} (s : Fin t) (e : F.E) (j : Fin (k+2)) :
    layout F k t ((stepped F k).lift s (pos F k e j)) = cpos (F.pow t) k (s,e) j := by
  unfold pos cpos
  split_ifs
  · rw [lift_old]
    exact layout_oldPower F k t (F.lift s (F.l e))
  · rw [lift_old]
    exact layout_oldPower F k t (F.lift s (F.r e))
  · rfl

private theorem stepped_into (F : Cell) (k t : ℕ) {V : Type} (G : SimpleGraph V)
    (hc : Cabled (F.pow t) k G) : ((stepped F k).pow t).Into G := by
  obtain ⟨f,hh,hp⟩ := hc
  let g := (⟨layout F k t, layout_inj F k t⟩ : PowerV F k t ↪ CV (F.pow t) k).trans f
  refine ⟨g, ?_⟩
  rintro ⟨s,a⟩
  apply (lifted_edge_iff F k (fun x y => G.Adj (g x) (g y)) (fun ⦃_ _⦄ h => h.symm) s a).mpr
  rcases a with ⟨e,i⟩|u
  · change G.Adj (f (layout F k t ((stepped F k).lift s (pos F k e i.castSucc))))
      (f (layout F k t ((stepped F k).lift s (pos F k e i.succ))))
    rw [layout_pos, layout_pos]
    exact hp (s,e) i
  · exact (hh (.inr (s,u))).symm

/-- Subdivide with length `k+1` and add just the nonvacuous private hooks. -/
theorem cellStep : E571.CellStepStatement := by
  intro F k _ _ hr
  refine ⟨stepped F k, ?_, ?_, ?_, ?_⟩
  · change Fintype.card (F.U ⊕ (F.E × Fin k)) = _
    simp [Nat.mul_comm]
  · change Fintype.card ((F.E × Fin (k+1)) ⊕ F.U) = _
    simp [Nat.mul_comm]
  · exact fun t ht => stepped_rigid F k t ht (hr t ht)
  · intro t _ V G
    exact stepped_into F k t G

end
end E571
