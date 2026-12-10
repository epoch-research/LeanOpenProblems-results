import Submission.HTMaskRooms713
import Submission.HTMaskPools713
import Submission.HTMaskMirror713

/-!
# The two-neighbor capacity test

A realization of the sorted train with a recurrent capacity pattern contains a copy
of the actual `HeavyTag713.graph k`. The column and row tests are exposed separately.
No regularity, density or asymptotic assumption on the host graph is required here.
-/
namespace HTMaskLift713
open HTTrain713 HeavyTag713 SimpleGraph

private def rowBit {A B : Type*} : A ⊕ B → Bool
  | .inl _ => true | .inr _ => false

private def Across {A B : Type*} (S : A → B → Prop) : A ⊕ B → A ⊕ B → Prop
  | .inl i, .inr j | .inr j, .inl i => S i j
  | _, _ => False

private theorem Across.rev {A B : Type*} {S : A → B → Prop} {x y : A ⊕ B} (h : Across S x y) :
    Across S y x := by cases x <;> cases y <;> exact h

section Realize
variable {b h : ℕ} {A B V : Type*} {G : SimpleGraph V} {S : A → B → Prop}
variable (T : MaskCopy (b := b) (h := h) S G)

private def emit (p : Place b h) (x : A ⊕ B) (hp : left p = rowBit x) : V := match x with
  | .inl i => T.lo (⟨p,hp⟩,i)
  | .inr j => T.ro (⟨p,hp⟩,j)

private theorem emit_inj {p q : Place b h} {x y : A ⊕ B} {hp hq}
    (he : emit T p x hp = emit T q y hq) : p = q ∧ x = y := by
  cases x <;> cases y
  · have e := Prod.mk.inj (T.lo_inj he)
    exact ⟨congrArg Subtype.val e.1, congrArg Sum.inl e.2⟩
  · exact (T.disjoint _ _ he).elim
  · exact (T.disjoint _ _ he.symm).elim
  · have e := Prod.mk.inj (T.ro_inj he)
    exact ⟨congrArg Subtype.val e.1, congrArg Sum.inr e.2⟩

private theorem emit_adj {p q : Place b h} {x y : A ⊕ B} {hp hq}
    (hs : Near p q) (he : Across S x y) : G.Adj (emit T p x hp) (emit T q y hq) := by
  cases x <;> cases y
  · exact he.elim
  · exact T.adjacent ⟨p,hp⟩ ⟨q,hq⟩ _ _ (hs.ordered hp hq) he
  · exact (T.adjacent ⟨q,hq⟩ ⟨p,hp⟩ _ _ (hs.symm.ordered hq hp) he).symm
  · exact he.elim
end Realize

section Labels
variable {A B : Type*} {S : A → B → Prop} {a : A} {b b' : B} {u v k : ℕ}
variable (D : Pools S a b b' u v)

private def paint : Palette → ℕ → A ⊕ B
  | .row d, n => .inl (D.row d n)
  | .col, n => .inr (D.col n)

private theorem paint_bit (p : Palette) (n : ℕ) : rowBit (paint D p n) = p.isRow := by
  cases p <;> rfl

private theorem paint_inj {p : Palette} : BelowInj (p.cap u v) (paint D p) := by
  cases p with
  | row d => exact fun _ _ hi hj he => D.row_inj d hi hj (Sum.inl.inj he)
  | col => exact fun _ _ hi hj he => D.col_inj hi hj (Sum.inr.inj he)

private def useLabel (t : Ticket k) := paint D t.room.palette (t.index u v)

private theorem useLabel_bit (t : Ticket k) : left (loc t.room) = rowBit (useLabel D t) :=
  (loc_left _).trans (paint_bit D _ _).symm

private theorem col_zero : D.col 0 = b := D.col_end false

/-- Every label placed over a root sees the default helper type. -/
private theorem from_book (m : Mark) (n : ℕ) :
    Across S (paint D (bookHome m).palette (bookIndex m n)) (paint D (otherPalette m) 0) := by
  rcases m with (p|l) | ⟨(f|f),d⟩
  · change S (D.row false n) (D.col 0)
    rw [col_zero]; exact D.row_adj false n
  · change S (D.row false 0) (D.col n)
    rw [D.row_zero]; exact D.col_adj _
  · change S (D.row d 0) (D.col _)
    rw [D.row_zero]; exact D.col_adj _
  · change S (D.row false n) (D.col 0)
    rw [col_zero]; exact D.row_adj false n

/-- Every label placed over the helper sees the designated root type. -/
private theorem to_helper (m : Mark) (n : ℕ) :
    Across S (paint D (bookHome m).palette (bookIndex m 0)) (paint D (otherPalette m) n) := by
  rcases m with (p|l) | ⟨(f|f),d⟩
  · change S (D.row false 0) (D.col n)
    rw [D.row_zero]; exact D.col_adj _
  · change S (D.row false n) (D.col 0)
    rw [col_zero]; exact D.row_adj false n
  · change S (D.row d n) (D.col (2*0+d.toNat))
    simpa only [Nat.mul_zero,Nat.zero_add,D.col_end] using D.row_adj d n
  · change S (D.row false 0) (D.col n)
    rw [D.row_zero]; exact D.col_adj _

private theorem labels_forward {z z' : Lab k} (h : Forward k z z') :
    Across S (useLabel D (ticket u v z)) (useLabel D (ticket u v z')) := by
  cases h with
  | flag f =>
    change S (D.row false 0) (D.col _)
    rw [D.row_zero]; exact D.col_adj _
  | tc p d | tp p d =>
    cases p <;> change S (D.row false 0) (D.col _) <;> rw [D.row_zero] <;> exact D.col_adj _
  | spine m => exact from_book D m 0
  | xu m i =>
    by_cases hi : i.val < cut k u v m <;> simp [ticket, hi]
    · exact from_book D m 0
    · exact to_helper D m _
  | uv m i =>
    by_cases hi : i.val < cut k u v m <;> simp [ticket, hi]
    · exact (from_book D m _).rev
    · exact (to_helper D m _).rev
  | vy m i =>
    by_cases hi : i.val < cut k u v m <;> simp [ticket, hi]
    · exact from_book D m _
    · exact from_book D m 0

variable {V : Type*} {G : SimpleGraph V} (T : MaskCopy (b := 100) (h := branches k) S G)

private noncomputable def occupant (t : Ticket k) : V :=
  emit T (loc t.room) (useLabel D t) (useLabel_bit D t)

private theorem occupant_inj (c : Capacity k u v) {t t' : Ticket k} (ht : t.OK u v)
    (ht' : t'.OK u v) (he : occupant D T t = occupant D T t') : t = t' := by
  obtain ⟨hp,hl⟩ := emit_inj T he
  have hr := loc_inj hp
  apply slot_inj ht ht' hr
  have hi := ticket_fits c t ht
  have hj := ticket_fits c t' ht'
  change paint D t.room.palette _ = paint D t'.room.palette _ at hl
  rw [hr] at hi hl
  exact paint_inj D hi hj hl

/-- The explicit injective, adjacency-preserving assignment of all physical labels. -/
noncomputable def bookCopy (c : Capacity k u v) : Copy (graph k) G where
  toHom := {
    toFun := fun z => occupant D T (ticket u v z)
    map_rel' := by
      intro z z' he
      have one : ∀ {x y : Lab k}, Forward k x y → G.Adj (occupant D T (ticket u v x))
          (occupant D T (ticket u v y)) := fun h => emit_adj T (near_forward h) (labels_forward D h)
      exact he.elim one (fun h => (one h).symm) }
  injective' := fun _ _ he => ticket_inj (occupant_inj D T c (ticket_ok ..) (ticket_ok ..) he)
end Labels

/-- The capacity test with the distinguished row `a` and two distinguished columns.
Here `rowDeg S a = v` and `colDeg S b = u` in the notation of the counting argument. -/
theorem copy_of_row {A B V : Type*} [Fintype A] [Fintype B] {S : A → B → Prop}
    {G : SimpleGraph V} {k : ℕ} (T : MaskCopy (b := 100) (h := branches k) S G)
    {a : A} {b b' : B} (hb : S a b) (hb' : S a b') (ne : b ≠ b')
    (sorted : rowDeg S a ≤ colDeg S b) (second : colDeg S b ≤ colDeg S b')
    (thick : 8 ≤ rowDeg S a) (enough : 2*(k+2) ≤ 2*colDeg S b + rowDeg S a) :
    Nonempty (Copy (graph k) G) := by
  obtain ⟨D⟩ := pools_exist hb hb' ne (by omega) second
  exact ⟨bookCopy D T ⟨thick,sorted,enough⟩⟩

/-- The opposite orientation in the *same* realization, with two distinguished rows. -/
theorem copy_of_col {A B V : Type*} [Fintype A] [Fintype B] {S : A → B → Prop}
    {G : SimpleGraph V} {k : ℕ} (T : MaskCopy (b := 100) (h := branches k) S G)
    {b : B} {a a' : A} (ha : S a b) (ha' : S a' b) (ne : a ≠ a')
    (sorted : colDeg S b ≤ rowDeg S a) (second : rowDeg S a ≤ rowDeg S a')
    (thick : 8 ≤ colDeg S b) (enough : 2*(k+2) ≤ 2*rowDeg S a + colDeg S b) :
    Nonempty (Copy (graph k) G) :=
  copy_of_row (transpose T) ha ha' ne sorted second thick enough

end HTMaskLift713
