import Submission.Upper.RankedTree

/-!
# Complete finite branching trees

`Node D h` is the complete `D`-ary rooted tree of height `h`. It has
`1 + D + ... + D^h` vertices and leaves indexed by `Fin h → Fin D`.
The generic greedy theorem therefore gives the actual complete-tree copy
needed in the rich-tree argument.
-/

namespace Erdos571.Upper.CompleteTree

open Finset Function SimpleGraph

/-- The root, together with `D` child copies of the height-`h` tree. -/
def Node (D : ℕ) : ℕ → Type
  | 0 => Unit
  | h + 1 => Option (Fin D × Node D h)

instance nodeFintype (D : ℕ) : (h : ℕ) → Fintype (Node D h)
  | 0 => inferInstanceAs (Fintype Unit)
  | h + 1 => by
    letI := nodeFintype D h
    exact inferInstanceAs (Fintype (Option (Fin D × Node D h)))

/-- The distinguished root. -/
def root (D : ℕ) : (h : ℕ) → Node D h
  | 0 => ()
  | _ + 1 => none

/-- Number of vertices. -/
def size (D : ℕ) : ℕ → ℕ
  | 0 => 1
  | h + 1 => 1 + D * size D h

@[simp] theorem card_node (D h : ℕ) : Fintype.card (Node D h) = size D h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    change Fintype.card (Option (Fin D × Node D h)) = _
    simp [size, ih, add_comm]

theorem size_pos (D h : ℕ) : 0 < size D h := by cases h <;> simp [size]

/-- The usual geometric-sum expression for the greedy avoidance budget. -/
theorem size_eq_sum (D h : ℕ) : size D h = ∑ i ∈ range (h + 1), D ^ i := by
  induction h with
  | zero => simp [size]
  | succ h ih =>
    rw [size, ih]
    conv_rhs => rw [sum_range_succ']
    simp only [pow_zero, mul_sum, pow_succ']
    omega

/-- Distance from the root in the tree. -/
def depth (D : ℕ) : (h : ℕ) → Node D h → ℕ
  | 0, _ => 0
  | _ + 1, none => 0
  | h + 1, some (_, t) => depth D h t + 1

@[simp] theorem depth_root (D h : ℕ) : depth D h (root D h) = 0 := by
  cases h <;> rfl

theorem depth_zero_iff (D h : ℕ) (t : Node D h) : depth D h t = 0 ↔ t = root D h := by
  cases h with
  | zero =>
    constructor
    · intro _; cases t; rfl
    · intro _; rfl
  | succ h =>
    cases t with
    | none => exact iff_of_true rfl rfl
    | some p => simp [depth, root]

theorem depth_le (D h : ℕ) (t : Node D h) : depth D h t ≤ h := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    cases t with
    | none => exact Nat.zero_le _
    | some p => exact Nat.succ_le_succ (ih p.2)

/-- Remove the last edge towards the root. -/
noncomputable def parent (D : ℕ) : (h : ℕ) → Node D h → Node D h
  | 0, _ => ()
  | _ + 1, none => none
  | h + 1, some (d, t) => by
    classical
    exact if t = root D h then none else some (d, parent D h t)

@[simp] theorem parent_root (D h : ℕ) : parent D h (root D h) = root D h := by
  cases h <;> rfl

theorem depth_parent (D h : ℕ) (t : Node D h) (ht : t ≠ root D h) :
    depth D h (parent D h t) + 1 = depth D h t := by
  induction h with
  | zero => cases t; exact (ht rfl).elim
  | succ h ih =>
    cases t with
    | none => exact (ht rfl).elim
    | some p =>
      rcases p with ⟨d, t⟩
      by_cases ht' : t = root D h
      · simp [parent, ht', depth]
      · simp [parent, ht', depth, ih t ht']

/-- The complete tree as a ranked finite tree. -/
noncomputable def ranked (D h : ℕ) : RankedTree (Node D h) h where
  root := root D h
  parent := parent D h
  depth := depth D h
  depth_zero := depth_zero_iff D h
  depth_parent := depth_parent D h
  depth_le := depth_le D h

/-- Its ordinary simple graph. -/
noncomputable abbrev graph (D h : ℕ) : SimpleGraph (Node D h) := (ranked D h).graph

/-- Leaves are words of length `h` in an alphabet of size `D`. -/
def leaf (D : ℕ) : (h : ℕ) → (Fin h → Fin D) → Node D h
  | 0, _ => ()
  | h + 1, w => some (w 0, leaf D h (fun i => w i.succ))

@[simp] theorem depth_leaf (D h : ℕ) (w : Fin h → Fin D) :
    depth D h (leaf D h w) = h := by
  induction h with
  | zero => rfl
  | succ h ih => simp [leaf, depth, ih]

theorem leaf_injective (D h : ℕ) : Injective (leaf D h) := by
  induction h with
  | zero => intro p q _; funext i; exact Fin.elim0 i
  | succ h ih =>
    intro p q heq
    have hpair := Option.some.inj heq
    have hhead := congrArg Prod.fst hpair
    have htail := ih (congrArg Prod.snd hpair)
    funext i
    refine Fin.cases hhead (fun j => congrFun htail j) i

/-- Complete-tree extraction, including every vertex's avoidance and every
leaf's membership in `Y`. -/
theorem embed_of_rich {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D h M : ℕ)
    (Y Z : Finset V) (v : V) (hv : v ∉ Z)
    (hroot : v ∈ rich G Y M h) (hM : Z.card + size D h ≤ M) :
    ∃ f : (graph D h).Copy G, f (root D h) = v ∧
      (∀ t, f t ∉ Z) ∧ (∀ w, f (leaf D h w) ∈ Y) := by
  obtain ⟨f, hf, hZ, hterm⟩ := (ranked D h).embed_terminals_of_rich G Y Z M v hv
    hroot (by simpa using hM)
  exact ⟨f, hf, hZ, fun w => hterm _ (depth_leaf D h w)⟩

end Erdos571.Upper.CompleteTree
