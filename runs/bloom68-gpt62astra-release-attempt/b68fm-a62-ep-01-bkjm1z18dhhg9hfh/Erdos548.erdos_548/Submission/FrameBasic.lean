import Mathlib

/-! Records for an injection of a partially grown tree. Each extra incidence at a
vertex gets an ordered list of unused host names that are nonneighbors there. -/
namespace TreeFrames548
open SimpleGraph
noncomputable section

variable {V W : Type*}

/-- The unconstrained fields of a record. -/
@[ext] structure Raw (V W : Type*) where
  img : V → W
  blocks : V → List (List W)
  front : List W
  back : List W

/-- All letters used, whether as images, in reject lists, or still in the two streams. -/
def inventory (s : Finset V) (r : Raw V W) : Multiset W :=
  (r.front : Multiset W) + (r.back : Multiset W) +
    ∑ i ∈ s, (({r.img i} : Multiset W) + (r.blocks i).flatten)

/-- The number of reject lists belonging to the given tree vertex. -/
def quota (T : SimpleGraph V) (s : Finset V) (i : V) : ℕ := by
  classical
  exact if i ∈ s then (s.filter (T.Adj i)).card - 1 else 0

/-- A record partitions the host names without repetition. Off the planted set the
image function has the specified common default and there are no lists. -/
structure Frame (T : SimpleGraph V) (G : SimpleGraph W) [Fintype W]
    (o : W) (s : Finset V) extends Raw V W where
  outside : ∀ i ∉ s, img i = o
  injOn : Set.InjOn img (↑s : Set V)
  map_adj : ∀ i ∈ s, ∀ j ∈ s, T.Adj i j → G.Adj (img i) (img j)
  sizes : ∀ i, (blocks i).length = quota T s i
  rejected : ∀ i B, B ∈ blocks i → ∀ x ∈ B, ¬ G.Adj (img i) x
  cover_names : inventory s toRaw = Finset.univ.val

@[ext] theorem Frame.ext_raw [Fintype W] {T : SimpleGraph V} {G : SimpleGraph W}
    {o : W} {s : Finset V} {f g : Frame T G o s} (h : f.toRaw = g.toRaw) : f = g := by
  cases f; cases g; congr

/-- Adding `v` as a new leaf to a nontrivial planted tree, at `p`. -/
structure Attach (T : SimpleGraph V) (s : Finset V) (v p : V) : Prop where
  fresh : v ∉ s
  parent_mem : p ∈ s
  edge : T.Adj v p
  unique : ∀ i ∈ s, T.Adj v i → i = p
  old_neighbor : ∃ i ∈ s, T.Adj p i
  connected : (T.induce (↑s : Set V)).Connected

inductive Chain [DecidableEq V] (T : SimpleGraph V) (start : Finset V) : Finset V → Prop
  | refl : Chain T start start
  | step {s : Finset V} {v p : V} : Chain T start s → Attach T s v p → Chain T start (insert v s)

/-- A step succeeds if its parent sees a letter in the front stream. -/
def Hit {T : SimpleGraph V} {G : SimpleGraph W} [Fintype W] {o : W} {s : Finset V}
    (p : V) (f : Frame T G o s) : Prop := ∃ y ∈ f.front, G.Adj (f.img p) y

/-- The data change at a successful left-read step. -/
structure Linked [DecidableEq V] {T : SimpleGraph V} {G : SimpleGraph W} [Fintype W]
    {o : W} {s : Finset V} (v p : V) (f : Frame T G o s) (g : Frame T G o (insert v s)) : Prop where
  witness : ∃ B : List W,
    (∀ y ∈ B, ¬G.Adj (f.img p) y) ∧ f.front = B ++ g.img v :: g.front ∧
      g.blocks p = B :: f.blocks p
  back_eq : g.back = f.back
  image_eq : ∀ i, i ≠ v → g.img i = f.img i
  blocks_eq : ∀ i, i ≠ p → g.blocks i = f.blocks i

end
end TreeFrames548
