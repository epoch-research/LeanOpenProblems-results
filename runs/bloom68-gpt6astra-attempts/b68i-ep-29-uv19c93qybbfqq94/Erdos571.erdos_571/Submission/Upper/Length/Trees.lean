import Submission.Upper.CompleteTree
import Submission.Upper.Length.Paths

/-! Explicit, separated equal-length arms inside complete branching trees. -/
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.Upper.CompleteTree
open Function SimpleGraph

/-- A child subtree is an actual graph copy. -/
noncomputable def childCopy (D h : ℕ) (d : Fin D) :
    (graph D h).Copy (graph D (h + 1)) where
  toHom := {
    toFun := fun t => some (d, t)
    map_rel' := by
      classical
      intro t u htu
      rcases htu with ⟨hu, rfl⟩ | ⟨ht, rfl⟩
      · change u ≠ root D h at hu
        exact Or.inl ⟨by simp [ranked, root], by simp [ranked, parent, hu]⟩
      · change t ≠ root D h at ht
        exact Or.inr ⟨by simp [ranked, root], by simp [ranked, parent, ht]⟩ }
  injective' := by intro t u h; exact congrArg Prod.snd (Option.some.inj h)

@[simp] theorem childCopy_apply (D h : ℕ) (d : Fin D) (t : Node D h) :
    childCopy D h d t = some (d, t) := rfl

theorem root_child_adj (D h : ℕ) (d : Fin D) :
    (graph D (h + 1)).Adj (root D (h + 1)) (some (d, root D h)) := by
  classical
  exact Or.inl ⟨by simp [ranked, root], by simp [ranked, parent, root]⟩

/-- The ray labelled constantly by `a`, including its root. -/
def rayVertex (D : ℕ) : (h : ℕ) → Fin D → Fin (h + 1) → Node D h
  | 0, _, _ => ()
  | h + 1, a, i => Fin.cases none (fun j => some (a, rayVertex D h a j)) i

@[simp] theorem rayVertex_zero (D h : ℕ) (a : Fin D) :
    rayVertex D h a 0 = root D h := by cases h <;> rfl

@[simp] theorem depth_rayVertex (D h : ℕ) (a : Fin D) (i : Fin (h + 1)) :
    depth D h (rayVertex D h a i) = i.val := by
  induction h with
  | zero => have : i = 0 := Fin.ext (by omega); subst i; rfl
  | succ h ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simpa [rayVertex, depth] using ih j

@[simp] theorem rayVertex_last (D h : ℕ) (a : Fin D) :
    rayVertex D h a (Fin.last h) = leaf D h (fun _ => a) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    change some (a, rayVertex D h a (Fin.last h)) = some (a, leaf D h (fun _ => a))
    rw [ih]

theorem rayVertex_adj (D h : ℕ) (a : Fin D) (i : Fin h) :
    (graph D h).Adj (rayVertex D h a i.castSucc) (rayVertex D h a i.succ) := by
  induction h with
  | zero => exact Fin.elim0 i
  | succ h ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change (graph D (h + 1)).Adj none (some (a, rayVertex D h a 0))
      rw [rayVertex_zero]
      exact root_child_adj D h a
    · simpa [rayVertex] using (childCopy D h a).toHom.map_rel (ih j)

/-- Actual injective path from root to a constant-word leaf. -/
noncomputable def ray (D h : ℕ) (a : Fin D) : FPath (graph D h) h :=
  ⟨⟨rayVertex D h a, rayVertex_adj D h a⟩, by
    intro i j hij
    apply Fin.ext
    simpa using congrArg (depth D h) hij⟩

@[simp] theorem ray_vertex (D h : ℕ) (a : Fin D) (i) :
    (ray D h a).vertex i = rayVertex D h a i := rfl
@[simp] theorem ray_start (D h : ℕ) (a : Fin D) :
    (ray D h a).val.start = root D h := rayVertex_zero D h a
@[simp] theorem ray_finish (D h : ℕ) (a : Fin D) :
    (ray D h a).val.finish = leaf D h (fun _ => a) := rayVertex_last D h a

/-- Two distinct rays have no common positive-depth vertex. -/
theorem ray_label_eq (D h : ℕ) (a b : Fin D) (i j : Fin (h + 1))
    (hi : 0 < i.val) (he : rayVertex D h a i = rayVertex D h b j) : a = b := by
  cases h with
  | zero => omega
  | succ h =>
    refine Fin.cases ?_ (fun i => ?_) i hi he
    · simp
    · intro _ he
      refine Fin.cases ?_ (fun j => ?_) j he
      · simp [rayVertex]
      · intro he
        exact congrArg Prod.fst (Option.some.inj he)

/-- The right core at child `b`, and its length-`r` arm labelled by `a`. -/
noncomputable def arm (D r : ℕ) (a b : Fin D) : FPath (graph D (r + 1)) r :=
  (ray D r a).map (childCopy D r b)

@[simp] theorem arm_vertex (D r : ℕ) (a b : Fin D) (i) :
    (arm D r a b).vertex i = some (b, rayVertex D r a i) := rfl
@[simp] theorem arm_start (D r : ℕ) (a b : Fin D) :
    (arm D r a b).val.start = some (b, root D r) := by simp [arm]
@[simp] theorem arm_finish (D r : ℕ) (a b : Fin D) :
    (arm D r a b).val.finish = leaf D (r + 1) (Fin.cons b (fun _ => a)) := by simp [arm, leaf]

/-- Intersections of arms determine the right branch and the depth; away
from the common branch vertex they also determine the left branch. -/
theorem arm_eq (D r : ℕ) (a b a' b' : Fin D) (i j : Fin (r + 1))
    (he : (arm D r a b).vertex i = (arm D r a' b').vertex j) :
    b = b' ∧ i = j ∧ (0 < i.val → a = a') := by
  have hp := Option.some.inj he
  refine ⟨congrArg Prod.fst hp, ?_, fun hi => ray_label_eq D r a a' i j hi (congrArg Prod.snd hp)⟩
  apply Fin.ext
  simpa using congrArg (depth D r) (congrArg Prod.snd hp)

end Erdos571.Upper.CompleteTree
