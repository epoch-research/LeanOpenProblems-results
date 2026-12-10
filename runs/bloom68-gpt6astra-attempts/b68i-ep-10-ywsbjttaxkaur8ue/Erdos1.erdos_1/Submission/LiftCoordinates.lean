import Submission.LiftNorms
import Submission.LiftReindex

/-! A self-contained coordinate bridge for the integer lift. -/
namespace Audit4c.LiftCoordinates

@[reducible] def Node : ℕ → Type
  | 0 => Unit
  | t+1 => Unit ⊕ (Node t ⊕ Node t)

instance nodeFintype (t : ℕ) : Fintype (Node t) := by
  induction t with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ t ih =>
    letI := ih
    exact inferInstanceAs (Fintype (Unit ⊕ (Node t ⊕ Node t)))

def weightFn : (t : ℕ) → Weights t → Node t → ℤ
  | 0, w, _ => w
  | _+1, (a,_,_), .inl _ => a
  | t+1, (_,l,_), .inr (.inl i) => weightFn t l i
  | t+1, (_,_,r), .inr (.inr i) => weightFn t r i

def readBits : (t : ℕ) → (Node t → Bool) → Bits t
  | 0, f => f ()
  | t+1, f => (f (.inl ()), readBits t (fun i => f (.inr (.inl i))),
      readBits t (fun i => f (.inr (.inr i))))

def writeBits : (t : ℕ) → Bits t → Node t → Bool
  | 0, b, _ => b
  | _+1, (b,_,_), .inl _ => b
  | t+1, (_,x,_), .inr (.inl i) => writeBits t x i
  | t+1, (_,_,y), .inr (.inr i) => writeBits t y i

@[simp] theorem write_read (t : ℕ) (f : Node t → Bool) :
    writeBits t (readBits t f) = f := by
  induction t with
  | zero => funext i; cases i; rfl
  | succ t ih =>
    funext i
    rcases i with i | (i | i)
    · cases i; rfl
    · exact congrFun (ih (fun j => f (.inr (.inl j)))) i
    · exact congrFun (ih (fun j => f (.inr (.inr j)))) i

@[simp] theorem read_write (t : ℕ) (s : Bits t) :
    readBits t (writeBits t s) = s := by
  induction t with
  | zero => rfl
  | succ t ih => rcases s with ⟨b,x,y⟩; simp [readBits, writeBits, ih]

def bitsEquiv (t : ℕ) : Bits t ≃ (Node t → Bool) where
  toFun := writeBits t
  invFun := readBits t
  left_inv := read_write t
  right_inv := write_read t

/-- The information count is exactly the power of two of the number of coordinates. -/
theorem bits_card_node (t : ℕ) : (2 : ℤ)^Fintype.card (Node t) = aCount t := by
  classical
  have h := Fintype.card_congr (bitsEquiv t)
  simp only [Fintype.card_fun, Fintype.card_bool] at h
  rw [aCount_card, h]
  norm_cast

/-- The coordinate sum agrees with the independently proved recursive norm. -/
theorem norm_eq (t : ℕ) (w : Weights t) :
    (∑ i : Node t, |weightFn t w i|) = liftNodeNorm t w := by
  induction t with
  | zero => simp [Node, weightFn, liftNodeNorm]
  | succ t ih =>
    rcases w with ⟨a,l,r⟩
    change (∑ i : Unit ⊕ (Node t ⊕ Node t), |weightFn (t+1) (a,l,r) i|) = _
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, weightFn, ih, liftNodeNorm]
    ring

theorem value_read (t : ℕ) (w : Weights t) (f : Node t → Bool) :
    value t w (readBits t f) = ∑ i : Node t, if f i = true then weightFn t w i else 0 := by
  induction t with
  | zero => simp [Node, readBits, value, weightFn]; rfl
  | succ t ih =>
    rcases w with ⟨a,l,r⟩
    change (if f (.inl ()) = true then a else 0) +
        value t l (readBits t (fun i => f (.inr (.inl i)))) +
        value t r (readBits t (fun i => f (.inr (.inr i)))) =
      ∑ i : Unit ⊕ (Node t ⊕ Node t), if f i = true then weightFn (t+1) (a,l,r) i else 0
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, weightFn, ih]
    ring

theorem rank_read (t : ℕ) (f : Node t → Bool) :
    rank t (readBits t f) = ∑ i : Node t, (f i).toNat := by
  induction t with
  | zero => simp [Node, readBits, rank]
  | succ t ih =>
    change (f (.inl ())).toNat + rank t (readBits t (fun i => f (.inr (.inl i)))) +
        rank t (readBits t (fun i => f (.inr (.inr i)))) =
      ∑ i : Unit ⊕ (Node t ⊕ Node t), (f i).toNat
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, ih]
    exact add_assoc _ _ _

noncomputable def subsetBits (t : ℕ) (s : Finset (Node t)) : Bits t := by
  classical
  exact readBits t (fun i => decide (i ∈ s))

theorem subsetBits_injective (t : ℕ) : Function.Injective (subsetBits t) := by
  classical
  intro s r h
  apply Finset.ext
  intro i
  have hh := congrArg (fun b => writeBits t b i) h
  simpa only [subsetBits, write_read, decide_eq_decide] using hh

@[simp] theorem value_subsetBits (t : ℕ) (w : Weights t) (s : Finset (Node t)) :
    value t w (subsetBits t s) = SumDistinct.subsetValue (weightFn t w) s := by
  classical
  simp [subsetBits, value_read, SumDistinct.subsetValue]

@[simp] theorem rank_subsetBits (t : ℕ) (s : Finset (Node t)) :
    rank t (subsetBits t s) = s.card := by
  classical
  simp [subsetBits, rank_read, Bool.toNat, Bool.cond_decide]

/-- The exact finite-subset anchoring predicate follows from the binary interfaces. -/
theorem weights_anchored (t : ℕ) (w : Weights t)
    (hi : Function.Injective (value t w))
    (hr : ∀ x y, value t w y = value t w x + root t w → rank t y = rank t x+1) :
    SumDistinct.Anchored (weightFn t w) (root t w) := by
  constructor
  · intro s r h
    apply subsetBits_injective t
    apply hi
    simpa only [value_subsetBits] using h
  · intro s r h
    have hh := hr (subsetBits t s) (subsetBits t r) (by
      simpa only [value_subsetBits] using h)
    simpa only [rank_subsetBits] using hh

end Audit4c.LiftCoordinates
