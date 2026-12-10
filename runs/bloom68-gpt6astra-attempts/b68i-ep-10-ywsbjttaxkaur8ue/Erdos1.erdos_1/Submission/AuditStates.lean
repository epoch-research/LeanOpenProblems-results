import Mathlib

/-!
Quotient-free binary states and a partial successor for midpoint trees.
These definitions encode exactly the canonical starts/upper-adjacency partition.
No numerical faithfulness, polynomial intersection, or symbolic quotient is assumed.
-/

namespace Audit4c

@[reducible] def Bits : ℕ → Type
  | 0 => Bool
  | t + 1 => Bool × Bits t × Bits t

@[reducible] def Edges : ℕ → Type
  | 0 => Unit
  | t + 1 => (Bits t × Bits t) ⊕ (Edges t × Edges t)

@[reducible] def Starts : ℕ → Type
  | 0 => Unit
  | t + 1 => (Starts t × Bits t) ⊕ (Edges t × Starts t)

instance bitsFintype (t : ℕ) : Fintype (Bits t) := by
  induction t with
  | zero => exact inferInstanceAs (Fintype Bool)
  | succ t ih =>
    letI := ih
    exact inferInstanceAs (Fintype (Bool × Bits t × Bits t))

instance edgesFintype (t : ℕ) : Fintype (Edges t) := by
  induction t with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ t ih =>
    letI := ih
    exact inferInstanceAs (Fintype ((Bits t × Bits t) ⊕ (Edges t × Edges t)))

instance startsFintype (t : ℕ) : Fintype (Starts t) := by
  induction t with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ t ih =>
    letI := ih
    exact inferInstanceAs (Fintype ((Starts t × Bits t) ⊕ (Edges t × Starts t)))

def lower : (t : ℕ) → Edges t → Bits t
  | 0, _ => false
  | _t + 1, .inl (x,y) => (false,x,y)
  | t + 1, .inr (x,y) => (true,lower t x,lower t y)

def upper : (t : ℕ) → Edges t → Bits t
  | 0, _ => true
  | _t + 1, .inl (x,y) => (true,x,y)
  | t + 1, .inr (x,y) => (false,upper t x,upper t y)

def start : (t : ℕ) → Starts t → Bits t
  | 0, _ => false
  | t + 1, .inl (x,y) => (false,start t x,y)
  | t + 1, .inr (x,y) => (false,upper t x,start t y)

def encode (t : ℕ) : Starts t ⊕ Edges t → Bits t
  | .inl s => start t s
  | .inr e => upper t e

def decode : (t : ℕ) → Bits t → Starts t ⊕ Edges t
  | 0, false => .inl ()
  | 0, true => .inr ()
  | _t + 1, (true,x,y) => .inr (.inl (x,y))
  | t + 1, (false,x,y) =>
    match decode t x with
    | .inl s => .inl (.inl (s,y))
    | .inr e =>
      match decode t y with
      | .inl s => .inl (.inr (e,s))
      | .inr f => .inr (.inr (e,f))

theorem encode_decode (t : ℕ) (s : Bits t) : encode t (decode t s) = s := by
  induction t with
  | zero => cases s <;> rfl
  | succ t ih =>
    rcases s with ⟨b,x,y⟩
    cases b with
    | true => rfl
    | false =>
      have ix := ih x
      have iy := ih y
      cases hx : decode t x with
      | inl sx =>
        simp only [hx, encode] at ix
        simp only [decode, hx, encode, start, ix]
      | inr ex =>
        simp only [hx, encode] at ix
        cases hy : decode t y with
        | inl sy =>
          simp only [hy, encode] at iy
          simp only [decode, hx, hy, encode, start, ix, iy]
        | inr ey =>
          simp only [hy, encode] at iy
          simp only [decode, hx, hy, encode, upper, ix, iy]

theorem decode_encode (t : ℕ) (s : Starts t ⊕ Edges t) : decode t (encode t s) = s := by
  induction t with
  | zero =>
    rcases s with s | s <;> cases s <;> rfl
  | succ t ih =>
    cases s with
    | inl s =>
      cases s with
      | inl s =>
        rcases s with ⟨x,y⟩
        have hx := ih (.inl x)
        simp only [encode] at hx
        simp only [encode, start, decode, hx]
      | inr s =>
        rcases s with ⟨x,y⟩
        have hx := ih (.inr x)
        have hy := ih (.inl y)
        simp only [encode] at hx
        simp only [encode] at hy
        simp only [encode, start, decode, hx, hy]
    | inr s =>
      cases s with
      | inl s => rcases s with ⟨x,y⟩; rfl
      | inr s =>
        rcases s with ⟨x,y⟩
        have hx := ih (.inr x)
        have hy := ih (.inr y)
        simp only [encode] at hx hy
        simp only [encode, upper, decode, hx, hy]

/-- Every binary state is uniquely either a start or an upper endpoint. -/
def statePartition (t : ℕ) : (Starts t ⊕ Edges t) ≃ Bits t where
  toFun := encode t
  invFun := decode t
  left_inv := decode_encode t
  right_inv := encode_decode t

def rank : (t : ℕ) → Bits t → ℕ
  | 0, b => Bool.toNat b
  | t + 1, (b,x,y) => (Bool.toNat b) + rank t x + rank t y

/-- Every successor increases cardinality by exactly one. -/
theorem rank_upper (t : ℕ) (e : Edges t) : rank t (upper t e) = rank t (lower t e) + 1 := by
  induction t with
  | zero => cases e; rfl
  | succ t ih =>
    cases e with
    | inl e => rcases e with ⟨x,y⟩; simp [upper, lower, rank]; omega
    | inr e =>
      rcases e with ⟨x,y⟩
      have hx := ih x
      have hy := ih y
      simp only [upper, lower, rank, Bool.toNat_true, Bool.toNat_false] at *
      omega

/-- The masses satisfy the exact information recurrence. -/
theorem state_card_partition (t : ℕ) :
    Fintype.card (Bits t) = Fintype.card (Starts t) + Fintype.card (Edges t) := by
  simpa only [Fintype.card_sum] using (Fintype.card_congr (statePartition t)).symm

theorem bits_card_succ (t : ℕ) :
    Fintype.card (Bits (t+1)) = 2 * Fintype.card (Bits t)^2 := by
  change Fintype.card (Bool × Bits t × Bits t) = _
  simp only [Fintype.card_prod, Fintype.card_bool]
  ring

theorem edges_card_succ (t : ℕ) :
    Fintype.card (Edges (t+1)) = Fintype.card (Bits t)^2 + Fintype.card (Edges t)^2 := by
  change Fintype.card ((Bits t × Bits t) ⊕ (Edges t × Edges t)) = _
  simp only [Fintype.card_sum, Fintype.card_prod, pow_two]

theorem starts_card_succ (t : ℕ) :
    Fintype.card (Starts (t+1)) =
      Fintype.card (Starts t) * (Fintype.card (Bits t) + Fintype.card (Edges t)) := by
  change Fintype.card ((Starts t × Bits t) ⊕ (Edges t × Starts t)) = _
  simp only [Fintype.card_sum, Fintype.card_prod]
  ring

section AbstractAnchoring
variable {G : Type*} [AddCommGroup G]

def guardedValue (t : ℕ) (v : Bits t → G) (c : G) : Bits t ⊕ Starts t → G
  | .inl b => v b + c
  | .inr s => v (start t s)

/-- Canonical guard injectivity forces ordinary binary injectivity. -/
theorem binary_injective_of_guarded (t : ℕ) (v : Bits t → G) (c : G)
    (hguard : Function.Injective (guardedValue t v c)) : Function.Injective v := by
  intro x y h
  have heq : guardedValue t v c (.inl x) = guardedValue t v c (.inl y) := by
    simpa only [guardedValue] using congrArg (fun z => z + c) h
  exact Sum.inl.inj (hguard heq)

/-- Every numeric root adjacency is one of the explicit successor edges.
This closes the "numeric intersection = symbolic intersection" step without
assuming such equality anywhere. -/
theorem root_adjacency_of_guarded (t : ℕ) (v : Bits t → G) (c : G)
    (hguard : Function.Injective (guardedValue t v c))
    (hedge : ∀ e, v (upper t e) = v (lower t e) + c)
    (x y : Bits t) (hxy : v y = v x + c) :
    ∃ e : Edges t, lower t e = x ∧ upper t e = y := by
  have hv := binary_injective_of_guarded t v c hguard
  have hy := encode_decode t y
  cases hd : decode t y with
  | inl s =>
    rw [hd] at hy
    change start t s = y at hy
    have hh : guardedValue t v c (.inl x) = guardedValue t v c (.inr s) := by
      simpa only [guardedValue, hy] using hxy.symm
    have bad := hguard hh
    cases bad
  | inr e =>
    rw [hd] at hy
    change upper t e = y at hy
    refine ⟨e, ?_, hy⟩
    apply hv
    apply add_right_cancel (b := c)
    rw [← hedge e, hy, hxy]

/-- The weaker root/rank fact is already sufficient for the balanced-kernel
construction; exact ternary pattern lists can be omitted from the final proof. -/
theorem root_rank_of_guarded (t : ℕ) (v : Bits t → G) (c : G)
    (hguard : Function.Injective (guardedValue t v c))
    (hedge : ∀ e, v (upper t e) = v (lower t e) + c)
    (x y : Bits t) (hxy : v y = v x + c) : rank t y = rank t x + 1 := by
  obtain ⟨e, hx, hy⟩ := root_adjacency_of_guarded t v c hguard hedge x y hxy
  rw [← hx, ← hy]
  exact rank_upper t e

end AbstractAnchoring

@[reducible] def Weights : ℕ → Type
  | 0 => ℤ
  | t + 1 => ℤ × Weights t × Weights t

def root : (t : ℕ) → Weights t → ℤ
  | 0, w => w
  | _t + 1, (c,_,_) => c

def value : (t : ℕ) → Weights t → Bits t → ℤ
  | 0, w, b => if b = true then w else 0
  | t + 1, (c,l,r), (b,x,y) =>
      (if b = true then c else 0) + value t l x + value t r y

def Midpoint : (t : ℕ) → Weights t → Prop
  | 0, _ => True
  | t + 1, (c,l,r) => root t l + root t r = 2*c ∧ Midpoint t l ∧ Midpoint t r

/-- Every midpoint realization gives the intended edge equation. -/
theorem value_upper (t : ℕ) (w : Weights t) (hw : Midpoint t w) (e : Edges t) :
    value t w (upper t e) = value t w (lower t e) + root t w := by
  induction t with
  | zero => cases e; simp [upper, lower, value, root]
  | succ t ih =>
    rcases w with ⟨c,l,r⟩
    rcases hw with ⟨hm,hl,hr⟩
    cases e with
    | inl e => rcases e with ⟨x,y⟩; simp [upper, lower, value, root]; ring
    | inr e =>
      rcases e with ⟨x,y⟩
      have hx := ih l hl x
      have hy := ih r hr y
      simp only [upper, lower, value, root, Bool.false_eq_true, ↓reduceIte] at *
      omega


end Audit4c
