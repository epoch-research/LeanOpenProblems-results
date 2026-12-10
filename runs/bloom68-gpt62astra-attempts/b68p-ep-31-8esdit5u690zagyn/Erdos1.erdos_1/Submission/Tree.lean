import FormalConjecturesUtil

/-! Integer labels and bit configurations on full ordered binary trees. -/

namespace Erdos1Tree

/-- Vertices of the full binary tree of height `h`. -/
def V : ℕ → Type
  | 0 => Unit
  | h + 1 => Unit ⊕ (V h ⊕ V h)

instance instFintypeV : (h : ℕ) → Fintype (V h)
  | 0 => inferInstanceAs (Fintype Unit)
  | h + 1 => by
    letI := instFintypeV h
    exact inferInstanceAs (Fintype (Unit ⊕ (V h ⊕ V h)))

instance instDecidableEqV : (h : ℕ) → DecidableEq (V h)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | h + 1 => by
    letI := instDecidableEqV h
    exact inferInstanceAs (DecidableEq (Unit ⊕ (V h ⊕ V h)))

def root : (h : ℕ) → V h
  | 0 => ()
  | _ + 1 => .inl ()

def left {h : ℕ} (v : V h) : V (h+1) := .inr (.inl v)
def right {h : ℕ} (v : V h) : V (h+1) := .inr (.inr v)

def join {α : Type*} {h : ℕ} (r : α) (l t : V h → α) : V (h+1) → α :=
  Sum.elim (fun _ => r) (Sum.elim l t)

@[simp] theorem join_root {α : Type*} {h : ℕ} (r : α) (l t : V h → α) :
    join r l t (root (h+1)) = r := rfl
@[simp] theorem join_left {α : Type*} {h : ℕ} (r : α) (l t : V h → α) (i : V h) :
    join r l t (left i) = l i := rfl
@[simp] theorem join_right {α : Type*} {h : ℕ} (r : α) (l t : V h → α) (i : V h) :
    join r l t (right i) = t i := rfl

/-- Number of configurations of bits on the vertices. -/
def M (h : ℕ) : ℕ := 2 ^ Fintype.card (V h)

theorem card_V_succ (h : ℕ) :
    Fintype.card (V (h+1)) = 1 + (Fintype.card (V h) + Fintype.card (V h)) := by
  change Fintype.card (Unit ⊕ (V h ⊕ V h)) = _
  simp

@[simp] theorem M_zero : M 0 = 2 := by decide

theorem M_succ (h : ℕ) : M (h+1) = 2 * (M h)^2 := by
  simp only [M, card_V_succ, pow_add, pow_one, sq]

theorem M_pos (h : ℕ) : 0 < M h := by unfold M; positivity

abbrev Bits (h : ℕ) := V h → Bool

theorem card_bits (h : ℕ) : Fintype.card (Bits h) = M h := by simp [Bits, M]

def score {h : ℕ} (f : V h → ℤ) (x : Bits h) : ℤ :=
  ∑ i, if x i then f i else 0

theorem score_zero (f : V 0 → ℤ) (x : Bits 0) :
    score f x = if x (root 0) then f (root 0) else 0 := by
  change (∑ i : Unit, if x i then f i else 0) = _
  simp [root]
  rfl

theorem score_succ {h : ℕ} (f : V (h+1) → ℤ) (x : Bits (h+1)) :
    score f x = (if x (root (h+1)) then f (root (h+1)) else 0) +
      (score (fun i => f (left i)) (fun i => x (left i)) +
       score (fun i => f (right i)) (fun i => x (right i))) := by
  change (∑ i : Unit ⊕ (V h ⊕ V h), if x i then f i else 0) = _
  simp [Fintype.sum_sum_type, root, left, right, score]
  rfl

theorem score_mul {h : ℕ} (a : ℤ) (f : V h → ℤ) (x : Bits h) :
    score (fun i => a * f i) x = a * score f x := by
  simp only [score, Finset.mul_sum, mul_ite, mul_zero]

/-- A label at an internal node is the average of its two child labels. -/
def Harmonic : (h : ℕ) → (V h → ℤ) → Prop
  | 0, _ => True
  | h + 1, f => f (left (root h)) + f (right (root h)) = 2 * f (root (h+1)) ∧
      Harmonic h (fun i => f (left i)) ∧ Harmonic h (fun i => f (right i))

theorem harmonic_mul {h : ℕ} (a : ℤ) {f : V h → ℤ} (hf : Harmonic h f) :
    Harmonic h (fun i => a * f i) := by
  induction h with
  | zero => trivial
  | succ h ih =>
    obtain ⟨he, hl, hr⟩ := hf
    exact ⟨by dsimp; rw [← mul_add, he]; ring, ih hl, ih hr⟩

/-- Root weight of the canonical labeling. -/
def q : ℕ → ℤ
  | 0 => 1
  | h + 1 => q h * (2 * (M h : ℤ) - q h)

@[simp] theorem q_zero : q 0 = 1 := rfl

theorem q_succ (h : ℕ) : q (h+1) = q h * (2 * (M h : ℤ) - q h) := rfl

theorem q_bounds (h : ℕ) : 0 < q h ∧ q h < (M h : ℤ) := by
  induction h with
  | zero => norm_num
  | succ h ih =>
    rw [q_succ, M_succ]; push_cast
    obtain ⟨h₁, h₂⟩ := ih
    constructor
    · exact mul_pos h₁ (by linarith)
    · nlinarith [sq_nonneg ((M h : ℤ) - q h), sq_pos_of_pos (lt_trans h₁ h₂)]

theorem odd_q (h : ℕ) : Odd (q h) := by
  induction h with
  | zero => exact odd_one
  | succ h ih =>
    rw [q_succ]
    obtain ⟨k, hk⟩ := ih
    exact ⟨(2*k+1)*((M h : ℤ)-k-1)+k, by rw [hk]; ring⟩

theorem coprime_q_M (h : ℕ) : IsCoprime (q h) (M h : ℤ) := by
  obtain ⟨k, hk⟩ := odd_q h
  have hc : IsCoprime (q h) 2 := ⟨1, -k, by rw [hk]; ring⟩
  simpa only [M, Nat.cast_pow, Nat.cast_ofNat] using (hc.pow_right (n := Fintype.card (V h)))

/-- Canonical integer weights. Going left scales the subtree weights by `2(M-q)`;
    going right scales them by `2M`. -/
def w : (h : ℕ) → V h → ℤ
  | 0 => fun _ => 1
  | h + 1 => join (q (h+1)) (fun i => 2 * ((M h : ℤ) - q h) * w h i)
      (fun i => 2 * (M h : ℤ) * w h i)

@[simp] theorem w_root (h : ℕ) : w h (root h) = q h := by cases h <;> rfl

@[simp] theorem w_left {h : ℕ} (i : V h) : w (h+1) (left i) =
    2 * ((M h : ℤ) - q h) * w h i := rfl

@[simp] theorem w_right {h : ℕ} (i : V h) : w (h+1) (right i) =
    2 * (M h : ℤ) * w h i := rfl

theorem harmonic_w (h : ℕ) : Harmonic h (w h) := by
  induction h with
  | zero => trivial
  | succ h ih =>
    exact ⟨by simp only [w_left, w_root, w_right, q_succ]; ring,
      harmonic_mul _ ih, harmonic_mul _ ih⟩

end Erdos1Tree
