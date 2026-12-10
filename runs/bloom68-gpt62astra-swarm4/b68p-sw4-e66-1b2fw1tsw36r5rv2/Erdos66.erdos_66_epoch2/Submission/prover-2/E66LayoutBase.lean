import Mathlib

namespace E66Layout
@[ext] structure Slot where
  start : ℕ
  bits : ℕ
  deriving DecidableEq, Repr, Inhabited
namespace Slot
def radix (s : Slot) : ℕ := 2 ^ s.bits
def value (s : Slot) (n : ℕ) : ℕ := n / 2 ^ s.start % s.radix
def stop (s : Slot) := s.start + s.bits
def contains (s : Slot) (b : ℕ) := s.start ≤ b ∧ b < s.stop
@[simp] theorem radix_pos (s : Slot) : 0 < s.radix := pow_pos (by decide) _
@[simp] theorem value_lt (s : Slot) (n : ℕ) : s.value n < s.radix := Nat.mod_lt _ s.radix_pos
theorem value_split (lo u v n : ℕ) :
    (Slot.mk lo (u+v)).value n = (Slot.mk lo u).value n +
      2^u * (Slot.mk (lo+u) v).value n := by
  simp only [value, radix, pow_add, ← Nat.div_div_eq_div_mul]
  rw [Nat.mod_mul]
end Slot
@[ext] structure Link where
  x : ℕ
  y : ℕ
  bits : ℕ
  deriving DecidableEq, Repr, Inhabited
namespace Link
def xs (e : Link) : Slot := ⟨e.x,e.bits⟩
def ys (e : Link) : Slot := ⟨e.y,e.bits⟩
def xi (e : Link) : ℕ := e.x / e.bits
def yi (e : Link) : ℕ := e.y / e.bits
end Link
structure Layout where
  half : ℕ
  links : Finset Link
  deriving DecidableEq
namespace Layout
def period (L : Layout) : ℕ := 2 ^ (2 * L.half)
def macroIdx (L : Layout) (a : ℕ) : ℕ := a / L.period
@[simp] theorem period_pos (L : Layout) : 0 < L.period := pow_pos (by decide) _
def xslots (L : Layout) := L.links.image Link.xs
def yslots (L : Layout) := L.links.image Link.ys
def slots (L : Layout) := L.xslots ∪ L.yslots
def IsTiling (s : Finset Slot) (lo hi : ℕ) : Prop :=
  (∀ u ∈ s, 0 < u.bits ∧ lo ≤ u.start ∧ u.stop ≤ hi) ∧
  ∀ b, lo ≤ b → b < hi → ∃! u, u ∈ s ∧ u.contains b
structure Regular (L : Layout) : Prop where
  xpos : IsTiling L.xslots 0 L.half
  ypos : IsTiling L.yslots L.half (2*L.half)
  xmono : Set.InjOn Link.xs L.links
  ymono : Set.InjOn Link.ys L.links
  align : ∀ e ∈ L.links, e.bits ∣ e.x ∧ e.bits ∣ e.y
end Layout
def atom (w i j : ℕ) : Link := ⟨i*w,j*w,w⟩
def uniform (w d : ℕ) (σ : Equiv.Perm (Fin d)) : Layout :=
  ⟨d*w, Finset.univ.image fun i : Fin d => atom w i.val (d+(σ i).val)⟩
def merge (w d g : ℕ) : Layout :=
  ⟨(2*d+2*g)*w,
    (Finset.range g).image (fun j => atom (2*w) j (2*d+2*j)) ∪
    (Finset.range g).image (fun j => atom (2*w) (d+j) (2*d+2*j+1)) ∪
    (Finset.Ico (2*g) (2*d)).image (fun i => atom w i (2*d+i))⟩
def grow (w d g : ℕ) : Layout :=
  ⟨(d+g)*w,
    (Finset.range g).image (fun i => atom w i (2*d+2*i)) ∪
    (Finset.range g).image (fun i => atom w (d+i) (2*d+2*i+1)) ∪
    (Finset.Ico g d).image (fun i => atom w i (d+i))⟩
def Layout.holds (L : Layout) (R : Link → ℕ → ℕ → Prop) (a : ℕ) : Prop :=
  ∀ e ∈ L.links, R e (e.xs.value a) (e.ys.value a)
end E66Layout
