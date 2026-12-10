import Submission.WireGraph
import Submission.WireRouteConcat

/-! # Seven-wire assembly: ordinary star transitions and individual route realizations

The `i`-th stored inner layer of a wire is layer `i+1` of its route.
All statements are about ordinary graph labels, not copies in a bipartite double cover.
-/

namespace Erdos713.WireAssembly

open WireGraph WireRouteConcat

variable {W : Type*}

abbrev Ep := Bool × Slot 7
abbrev Pos := Slot 3
abbrev St (W : Type*) := Pos → W
abbrev Leaf := Option (Fin 3)
abbrev D (j : Fin 7) := Fin (numInternal j) × Pos

/-- Select the center and the four leaves used by a given wire. -/
def slot (j : Fin 7) : Pos → Slot 7 := Option.map (track j)

@[simp] theorem slot_none (j : Fin 7) : slot j none = none := rfl

@[simp] theorem slot_some (j : Fin 7) (a : Leaf) : slot j (some a) = some (track j a) := rfl

/-- Restriction of the appropriate one of the two eight-leaf stars. -/
def sub (q : Ep → W) (b : Bool) (j : Fin 7) : St W := fun s => q (b, slot j s)

/-- The full internal star (all four spokes in the arity-three case). -/
def Spokes (G : SimpleGraph W) {m : ℕ} (x : Slot m → W) : Prop :=
  ∀ a, G.Adj (x none) (x (some a))

/-- An ordinary full turn: the two stars and their four matching links. -/
def Step (G : SimpleGraph W) (x y : St W) : Prop :=
  Spokes G x ∧ Spokes G y ∧ ∀ a : Leaf, G.Adj (x (some a)) (y (some a))

instance (G : SimpleGraph W) : Std.Symm (Step G) :=
  ⟨fun _ _ h => ⟨h.2.1, h.1, fun a => (h.2.2 a).symm⟩⟩

variable {G : SimpleGraph W} {x y : St W} {k : ℕ}

/-- All the edges required of `k+1` consecutive interior layers, including their
attachments to the left and the right boundary states. -/
structure Wing (G : SimpleGraph W) (k : ℕ) (x y : St W) (f : Fin (k+1) × Pos → W) : Prop where
  spoke : ∀ i : Fin (k+1), Spokes G (fun s => f (i,s))
  enter : ∀ a : Leaf, G.Adj (x (some a)) (f (0, some a))
  next : ∀ (i : Fin k) (a : Leaf), G.Adj (f (i.castSucc, some a)) (f (i.succ, some a))
  exit : ∀ a : Leaf, G.Adj (f (Fin.last k, some a)) (y (some a))

/-- The strict internal layer `i+1`, with both endpoints removed. -/
def mid {n : ℕ} (i : Fin n) : Fin (n + 2) := i.succ.castSucc

@[simp] theorem mid_val {n : ℕ} (i : Fin n) : (mid i).val = i.val + 1 := rfl

/-- Restrict a clean route to its strict interior roles. -/
def wingLabels (R : Route (Step G) (k+2) x y) : (Fin (k+1) × Pos) ↪ W where
  toFun p := R.state (mid p.1) p.2
  inj' := by
    rintro ⟨i,s⟩ ⟨j,t⟩ e
    obtain ⟨h,h'⟩ := R.eq_coords e
    exact Prod.ext (by ext; exact Nat.add_right_cancel (congrArg Fin.val h)) h'

/-- No requirement on nonedges; the four slots are matched in the indicated order. -/
theorem wing_of_route (R : Route (Step G) (k+2) x y) : Wing G k x y (wingLabels R) := by
  constructor
  · exact fun i => (R.step i.succ).1
  · intro a
    have h := (R.step 0).2.2 a
    change G.Adj (x (some a)) (R.state (mid (0 : Fin (k+1))) (some a))
    rw [show mid (0 : Fin (k+1)) = (0 : Fin (k+2)).succ by ext; simp]
    simpa only [Fin.castSucc_zero, R.first] using h
  · exact fun i a => (R.step i.succ.castSucc).2.2 a
  · intro a
    have h := (R.step (Fin.last (k+1))).2.2 a
    change G.Adj (R.state (mid (Fin.last k)) (some a)) (y (some a))
    rw [show mid (Fin.last k) = (Fin.last (k+1)).castSucc by ext; simp]
    simpa only [Fin.succ_last, R.last] using h

theorem wing_avoids {R : Route (Step G) (k+2) x y} {B : Finset W} (h : R.Avoids B) :
    ∀ p, wingLabels R p ∉ B := fun ⟨i,s⟩ => h _ (Nat.succ_pos _) (Nat.succ_lt_succ i.isLt) s

/-- A route supplier chooses an injective tuple of *only* the interior labels away from
any finite list of bounded size, even a list meeting the boundary stars. -/
theorem private_wing {K : ℕ} (h : Private (Step G) (k+2) K x y) (B : Finset W) (hc : B.card ≤ K) :
    ∃ f : (Fin (k+1) × Pos) ↪ W, Wing G k x y f ∧ ∀ p, f p ∉ B := by
  obtain ⟨R, hR⟩ := h.pick hc (by simp)
  exact ⟨wingLabels R, wing_of_route R, wing_avoids hR⟩

end Erdos713.WireAssembly
