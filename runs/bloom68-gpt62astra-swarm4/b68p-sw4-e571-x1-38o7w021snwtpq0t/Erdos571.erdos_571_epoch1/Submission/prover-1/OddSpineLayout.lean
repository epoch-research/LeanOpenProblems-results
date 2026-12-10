import Submission.OddStep

/-! # Storage for an odd spine

A slot is either an original vertex (including shared teeth and naked leaves),
or a **positive** coordinate of a prefix, including its tip. A single embedding
of slots enforces all cross-layer and cross-step separation. Coordinate zero
is a reference to an original, never another slot. A table has `b` completed
L/R blocks and `d` naked children already installed at its active `L_b`.
-/

namespace Erdos571.OddSpine
open Function Finset SimpleGraph OddStep
noncomputable section

abbrev NakedSlot (t r : ℕ) := Unit ⊕ (Fin t × Fin r)
abbrev PairSlot (q t r : ℕ) := Place t q ⊕ ((Fin t × Arm q) × Fin r)
abbrev BlockSlot (q t r : ℕ) := (Fin q × NakedSlot t r) ⊕ PairSlot q t r
abbrev Slot (b d q t r : ℕ) := Fin (t+1) ⊕ ((Fin b × BlockSlot q t r) ⊕ (Fin d × NakedSlot t r))

/-- Coordinate charts, in chronological order. `pair i` installs `R_i`, its
naked L children and `L_{i+1}`. `past i` contains the naked children of `L_i`. -/
structure Table (b d q t r : ℕ) (V : Type*) where
  seed : Fin (t+1) → V
  past : Fin b → Fin q → NakedSlot t r → V
  pair : Fin b → PairSlot q t r → V
  here : Fin d → NakedSlot t r → V

namespace Table
variable {V U : Type*} {b d q t r : ℕ}

def read (T : Table b d q t r V) : Slot b d q t r → V
  | .inl i => T.seed i
  | .inr (.inl (k, .inl (a, x))) => T.past k a x
  | .inr (.inl (k, .inr x)) => T.pair k x
  | .inr (.inr (a, x)) => T.here a x

def left (T : Table b d q t r V) (k : Fin (b+1)) : Fin (t+1) → V :=
  Fin.cases T.seed (fun i z => T.pair i (.inl (.inr (.inl z)))) k

@[simp] theorem left_zero (T : Table b d q t r V) : T.left 0 = T.seed := rfl
@[simp] theorem left_succ (T : Table b d q t r V) (i : Fin b) (z) :
    T.left i.succ z = T.pair i (.inl (.inr (.inl z))) := rfl

/-- Every member of the active star is an actual slot; in fact this holds at every L. -/
def leftKey (k : Fin (b+1)) : Fin (t+1) ↪ Slot b d q t r :=
  Fin.cases Embedding.inl (fun i => ⟨fun z => .inr (.inl (i,.inr (.inl (.inr (.inl z))))),
    by intro x y e; simpa using e⟩) k

theorem read_leftKey (T : Table b d q t r V) (k : Fin (b+1)) (i) :
    T.read (leftKey k i) = T.left k i := by cases k using Fin.cases <;> rfl

def map (T : Table b d q t r V) (f : V → U) : Table b d q t r U where
  seed := fun z => f (T.seed z)
  past := fun k a z => f (T.past k a z)
  pair := fun k z => f (T.pair k z)
  here := fun a z => f (T.here a z)

theorem read_map (T : Table b d q t r V) (f : V → U) : (T.map f).read = f ∘ T.read := by
  funext x; rcases x with z | (⟨k,⟨a,z⟩|z⟩|⟨a,z⟩) <;> rfl

/-- The universal table names each slot by itself. -/
def keys (b d q t r : ℕ) : Table b d q t r (Slot b d q t r) where
  seed := .inl
  past k a z := .inr (.inl (k,.inl (a,z)))
  pair k z := .inr (.inl (k,.inr z))
  here a z := .inr (.inr (a,z))

@[simp] theorem read_keys (x : Slot b d q t r) : (keys b d q t r).read x = x := by
  rcases x with z | (⟨k,⟨a,z⟩|z⟩|⟨a,z⟩) <;> rfl
end Table

/-- Route with fixed start, L-end, and *all* positive coordinates specified.
The promise has the source orientation of the finite local steps. -/
def Routed {V : Type*} (G : SimpleGraph V) (R : V → V → Prop) {r : ℕ}
    (x y : V) (pos : Fin r → V) : Prop :=
  ∃ p : SP.Path G r, p.start = x ∧ (∀ z, p.val z.succ = pos z) ∧ R y p.finish

structure Fits {V : Type*} (G : SimpleGraph V) (S : Finset V) {t : ℕ}
    (s : Fin (t+1) → V) : Prop where
  adj : ∀ i : Fin t, G.Adj (s 0) (s i.succ)
  phase : ∀ i : Fin t, s i.succ ∈ S

def NakedOK {V : Type*} (G : SimpleGraph V) (R : V → V → Prop) {t r : ℕ}
    (s : Fin (t+1) → V) (f : NakedSlot t r → V) : Prop :=
  ∀ i, Routed G R (f (.inl ())) (s i.succ) (fun z => f (.inr (i,z)))

structure PairOK {V : Type*} (G : SimpleGraph V) (S : Finset V) (R : V → V → Prop) {q t r : ℕ}
    (s : Fin (t+1) → V) (f : PairSlot q t r → V) : Prop where
  right : ∀ i : Fin t, G.Adj (f (.inl rTooth)) (f (.inl (rRep i)))
  left : Fits G S (fun z => f (.inl (.inr (.inl z))))
  route : ∀ e : Fin t × Arm q, Routed G R (f (.inl (rRep e.1)))
    (dest (fun i => s i.succ) (fun z => f (.inl z)) e.1 e.2) (fun z => f (.inr (e,z)))

structure Partial {V : Type*} (G : SimpleGraph V) (S : Finset V) (R : V → V → Prop)
    (b d q t r : ℕ) where
  tab : Table b d q t r V
  inj : Injective tab.read
  seed : Fits G S tab.seed
  past : ∀ k a, NakedOK G R (tab.left k.castSucc) (tab.past k a)
  pair : ∀ k, PairOK G S R (tab.left k.castSucc) (tab.pair k)
  here : ∀ a, NakedOK G R (tab.left (Fin.last b)) (tab.here a)

/-- Explicit taboo budget for a stage, at the **input** width, including
all layers subsequently discarded. Extra allowance counts coordinate zero of each path. -/
def budget (b d q M r : ℕ) :=
  (2*b+1)*(M+1) + 2*b*q + d + (M*((2+2*q)*b+d))*(r+1)

theorem card_slot (b d q t r : ℕ) : Fintype.card (Slot b d q t r) =
    (2*b+1)*(t+1) + 2*b*q + d + (t*((2+2*q)*b+d))*r := by
  simp [Slot, BlockSlot, PairSlot, NakedSlot, Place, Arm]; ring

namespace Partial
variable {V : Type*} {G : SimpleGraph V} {S : Finset V} {R : V → V → Prop} {b d q t r : ℕ}
variable (P : Partial G S R b d q t r)

def labels : Slot b d q t r ↪ V := ⟨P.tab.read,P.inj⟩
def used : Finset V := univ.map P.labels

theorem mem_used (z) : P.tab.read z ∈ P.used := mem_map.mpr ⟨z,mem_univ _,rfl⟩
theorem card_used : P.used.card ≤ budget b d q t r := by
  rw [used, card_map, card_univ, card_slot, budget]; gcongr; omega

theorem fits (k : Fin (b+1)) : Fits G S (P.tab.left k) := by
  cases k using Fin.cases with
  | zero => exact P.seed
  | succ i => exact (P.pair i).left

def star (k : Fin (b+1)) : Fin (t+1) ↪ V := (Table.leftKey k).trans P.labels
@[simp] theorem star_apply (k : Fin (b+1)) (i) : P.star k i = P.tab.left k i :=
  P.tab.read_leftKey k i

theorem left_used (k : Fin (b+1)) (z) : P.tab.left k z ∈ P.used := by
  rw [← P.tab.read_leftKey k z]; exact P.mem_used _
end Partial

section Packing
variable {V X E : Type*} {K : SimpleGraph V} {W : Finset V} {r : ℕ}

/-- Pack the local labels together with every positive coordinate. Unlike whole
path images, these coordinates are genuinely disjoint even at repeated starts. -/
def pack (lab : X ↪ V) {src : E → V} (T : Trails K r W lab src) : X ⊕ (E × Fin r) ↪ V := by
  let v : E × Fin r → V := fun (e,z) => (T.path e).val z.succ
  have vi : Injective v := by
    rintro ⟨e,i⟩ ⟨f,j⟩ h
    by_cases eq : e = f
    · subst f; exact Prod.ext rfl (Fin.succ_injective _ ((T.path e).val.injective h))
    · exact (T.sep eq i.succ j.succ (Nat.succ_pos _) (Nat.succ_pos _) h).elim
  exact ⟨Sum.elim lab v, lab.injective.sumElim vi
    (fun x ei h => T.off ei.1 ei.2.succ (Nat.succ_pos _) x h.symm)⟩

theorem pack_fresh (lab : X ↪ V) (fresh : ∀ x, lab x ∉ W) {src : E → V}
    (T : Trails K r W lab src) (z) : pack lab T z ∉ W := by
  rcases z with x|⟨e,i⟩
  · exact fresh x
  · exact T.fresh e i.succ (Nat.succ_pos _)

def singletonLab (v : V) : Unit ↪ V := ⟨fun _ => v, fun _ _ _ => Subsingleton.elim ..⟩

end Packing
end
end Erdos571.OddSpine
