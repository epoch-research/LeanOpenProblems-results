import Submission.Parameters
import Submission.Sampling
import Submission.Batch
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
Packets are arrays indexed by `Pos i`. A test is a partial specification,
row by row, of all colors that a vertex should use on edges to a packet.
A live test can be realized while forbidding any small set of neighbors
outside its mask.
-/

namespace Mask595
open Set Cardinal

abbrev Test (i : Stage) := Row → Option (Pos i → ℕ)
abbrev Packets (V : Type) (i : Stage) := Row → Pos i → V

def selected {V : Type} {i : Stage} (p : Packets V i) (s : Set Row) : Set V :=
  {v | ∃ x ∈ s, ∃ k, p x k = v}

def layerSet {V : Type} {i : Stage} (p : Packets V i) : Set V :=
  {v | ∃ x k, p x k = v}

lemma selected_sub {V : Type} {i : Stage} (p : Packets V i) (s : Set Row) :
    selected p s ⊆ layerSet p := by
  rintro _ ⟨x, -, k, rfl⟩
  exact ⟨x,k,rfl⟩

def Realizes {V : Type} (G : SimpleGraph V) (c : V → V → ℕ) {i : Stage}
    (p : Packets V i) (q : Test i) (y : V) : Prop :=
  ∀ x w, q x = some w → ∀ k, G.Adj y (p x k) ∧ c (p x k) y = w k

def Live {V : Type} (G : SimpleGraph V) (M : Set V) (R : V → Prop) : Prop :=
  ∀ S : Set V, #S ≤ budget → ∃ y, y ∉ S ∧ R y ∧ ∀ v ∈ S, G.Adj y v → v ∈ M

def CanExtend {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ S A : Set V, #S ≤ budget → A ⊆ S →
    (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, G.Adj x y → G.Adj x z → G.Adj y z → False) →
    ∃ t, t ∉ S ∧ ∀ v ∈ S, G.Adj t v ↔ v ∈ A

/-- The information about one layer used at later stages. The tests in a
library need not be live for every mask: we remember one source per test. -/
structure Layer {V : Type} (G : SimpleGraph V) (c : V → V → ℕ) (i : Stage) where
  p : Packets V i
  C : Row → Set Row
  disj : ∀ a b, a ≠ b → Disjoint (C a) (C b)
  mask : Row → Set V
  keep : Set V
  small : #keep ≤ budget
  keep_layer : layerSet p ⊆ keep
  keep_mask : ∀ a, mask a ⊆ keep
  Q : Set (Test i)
  code : Q ↪ (Pos i → ℕ)
  source : Q → Row
  live : ∀ q : Q, Live G (mask (source q)) (Realizes G c p q.val)
  sampled : ∀ a t, t ∉ keep → (∀ v ∈ keep, G.Adj t v → v ∈ mask a) →
    (∀ x ∈ C a, ∀ k, G.Adj t (p x k)) →
      ∃ q : Q, ∃ x ∈ C a, q.val x = some (fun k ↦ c (p x k) t)

abbrev Prev {V : Type} (G : SimpleGraph V) (c : V → V → ℕ) (i : Stage) :=
  (h : Iio i) → Layer G c h.val

def oldSet {V : Type} {G : SimpleGraph V} {c : V → V → ℕ} {i : Stage} (prev : Prev G c i) : Set V :=
  ⋃ h, (prev h).keep

def hist {V : Type} {G : SimpleGraph V} {c : V → V → ℕ} {i : Stage} (prev : Prev G c i) (a : Row) : Set V :=
  ⋃ h, selected (prev h).p ((prev h).C a)

lemma small_union {V K : Type} (U : K → Set V) (hK : #K ≤ budget) (h : ∀ k, #(U k) ≤ budget) :
    #(⋃ k, U k) ≤ budget :=
  (mk_iUnion_le U).trans ((mul_le_mul' hK (ciSup_le' h)).trans_eq (mul_eq_self budget_inf))

lemma oldSet_small {V : Type} {G : SimpleGraph V} {c : V → V → ℕ} {i : Stage} (prev : Prev G c i) :
    #(oldSet prev) ≤ budget := small_union _ ((mk_set_le _).trans stage_le_budget) (fun h ↦ (prev h).small)

lemma hist_sub_old {V : Type} {G : SimpleGraph V} {c : V → V → ℕ} {i : Stage} (prev : Prev G c i) (a : Row) :
    hist prev a ⊆ oldSet prev := by
  intro v hv
  obtain ⟨h, hh⟩ := mem_iUnion.mp hv
  exact mem_iUnion.mpr ⟨h, (prev h).keep_layer (selected_sub _ _ hh)⟩

/-- Incidence invariants at the new stage. The third field separates packet
positions even between rows; the last field provides all the required replays. -/
structure Fits {V : Type} {G : SimpleGraph V} {c : V → V → ℕ} {i : Stage}
    (prev : Prev G c i) (d : Layer G c i) : Prop where
  masks : ∀ a, d.mask a = layerSet d.p ∪ hist prev a
  fresh : ∀ x k, d.p x k ∉ oldSet prev
  inj : Function.Injective (fun z : Row × Pos i ↦ d.p z.1 z.2)
  indep : ∀ x k x' k', ¬G.Adj (d.p x k) (d.p x' k')
  trace : ∀ x k, (∀ v ∈ oldSet prev, ¬G.Adj (d.p x k) v) ∨
    ∃ (h : Iio i) (q : (prev h).Q), ∀ v ∈ oldSet prev, G.Adj (d.p x k) v → v ∈ (prev h).mask ((prev h).source q)
  replay : ∀ (h : Iio i) (q : (prev h).Q) (x : Row), ∃ k, Realizes G c (prev h).p q.val (d.p x k)

end Mask595
