import Submission.E571.Physical
import Submission.E571.Socket

/-! Common interfaces for rooted cut flags.  All the patches and enlarged
scaffolds in a fixed prefix are induced subgraphs in its physical role space.
The side experiment embeds an ordinary cut side by replacing just its first
short-leaf label with the last bond interior on the old boundary bond. -/
noncomputable section
open SimpleGraph Function Finset Filter
open scoped Classical
namespace Erdos571.Upper
namespace Kernel
variable (K : Kernel)

def cellSet : Finset K.A := univ.filter K.IsCell

structure Region (I : Finset K.A) : Prop where
  cells : ∀ x ∈ I, K.IsCell x
  conn : (K.D.induce (I : Set K.A)).Connected

abbrev GraphOn (k : ℕ) (S : Set (K.Role k)) := (K.phys k).induce S

/-- Read positions on a possibly restricted scaffold, with membership witnesses
local to the observation. -/
def Obs {X R V : Type*} (S : Set X) (pos : R → X) (P : (R → V) → Prop) (f : S → V) : Prop :=
  ∃ vals, P vals ∧ ∀ r, ∃ x : S, x.val = pos r ∧ f x = vals r

def FlagEvent {V : Type*} (k : ℕ) (I : Finset K.A) (σ : K.A → K.A) (G : SimpleGraph V)
    (m : ℕ) (f : ↥(K.frame k I σ) → V) : Prop :=
  Obs (K.frame k I σ) (fun x : ↥(K.around I) => K.framePos k I σ x) (K.FlagAmple k I G m) f

def FlagRare {β : ℝ} (k : ℕ) (H : HostSeq β) (I : Finset K.A) (σ : K.A → K.A) : Prop :=
  ∃ m : ℕ, H.Rare (K.GraphOn k (K.frame k I σ)) (fun i => K.FlagEvent k I σ (H.G i) m)

/-- A whole ordinary node-induced side, with all short leaves in that side. -/
def side (k : ℕ) (S : Finset K.A) : Set (K.Role k)
  | .inl x => x ∈ S
  | .inr (.inl c) => c.val ∈ S
  | .inr (.inr (e,_)) => ∀ x ∈ e.val, x ∈ S

def sideMap (k : ℕ) (v u : K.A) (x : K.Role k) : K.Role k :=
  if x = K.anchor k v then K.fromEnd k v u ⟨min 1 k, by omega⟩ else x

def extended (k : ℕ) (I : Finset K.A) (σ : K.A → K.A) (S : Finset K.A) (v u : K.A) : Set (K.Role k) :=
  K.frame k I σ ∪ K.sideMap k v u '' K.side k S

def shift (σ : K.A → K.A) (v u : K.A) := Function.update σ v u

structure Growth (I S : Finset K.A) (v u : K.A) : Prop where
  boundary : Boundary K.D S v u
  disj : Disjoint I S
  past : u ∈ I
  first : K.IsCell v

/-- Closure of pins on every path of at most `k` edges lying in the side. -/
def PathClosed (k : ℕ) (S : Finset K.A) (pin : Set (K.Role k)) : Prop :=
  ∀ (j : ℕ), j ≤ k → ∀ p : (Path j).Copy (K.GraphOn k (K.side k S)),
    (p 0).val ∈ pin → (p (Fin.last j)).val ∈ pin → ∀ x, (p x).val ∈ pin

/-- A connected component of free cell centers. Its boundary centers (on the side)
are fixed; every *present* interior of a bond incident to it moves freely. -/
structure Tile (k : ℕ) (S : Finset K.A) (pin : Set (K.Role k)) (J : Finset K.A) : Prop where
  region : K.Region J
  sub : J ⊆ S
  free : ∀ x ∈ J, K.center k x ∉ pin
  fixedBoundary : ∀ x ∈ K.around J, x ∈ S → x ∉ J → K.center k x ∈ pin
  freeMiddle : ∀ (e : K.D.edgeSet) (j : PathTools.Cut k), (∀ x ∈ e.val, x ∈ S) →
    (∃ x ∈ J, x ∈ e.val) → K.middle k e j ∉ pin

end Kernel
end Erdos571.Upper
