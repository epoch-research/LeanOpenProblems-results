import Submission.LinkSystem

/-!
# A strip of an anchored caterpillar

A strip has `r+1` anchored states in order and `c` naked terminal arms at each of its
first `r` states. Each row and each link has `t` layers. Adjacent strips glue at the
shared final/initial state, including its hub and its `t` ordered leaves.
-/

namespace Erdos571.Spine

open SimpleGraph Erdos571.SP Finset Function

structure Fan (V : Type*) (m : ℕ) where
  hub : V
  leaf : Fin m ↪ V
  hub_ne : ∀ l, hub ≠ leaf l

namespace Fan
variable {V : Type*} {m : ℕ} (S : Fan V m)
def pick {t : ℕ} (f : Fin t ↪ Fin m) : Fan V t where
  hub := S.hub
  leaf := f.trans S.leaf
  hub_ne := fun _ => S.hub_ne _

noncomputable def verts : Finset V := by classical exact insert S.hub (univ.image S.leaf)

def fits (G : SimpleGraph V) : Prop := ∀ l, G.Adj S.hub (S.leaf l)

def onSide (col : V → Bool) (b : Bool) : Prop := ∀ l, col (S.leaf l) = b
end Fan

inductive Node (r c t : ℕ)
  | hub : Fin (r+1) → Node r c t
  | main : Fin (r+1) → Fin t → Node r c t
  | tip : Fin r → Fin c → Node r c t
  deriving DecidableEq, Fintype

inductive Link (r c t : ℕ)
  | spine : Fin r → Fin t → Link r c t
  | arm : Fin r → Fin c → Fin t → Link r c t
  deriving DecidableEq, Fintype

namespace Link
variable {r c t : ℕ}
def src : Link r c t → Node r c t
  | .spine i l | .arm i _ l => .main i.castSucc l
def dst : Link r c t → Node r c t
  | .spine i l => .main i.succ l
  | .arm i d _ => .tip i d
end Link

structure Strip {V : Type*} (G : SimpleGraph V) (k r c t : ℕ) where
  g : Node r c t ↪ V
  adj : ∀ i l, G.Adj (g (.hub i)) (g (.main i l))
  paths : LinkSystem G g Link.src Link.dst k

namespace Strip
variable {V : Type*} {G : SimpleGraph V} {k r c t : ℕ} (P : Strip G k r c t)

def state (i : Fin (r+1)) : Fan V t where
  hub := P.g (.hub i)
  leaf := ⟨fun l=>P.g (.main i l), fun l m h=>by simpa using P.g.injective h⟩
  hub_ne := fun _ h => by cases P.g.injective h

noncomputable def verts : Finset V := by
  classical exact univ.image P.g ∪ univ.biUnion (fun e => (P.paths.path e).inside)

end Strip

/-- Input/output contract for a finite transition, before deciding which `t` output
layers will survive later thinning. All links are actual paths in `G`.
`W` is a forbidden set of old vertices, disjoint from the input state. -/
def Offers {V : Type*} (G : SimpleGraph V) (k r c t : ℕ) {m m' : ℕ}
    (A : Fan V m) (B : Fan V m') (W : Finset V) : Prop :=
  ∀ f : Fin t ↪ Fin m', ∃ (g : Fin t ↪ Fin m) (P : Strip G k r c t),
    P.state 0 = A.pick g ∧ P.state (Fin.last r) = B.pick f ∧ Disjoint P.verts W ∧
    ∀ v ∈ P.verts, v ∈ B.verts → v ∈ (B.pick f).verts

end Erdos571.Spine
