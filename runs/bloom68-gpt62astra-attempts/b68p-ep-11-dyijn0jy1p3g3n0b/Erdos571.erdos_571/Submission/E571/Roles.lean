import Submission.E571.Kernel
import Submission.E571.PathLight

/-! Physical labels for a subdivided kernel and its patches.  A kernel node always
has a `center` role. At an internal node its short rooted leaf is a separate role;
at a terminal the root is the center itself. Interior positions on bonds are
oriented using a representative of the unordered edge. -/
noncomputable section
open SimpleGraph Function Finset
open scoped Classical
namespace Erdos571.Upper

/-- The avoidance form of a large clean packing of a pattern at a root tuple. -/
def Ample {P R V : Type*} (T : SimpleGraph P) (pos : R → P) (G : SimpleGraph V) (a : ℕ)
    (vals : R → V) : Prop := ∀ ban : Finset V, ban.card ≤ a → ∃ f : T.Copy G,
    (∀ r, f (pos r) = vals r) ∧ ∀ x, x ∉ Set.range pos → f x ∉ ban

namespace Kernel
variable (K : Kernel) (k : ℕ)
abbrev Role := K.A ⊕ ({x : K.A // K.IsCell x} ⊕ (K.D.edgeSet × PathTools.Cut k))
abbrev center (x : K.A) : K.Role k := .inl x
abbrev short (x : {v : K.A // K.IsCell v}) : K.Role k := .inr (.inl x)
abbrev middle (e : K.D.edgeSet) (j : PathTools.Cut k) : K.Role k := .inr (.inr (e,j))

def anchor (x : K.A) : K.Role k := if h : K.IsCell x then K.short k ⟨x,h⟩ else K.center k x

def atBond (e : K.D.edgeSet) (i : Fin (k+1)) : K.Role k :=
  if h : i = 0 then K.center k e.val.out.1 else
  if h' : i = Fin.last k then K.center k e.val.out.2 else K.middle k e ⟨i,h,h'⟩

/-- Reach position `i` starting at `x` on the bond to `y` (use only on adjacent pairs). -/
def fromEnd (x y : K.A) (i : Fin (k+1)) : K.Role k :=
  if h : K.D.Adj x y then
    let e : K.D.edgeSet := ⟨s(x,y), h⟩
    K.atBond k e (if e.val.out.1 = x then i else i.rev)
  else K.center k x

def phys : SimpleGraph (K.Role k) :=
  (⨆ c : {v // K.IsCell v}, SimpleGraph.fromEdgeSet {s(K.center k c, K.short k c)}) ⊔
  (⨆ e : K.D.edgeSet, (Path k).map (K.atBond k e))

/-- Nodes in, or just outside, a nonempty set of cells. -/
def around (I : Finset K.A) : Finset K.A := I ∪ univ.filter (fun x => ∃ y ∈ I, K.D.Adj x y)

def body (I : Finset K.A) : Set (K.Role k)
  | .inl x => x ∈ K.around I
  | .inr (.inl c) => c.val ∈ I
  | .inr (.inr (e,_)) => ∃ x ∈ I, x ∈ e.val

/-- `σ x = x` means the short-root position stays at its ordinary leaf;
otherwise it is projected onto the first step from `x` toward `σ x`. -/
structure Decoration (I : Finset K.A) (σ : K.A → K.A) : Prop where
  internal (x) : σ x ≠ x → x ∈ I ∧ σ x ∈ I ∧ K.D.Adj x (σ x)
  no_pair (x) : σ x ≠ x → σ (σ x) ≠ x

def frame (I : Finset K.A) (σ : K.A → K.A) : Set (K.Role k) :=
  fun v => v ∈ K.body k I ∧ match v with | .inr (.inl c) => σ c.val = c.val | _ => True

def flagPos (I : Finset K.A) (x : K.A) : K.Role k :=
  if x ∈ I then K.anchor k x else K.center k x

def framePos (I : Finset K.A) (σ : K.A → K.A) (x : K.A) : K.Role k :=
  if x ∈ I then (if σ x = x then K.anchor k x else K.fromEnd k x (σ x) ⟨min 1 k, by omega⟩)
  else K.center k x

theorem flagPos_mem {I : Finset K.A} (x : ↥(K.around I)) : K.flagPos k I x ∈ K.body k I := by
  by_cases h : x.val ∈ I <;> simp only [flagPos, h, if_true, if_false]
  · by_cases hc : K.IsCell x
    · rw [anchor, dif_pos hc]; exact h
    · rw [anchor, dif_neg hc]; exact x.prop
  · exact x.prop

def flagRoot (I : Finset K.A) (x : ↥(K.around I)) : ↥(K.body k I) := ⟨_, K.flagPos_mem k x⟩

def FlagAmple {V : Type*} (I : Finset K.A) (G : SimpleGraph V) (m : ℕ)
    (v : ↥(K.around I) → V) := Ample ((K.phys k).induce (K.body k I)) (K.flagRoot k I) G m v

def FullAmple {V : Type*} (G : SimpleGraph V) (m : ℕ) (v : K.A → V) :=
  Ample (K.phys k) (K.anchor k) G m v

end Kernel
end Erdos571.Upper
