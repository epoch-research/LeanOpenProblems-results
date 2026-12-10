import Submission.Chain.Shape

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace SC
open Finset Filter
open scoped Classical
noncomputable section

def Form.Join (P : Form) (x y : ℕ) : Prop := (x,y) ∈ P.edges ∨ (y,x) ∈ P.edges

def Form.Conn (P : Form) : Prop := ∀ S : Finset ℕ, S ⊂ P.verts → S.Nonempty →
  ∃ x ∈ S, ∃ y ∈ P.verts \ S, P.Join x y

def Form.Tree (P : Form) : Prop := P.Valid ∧ P.Conn ∧ P.edges.card + 1 = P.verts.card

/-- An interval of `h` sites starting at `l`, internal to `[a,a+b)`. -/
def Within (a b l h : ℕ) : Prop := a ≤ l ∧ 0 < h ∧ l+h ≤ a+b
abbrev intGuard (k : ℕ) (m : ℕ → ℕ) (a b l h : ℕ) := guard k m l h (decide (a<l)) (decide (l+h<a+b))

def StripFit (W : World) (k : ℕ) (m : ℕ → ℕ) (a b : ℕ) : Prop :=
  ∀ l h, Within a b l h → W.Above (cuts m l h - 1) (wholeEdges k m l h)

def AllSmall (W : World) (G : Seq) (k : ℕ) : Prop :=
  ∀ j, 2 ≤ j → j ≤ k → ∀ o, W.Negl G (pathForm j) o

def Persistent (W : World) (G : Seq) (P : Form) (o : Bool) : Prop :=
  ∀ H, W.Ref H G → ¬ W.Negl H P o

def AnyOcc (P : Form) (H : Host) (b : ℕ) : Prop := ∃ o, Occurs P H o b

def Stripped (k : ℕ) (m : ℕ → ℕ) (l h : ℕ) : Prop :=
  ∀ W G, W.Dense G → W.Bounded G → StripFit W k m l h →
  ∀ b, ∀ᶠ i in W.u.toFilter, AnyOcc (chain k m l h) (G i) b

end
end SC
