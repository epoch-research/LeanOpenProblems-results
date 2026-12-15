import Submission.Motion
import Submission.Flat

/-!
# The twelve projections of a balanced word

Intersecting a label with its position in a superletter gives six base
labels. They occur twice each, in the order
`P₀ P₁ Q₁ Q₀ R₀ R₁ P₁ P₀ Q₀ Q₁ R₁ R₀`.
We keep both the port positions (even) and the midpoints (odd).
-/
namespace EP713
open Finset
open scoped Classical
variable {V : Type}

abbrev Ink := Fin 3 × Bool

def hue (i : ℕ) : Ink :=
  (⟨i/2%3, Nat.mod_lt _ (by decide)⟩, decide ((i/2%2) ≠ i%2))

/-- Position of the L-side input of an arrow, whether this is read
forward or backwards. -/
def entry (a : Ink) (u : Bool) : ℕ :=
  let j := (offset a.1 u).val
  if a.2 = decide (j%2 = 1) then 2*j else 2*j+2

def centerPos (a : Fin 3) (u : Bool) : ℕ := 2 * (offset a u).val + 1

structure Stroke (V : Type) where
  p : ℕ → V
  label : Ink → V

namespace Stroke
variable (s : Stroke V)
noncomputable def colors := (univ : Finset Ink).image s.label
noncomputable def pts := (range 13).image s.p

/-- The orientation of the incidence condition alternates. -/
def Trace (F : Canvas V) : Prop :=
  ∀ i : ℕ, i < 12 → if i % 2 = 0 then F.a (s.p i) (s.label (hue i)) (s.p (i+1))
    else F.a (s.p (i+1)) (s.label (hue i)) (s.p i)

structure Good (F : Canvas V) : Prop where
  trace : s.Trace F
  rank : F.d s.pts = 13

def map (f : V → V) : Stroke V := ⟨f ∘ s.p,f ∘ s.label⟩

def rev : Stroke V := ⟨fun i => s.p (12-i),fun a => s.label (2-a.1,a.2)⟩

@[simp] lemma map_p (f : V → V) (i : ℕ) : (s.map f).p i = f (s.p i) := rfl
@[simp] lemma map_label (f : V → V) (i : Ink) : (s.map f).label i = f (s.label i) := rfl
lemma map_pts (f : V → V) : (s.map f).pts = s.pts.image f := by simp [pts,map,image_image]
lemma map_colors (f : V → V) : (s.map f).colors = s.colors.image f := by simp [colors,map,image_image]
lemma label_mem (a : Ink) : s.label a ∈ s.colors := mem_image.mpr ⟨a,mem_univ _,rfl⟩
lemma p_mem {i : ℕ} (hi : i ≤ 12) : s.p i ∈ s.pts :=
  mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩
end Stroke

/-- Two repeated forks and a third one joining opposite corners. -/
structure Hinged (F : Canvas V) (x u z o v y w a b c e : V) : Prop where
  first : Fork F x a u b z
  second : Fork F o a v b y
  joint : Fork F x c w e y
  rank : F.d {x,u,z,o,v,y,w,c,e} = 9

/-- The six length-two forks, before reindexing. -/
def Puzzle (F : Canvas V) : Prop :=
  ∃ p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 a b c e f g,
    Fork F p0 a p1 b p2 ∧ Fork F p4 c p3 e p2 ∧ Fork F p4 f p5 g p6 ∧
    Fork F p8 a p7 b p6 ∧ Fork F p8 c p9 e p10 ∧ Fork F p12 f p11 g p10 ∧
    F.d {p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12} = 13

end EP713
