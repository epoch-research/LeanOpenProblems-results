import Submission.Coordinates
import Submission.Rect

/-! # The random set

The two random tables `τ` and `u` supply translations and extra colors.
The set is then obtained by drawing an independent coin for each *key*,
which may be used at many integers. -/
namespace Erdos66
open Finset Real
noncomputable section

abbrev Node := ℕ × ℕ × ℕ
abbrev Table := Node → ℕ
abbrev Labels := ℕ → ℕ × ℕ

structure Key where
  level : ℕ
  low : ℕ
  high : ℤ
  tags : Labels

namespace Book
variable (B : Book)

def node (a i : ℕ) (x : ℤ) : Node :=
  (a, i, (x % B.moduli (B.inputs a i)).toNat)

def urn (a i : ℕ) (x : ℤ) : Node := (a, i, (x : ZMod (B.D i)).val)

def shiftAt (τ : Table) (a i : ℕ) (x : ℤ) : ZMod (B.D i) :=
  if i ∈ B.live a then (τ (B.node a i x) : ZMod (B.D i)) else 0

def digit (τ : Table) (a i : ℕ) (x : ℤ) : ZMod (B.D i) :=
  (x : ZMod (B.D i)) - B.shiftAt τ a i x

def passes (τ : Table) (a i : ℕ) (x : ℤ) : Prop :=
  B.digit τ a i x ∈ (B.des i).S

def eligible (τ : Table) (a : ℕ) (x : ℤ) : Prop :=
  ∀ i ∈ B.active a, B.passes τ a i x

def tag (τ u : Table) (a i : ℕ) (x : ℤ) : ℕ × ℕ :=
  ((B.des i).c (B.digit τ a i x), u (B.urn a i x) % B.hashes a)

def tags (τ u : Table) (a : ℕ) (x : ℤ) : Labels :=
  fun i ↦ if i ∈ B.active a then B.tag τ u a i x else (0,0)

def key (τ u : Table) (a : ℕ) (x : ℤ) : Key :=
  ⟨a, B.low a x, B.high a x, B.tags τ u a x⟩

def prob (k : Key) : ℝ := rate k.level (B.θ k.level) (B.P k.level * k.high)

open scoped Classical in
def chosen (τ u : Table) (ω : Key → Bool) (a : ℕ) : Finset ℤ :=
  (block a).filter fun x ↦ B.eligible τ a x ∧ ω (B.key τ u a x) = true

def pair (τ : Table) (a b : ℕ) (n x : ℤ) : Prop :=
  B.eligible τ a x ∧ B.eligible τ b (n-x)

def collide (τ : Table) (a b i : ℕ) (n x : ℤ) : Prop :=
  B.digit τ a i x ∈ bad (B.des i).S (B.des i).c
    (B.digit τ a i x + B.digit τ b i (n-x))

def exceptional (τ : Table) (a b : ℕ) (n x : ℤ) : Prop :=
  ∃ i ∈ B.common a b, B.collide τ a b i n x

/-- All possible keys used in a block, or either of its small paddings. -/
def tagSet (a i : ℕ) : Finset (ℕ × ℕ) := (B.des i).labels ×ˢ range (B.hashes a)

open scoped Classical in
def tagSpace (a : ℕ) : Finset Labels :=
  ((B.active a).pi (B.tagSet a)).image fun f i ↦
    if h : i ∈ B.active a then f i h else (0,0)

def hSpace (a : ℕ) : Finset ℤ :=
  (halo a (1/100)).image fun z ↦ z / B.P a

open scoped Classical in
def vertices (a : ℕ) : Finset Key :=
  ((range (B.C a)) ×ˢ B.hSpace a ×ˢ B.tagSpace a).image
    fun v ↦ ⟨a, v.1, v.2.1, v.2.2⟩

open scoped Classical in
def neighborhood (q : Params) (b : ℕ) : Finset ℕ :=
  (range (b+1)).filter fun a ↦ q.Close a b

open scoped Classical in
def verts (q : Params) (b : ℕ) : Finset Key :=
  (neighborhood q b).biUnion B.vertices

def nodes (a : ℕ) : Finset Node := (B.live a).biUnion fun i ↦
  (range (B.moduli (B.inputs a i))).image fun v ↦ (a, i, v)

def urns (a : ℕ) : Finset Node := (B.active a).biUnion fun i ↦
  (range (B.D i)).image fun v ↦ (a, i, v)

def shifts (v : Node) : Law ℕ := Law.uniform (range (B.D v.2.1))
  (nonempty_range_iff.mpr (B.prime _).ne_zero)

def colors (v : Node) : Law ℕ := Law.uniform (range (B.hashes v.1))
  (nonempty_range_iff.mpr (B.pos _).ne')

@[simp] lemma mem_neighborhood {q : Params} {a b : ℕ} :
    a ∈ neighborhood q b ↔ q.Close a b := by
  simp only [neighborhood, mem_filter, mem_range, Nat.lt_succ_iff]
  exact and_iff_right_of_imp fun h ↦ h.1

@[simp] lemma mem_chosen {τ u : Table} {ω : Key → Bool} {a : ℕ} {x : ℤ} :
    x ∈ B.chosen τ u ω a ↔ x ∈ block a ∧ B.eligible τ a x ∧ ω (B.key τ u a x) = true := by
  simp only [chosen, mem_filter]

open scoped Classical in
lemma fits (τ u : Table) (ω : Key → Bool) : Fits (B.chosen τ u ω) :=
  fun _ ↦ filter_subset ..

end Book
end
end Erdos66
