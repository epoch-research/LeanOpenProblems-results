import Submission.Route713.Rect

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Finite interfaces for a one-sided family of fresh rooted lock attachments. -/

open Finset SimpleGraph
namespace Route713

abbrev Lens (V : Type*) := V → V → Finset V → Prop

/-- A robust directed arc leaves a fresh neighbor of `z` that can be joined to `h`
by a lock whose internal vertices avoid the previously occupied set. -/
def Arc {V : Type*} (G : SimpleGraph V) (T : Lens V) (b : ℕ) (h z : V) : Prop :=
  ∀ W : Finset V, W.card ≤ b → ∃ w : V, w ∉ W ∧ G.Adj z w ∧
    ∃ E : Finset V, T h w E ∧ Disjoint E W

section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Eligible booked witnesses for `h,w`, after endpoint avoidance. -/
def commonClean (U : Finset V) (ref : V → Finset V) (h w : V) : Finset V :=
  (U ∩ (G.neighborFinset h ∩ G.neighborFinset w)).filter (fun x => h ∉ ref x ∧ w ∉ ref x)

@[simp] theorem mem_commonClean {U : Finset V} {ref : V → Finset V} {h w x : V} :
    x ∈ commonClean G U ref h w ↔ x ∈ U ∧ G.Adj h x ∧ G.Adj w x ∧ h ∉ ref x ∧ w ∉ ref x := by
  simp only [commonClean, mem_filter, mem_inter, SimpleGraph.mem_neighborFinset]
  tauto

/-- Eligible endpoint rows, before splitting light from heavy witnesses. -/
def ports (M : ℕ) (h : V) : Finset V :=
  univ.filter (fun w => h ≠ w ∧ 2 ≤ Rect.codegree G h w ∧ M^502 ≤ G.degree w)

@[simp] theorem mem_ports {M : ℕ} {h w : V} :
    w ∈ ports G M h ↔ h ≠ w ∧ 2 ≤ Rect.codegree G h w ∧ M^502 ≤ G.degree w := by simp [ports]

def rowMass (M : ℕ) (U : Finset V) (ref : V → Finset V) (h : V) : ℕ :=
  ∑ w ∈ ports G M h, (commonClean G U ref h w).card

/-- The incidences of `R` in the neighborhood of a putative line endpoint. -/
def near (R : Finset V) (z : V) : Finset V := R.filter (G.Adj z)

@[simp] theorem mem_near {R : Finset V} {z w : V} : w ∈ near G R z ↔ w ∈ R ∧ G.Adj z w := by
  simp [near]

/-- The uncleaned ordered repeated wedge mass at a set of strong centers. -/
def repeated (U : Finset V) : ℕ :=
  ∑ h : V, ∑ w ∈ univ.filter (fun w => h ≠ w ∧ 2 ≤ Rect.codegree G h w),
    (U ∩ (G.neighborFinset h ∩ G.neighborFinset w)).card

/-- No assumptions on the actual private pattern, except that one square at a
selected center gives a lock inside the displayed label set. -/
def Supports (U : Finset V) (ref : V → Finset V) (T : Lens V) : Prop :=
  ∀ {h w x y : V}, h ≠ w → x ∈ commonClean G U ref h w → G.Adj h y → G.Adj w y → x ≠ y →
    ∃ E : Finset V, T h w E ∧ E ⊆ insert x (insert y (ref x))

end
end Route713
