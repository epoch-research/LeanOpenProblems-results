import FormalConjecturesUtil

/-! Common types for the minority retirement step. -/
open SimpleGraph Finset
namespace Erdos184.Retire
open scoped Classical
variable {V I : Type*}
section Supplies
variable [Fintype V] [Fintype I]

/-- The original edges whose two endpoints lie in A and have unordered label pair q. -/
noncomputable def fiber (G : SimpleGraph V) (A : Finset V) (label : V → I) (q : Sym2 I) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦ (∀ x ∈ e, x ∈ A) ∧ e.map label = q

/-- Supplies and global endpoint budgets for the quotient edges. -/
structure Ports (G : SimpleGraph V) (D : I → Finset V) (label : V → I)
    (A R : Finset V) (K E : ℕ) where
  pool : Sym2 I → Finset (Sym2 V)
  cap : ∀ q, ¬ q.IsDiag → min K (fiber G A label q).card ≤ (pool q).card
  spec : ∀ q, ∀ e ∈ pool q, e ∈ G.edgeSet ∧ e.map label = q ∧
    ∀ x ∈ e, x ∉ A ∧ x ∉ R ∧ x ∈ D (label x)
  load : ∀ x : V, ((univ.biUnion pool).filter (fun e ↦ x ∈ e)).card ≤ E

end Supplies

/-- A return itinerary before the within-block connectors are installed, from x to y. -/
structure Route (G : SimpleGraph V) (D : I → Finset V) (label : V → I)
    (A R : Finset V) (x y : V) where
  k : ℕ
  box : Fin (k+1) → I
  box_inj : Function.Injective box
  start : x ∈ D (box 0)
  stop : y ∈ D (box (Fin.last k))
  src : Fin k → V
  dst : Fin k → V
  adj : ∀ j, G.Adj (src j) (dst j)
  src_mem : ∀ j, src j ∈ D (box j.castSucc)
  dst_mem : ∀ j, dst j ∈ D (box j.succ)
  src_out : ∀ j, src j ∉ A ∧ src j ∉ R
  dst_out : ∀ j, dst j ∉ A ∧ dst j ∉ R

variable {G : SimpleGraph V} {D : I → Finset V} {label : V → I} {A R : Finset V}
variable {x y : V}
namespace Route
variable (d : Route G D label A R x y)
def entry (j : Fin (d.k + 1)) : V := Fin.cases x d.dst j
def exitPort (j : Fin (d.k + 1)) : V := Fin.lastCases y d.src j
def edge (j : Fin d.k) : Sym2 V := s(d.src j, d.dst j)
@[simp] lemma entry_zero : d.entry 0 = x := rfl
@[simp] lemma entry_succ (j) : d.entry j.succ = d.dst j := by simp [entry]
@[simp] lemma exitPort_last : d.exitPort (Fin.last d.k) = y := by simp [exitPort]
@[simp] lemma exitPort_castSucc (j) : d.exitPort j.castSucc = d.src j := by simp [exitPort]
lemma entry_mem (j) : d.entry j ∈ D (d.box j) := Fin.cases d.start (fun i ↦ by simpa using d.dst_mem i) j
lemma exitPort_mem (j) : d.exitPort j ∈ D (d.box j) := by
  exact Fin.lastCases (by simpa using d.stop) (fun i ↦ by simpa using d.src_mem i) j
end Route
end Erdos184.Retire
