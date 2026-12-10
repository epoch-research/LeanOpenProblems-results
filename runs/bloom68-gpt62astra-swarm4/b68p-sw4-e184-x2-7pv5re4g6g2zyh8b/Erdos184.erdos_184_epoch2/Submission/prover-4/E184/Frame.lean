import Submission.E184.Bank

/-! # Local dense-node interface for hierarchical assembly -/

namespace Erdos184.EG

open scoped Classical

variable {V : Type*} [DecidableEq V]

/-- Edges with both ends in `W`. -/
noncomputable def within (E : ESet V) (W : Finset V) : ESet V := E.filter fun e => ∀ v ∈ e, v ∈ W

omit [DecidableEq V] in
@[simp] lemma mem_within {E : ESet V} {W : Finset V} {e : Sym2 V} :
    e ∈ within E W ↔ e ∈ E ∧ ∀ v ∈ e, v ∈ W := Finset.mem_filter

/-- An edge that can be postponed to the final exception step. -/
def Hits (e : Sym2 V) (Z : Finset V) : Prop := ∃ x ∈ e, x ∈ Z

/-- One dense domain is retired. `R` is the next, smaller, active domain; the graph
on it is precisely `within E R`. The bank's available edges may be used later in
reply to the simultaneous matching of its rows.  Everything not already settled and
not an explicit spoke or a child edge has an endpoint in `Z`. -/
structure DenseOut (E : ESet V) (U : Finset V) (level floor C H : ℕ) where
  b : Bank V
  R : Finset V
  Z : Finset V
  paid : ESet V
  level_eq : b.level = level
  floor_le : floor ≤ b.zone.card
  x_sub : b.zone ⊆ U
  r_sub : R ⊆ U
  z_sub : Z ⊆ U
  sep_xr : Disjoint b.zone R
  sep_zr : Disjoint Z R
  cleanup : Z.card ≤ H * (U.card - R.card - Z.card)
  rows_sub : b.rows ⊆ R
  reserve_on : On b.reserve b.zone
  available : b.spokes ∪ b.reserve ⊆ E
  paid_sub : paid ⊆ E
  cost : Cost paid (C * b.zone.card)
  no_reserved : Disjoint paid (b.spokes ∪ b.reserve)
  no_child : Disjoint paid (within E R)
  cover : ∀ e ∈ E, e ∉ paid → e ∉ b.spokes → e ∉ within E R → Hits e Z

end Erdos184.EG
