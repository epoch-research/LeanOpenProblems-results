import Submission.StarWindowReturnHistory
import Submission.StarWindowAtomCounting

/-!
# Literal frozen returned families and exact finite edge ownership

`ReturnPair` is a table of two actual original labels with finite adjacency
and exclusion tests. Its path is computed by the literal two-spoke constructor.
A frozen family consists only of an injective list of original atom owners and
such optional tables. It contains no path-existence, routing, load, coloring,
or host-assembly field. Global fresh-edge disjointness is a separate finite
predicate, discharged by return histories; from it original ownership gives
disjointness of the entire physical paths.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph
open scoped BigOperators Classical
noncomputable section
namespace StarWindowReturn
open StarWindowAtom StarWindowColor
variable {V I H : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] [DecidableEq H]
variable {G : SimpleGraph V} {S : Finset V} {home : V → Option H}

/-- Actual returned labels. Excluding the other ORIGINAL port is explicit. -/
structure ReturnPair (G : SimpleGraph V) (S : Finset V) (home : V → Option H) (a : Shape V) where
  left : V
  right : V
  left_adj : G.Adj a.left left
  right_adj : G.Adj a.right right
  left_unselected : left ∉ S
  right_unselected : right ∉ S
  left_other : left ≠ a.right
  right_other : right ≠ a.left
  distinct : left ≠ right
  left_cross : home a.left ≠ home left
  right_cross : home a.right ≠ home right

namespace ReturnPair
variable {a : Shape V}
def extension (R : ReturnPair G S home a) (ha : a.Valid G S) : ExtendedAtom (G := G) (S := S) home a :=
  doubleExtension home a ha R.left_adj R.right_adj R.left_unselected R.right_unselected
    R.left_other R.right_other R.distinct R.left_cross R.right_cross

def endpoints (R : ReturnPair G S home a) : Finset V := {R.left, R.right}

def edges (R : ReturnPair G S home a) : Finset (Sym2 V) := {s(a.left, R.left), s(a.right, R.right)}

lemma ports_disjoint (R : ReturnPair G S home a) : Disjoint a.ports R.endpoints := by
  simp [Shape.ports, endpoints, R.left_adj.ne.symm, R.right_adj.ne.symm, R.left_other, R.right_other]

lemma support_eq (R : ReturnPair G S home a) (ha : a.Valid G S) :
    (R.extension ha).path.support = a.centers ∪ a.ports ∪ R.endpoints := by
  change (doubleWalk a ha R.left_adj R.right_adj).support.toFinset = _
  rw [doubleWalk_support]
  ext x
  simp only [List.mem_toFinset, List.mem_cons, List.mem_append, List.mem_singleton,
    Finset.mem_union, endpoints, Finset.mem_insert, Finset.mem_singleton]
  have hh := congrArg (fun T : Finset V => x ∈ T) a.vertices_toFinset
  simp only [List.mem_toFinset, Finset.mem_union] at hh
  rw [hh]
  tauto
end ReturnPair

/-- Frozen data, not an existence assumption: literal original atom IDs and
optional actual return-label tables. Paths and finite edge sets are computed. -/
structure Frozen (P : Partition G S) (home : V → Option H) (I : Type*) where
  atom : I → P.atoms
  injective : Function.Injective atom
  returns : (i : I) → Option (ReturnPair G S home (atom i).val)

namespace Frozen
variable {P : Partition G S} (F : Frozen P home I)

def extension (i : I) : ExtendedAtom (G := G) (S := S) home (F.atom i).val :=
  match F.returns i with
  | none => internalExtension home (F.atom i).val (P.valid _ (F.atom i).property)
  | some R => R.extension (P.valid _ (F.atom i).property)

def paths (i : I) : PhysicalPath G := (F.extension i).path

def returned (i : I) : Finset V := match F.returns i with
  | none => ∅
  | some R => R.endpoints

def oldInteriors (i : I) : Finset V := if (F.returns i).isSome then (F.atom i).val.ports else ∅

def fresh (i : I) : Finset (Sym2 V) := (F.extension i).fresh

def Fresh : Prop := Pairwise fun i j => Disjoint (F.fresh i) (F.fresh j)

lemma endpoints_eq (i : I) : (F.paths i).endpoints =
    (if (F.returns i).isSome then ∅ else (F.atom i).val.ports) ∪ F.returned i := by
  cases hr : F.returns i <;> simp [paths, extension, hr, returned, internalExtension,
    ReturnPair.extension, doubleExtension, PhysicalPath.endpoints, ReturnPair.endpoints, Shape.ports]

lemma support_eq (i : I) : (F.paths i).support =
    (F.atom i).val.centers ∪ (F.atom i).val.ports ∪ F.returned i := by
  cases hr : F.returns i with
  | none =>
    change (F.extension i).path.support = _
    rw [extension, hr]
    simpa [internalExtension, PhysicalPath.support, returned, hr] using (F.atom i).val.vertices_toFinset
  | some R => simpa [paths, extension, hr, returned] using R.support_eq (P.valid _ (F.atom i).property)

lemma support_roles (i : I) : (F.paths i).support =
    (F.atom i).val.centers ∪ F.oldInteriors i ∪ (F.paths i).endpoints := by
  rw [F.support_eq, F.endpoints_eq]
  cases hr : F.returns i <;> simp [oldInteriors, returned, hr, Finset.union_assoc]

lemma oldInteriors_disjoint_endpoints (i : I) : Disjoint (F.oldInteriors i) (F.paths i).endpoints := by
  rw [F.endpoints_eq]
  cases hr : F.returns i with
  | none => simp [oldInteriors, returned, hr]
  | some R => simpa [oldInteriors, returned, hr] using R.ports_disjoint

lemma endpoints_unselected (i : I) : Disjoint (F.paths i).endpoints S := (F.extension i).endpoints_unselected

lemma returned_unselected (i : I) : Disjoint (F.returned i) S := by
  apply (F.endpoints_unselected i).mono_left
  rw [F.endpoints_eq]
  exact Finset.subset_union_right

lemma oldInteriors_unselected (i : I) : Disjoint (F.oldInteriors i) S := by
  apply ((F.atom i).val.ports_unselected (P.valid _ (F.atom i).property)).mono_left
  unfold oldInteriors
  split_ifs <;> simp

lemma support_card_le_six (i : I) : (F.paths i).support.card ≤ 6 :=
  (List.toFinset_card_le _).trans (F.extension i).vertices_bound

lemma original_mem_edges (i : I) {e : Sym2 V} (he : e ∈ (F.atom i).val.edges) :
    e ∈ (F.paths i).walk.edges := (F.extension i).original_edges_retained he

/-- Global physical edge disjointness follows from original partition ownership
and the literal fresh-edge table, not an assumed routing theorem. -/
theorem edge_disjoint (hf : F.Fresh) : Pairwise fun i j =>
    Disjoint (F.paths i).walk.edges.toFinset (F.paths j).walk.edges.toFinset := by
  intro i j hij
  change Disjoint (F.extension i).path.walk.edges.toFinset (F.extension j).path.walk.edges.toFinset
  rw [(F.extension i).edges_exact, (F.extension j).edges_exact]
  apply Finset.disjoint_union_left.mpr
  constructor
  · apply Finset.disjoint_union_right.mpr
    constructor
    · exact P.disjoint (F.atom i).property (F.atom j).property
        (fun h => hij (F.injective (Subtype.ext h)))
    · apply (F.extension j).fresh_disjoint_original.symm.mono_left
      intro e he
      exact (mem_originalEdges G S e).mpr ⟨(F.atom i).val.edge_original (P.valid _ (F.atom i).property) he,
        (F.atom i).val.edge_meets_selected (P.valid _ (F.atom i).property) he⟩
  · apply Finset.disjoint_union_right.mpr
    constructor
    · apply (F.extension i).fresh_disjoint_original.mono_right
      intro e he
      exact (mem_originalEdges G S e).mpr ⟨(F.atom j).val.edge_original (P.valid _ (F.atom j).property) he,
        (F.atom j).val.edge_meets_selected (P.valid _ (F.atom j).property) he⟩
    · exact hf hij

/-- Every ORIGINAL selected-star edge in the frozen sublist is retained, and
NO fresh edge enters the original selected-star ledger. -/
lemma original_ownership (e : Sym2 V) (he : e ∈ originalEdges G S) (i : I) :
    e ∈ (F.paths i).walk.edges ↔ e ∈ (F.atom i).val.edges := by
  rw [← List.mem_toFinset, show (F.paths i).walk.edges.toFinset =
    (F.atom i).val.edges ∪ F.fresh i from (F.extension i).edges_exact, Finset.mem_union]
  have hn : e ∉ F.fresh i := fun hm => Finset.disjoint_left.mp (F.extension i).fresh_disjoint_original hm he
  simp [hn]

/-- Literal finite occurrence counts for the complete frozen lists. -/
def endpointCount (D : Finset I) (v : V) : ℕ := (D.filter fun i => v ∈ (F.paths i).endpoints).card

def returnedCount (D : Finset I) (v : V) : ℕ := (D.filter fun i => v ∈ F.returned i).card

def interiorCount (D : Finset I) (v : V) : ℕ := (D.filter fun i => v ∈ F.oldInteriors i).card

def vertexCount (D : Finset I) (v : V) : ℕ := (D.filter fun i => v ∈ (F.paths i).support).card

lemma vertexCount_le_roles (D : Finset I) (v : V) : F.vertexCount D v ≤
    P.centerCount F.atom D v + F.interiorCount D v + F.endpointCount D v := by
  have hs : D.filter (fun i => v ∈ (F.paths i).support) ⊆
      (D.filter fun i => v ∈ (F.atom i).val.centers) ∪
        (D.filter fun i => v ∈ F.oldInteriors i) ∪ (D.filter fun i => v ∈ (F.paths i).endpoints) := by
    intro i hi
    obtain ⟨hiD, hv⟩ := Finset.mem_filter.mp hi
    rw [F.support_roles, Finset.mem_union, Finset.mem_union] at hv
    simpa only [Finset.mem_union, Finset.mem_filter, hiD, true_and] using hv
  exact (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))

lemma interiorCount_le_ports (D : Finset I) (v : V) :
    F.interiorCount D v ≤ P.portCount F.atom D v := by
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hiD, hv⟩ := Finset.mem_filter.mp hi
  refine Finset.mem_filter.mpr ⟨hiD, ?_⟩
  unfold oldInteriors at hv
  split_ifs at hv with h
  · exact hv
  · simpa using hv

lemma vertexCount_selected (D : Finset I) {v : V} (hv : v ∈ S) :
    F.vertexCount D v = P.centerCount F.atom D v := by
  unfold vertexCount Partition.centerCount
  congr 1
  ext i
  simp only [Finset.mem_filter, F.support_roles, Finset.mem_union]
  have ho : v ∉ F.oldInteriors i := fun h => Finset.disjoint_left.mp (F.oldInteriors_unselected i) h hv
  have he : v ∉ (F.paths i).endpoints := fun h => Finset.disjoint_left.mp (F.endpoints_unselected i) h hv
  simp [ho, he]
end Frozen
end StarWindowReturn
