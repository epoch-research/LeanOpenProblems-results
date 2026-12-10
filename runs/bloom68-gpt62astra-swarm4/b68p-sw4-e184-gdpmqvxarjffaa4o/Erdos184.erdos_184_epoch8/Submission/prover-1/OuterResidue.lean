import Submission.Kernel
import Submission.CutDefs
import Submission.OuterNumbers
import Submission.NearNumbers

/-!
# The inner edge ledger at an outer node

Both routing phases use edges supported on `X ⊆ D`. Only the multiset
partition requires that the phases be disjoint; the degree bounds charge the
phases separately, even if an edge occurs in both. All finiteness assumptions
are on the vertex and edge *sets*, not on the ambient type.
-/

namespace EG.OuterResidue
open Finset SimpleGraph

variable {V : Type*} [DecidableEq V]

/-- The ambient graph of an unoriented edge ledger. -/
abbrev graph (E : Finset (Sym2 V)) : SimpleGraph V := fromEdgeSet (E : Set (Sym2 V))

/-- Endpoint support only; simplicity and membership in the host are separate. -/
abbrev Supported (X : Finset V) (U : Finset (Sym2 V)) : Prop := ∀ e ∈ U, ∀ v ∈ e, v ∈ X

/-- Restrict an edge ledger to edges with both endpoints in `D`. The test is
computable on the two endpoints, even if `V` is infinite. -/
def inside (E : Finset (Sym2 V)) (D : Finset V) : Finset (Sym2 V) :=
  letI : DecidablePred (fun e : Sym2 V ↦ ∀ v ∈ e, v ∈ D) := fun e ↦
    decidable_of_iff (e.toFinset ⊆ D) (by simp only [subset_iff, Sym2.mem_toFinset])
  E.filter fun e ↦ ∀ v ∈ e, v ∈ D

/-- Edges left for the child on `D` after both phases. -/
def dE (E : Finset (Sym2 V)) (D : Finset V) (U0 U1 : Finset (Sym2 V)) : Finset (Sym2 V) :=
  inside E D \ (U0 ∪ U1)

/-- Definitionally `RouteBatch.edgeDegree`, so the routers' bounds can be passed unchanged. -/
def incid (U : Finset (Sym2 V)) (x : V) : ℕ := (U.filter fun e ↦ x ∈ e).card

variable {S X D C : Finset V} {E U U0 U1 : Finset (Sym2 V)} {x y : V}

@[simp] theorem mem_inside {e : Sym2 V} : e ∈ inside E D ↔ e ∈ E ∧ ∀ v ∈ e, v ∈ D := by
  simp only [inside, mem_filter]

/-- Pair form for identifying `inside` with another induced-edge ledger. -/
theorem mk_mem_inside : s(x,y) ∈ inside E D ↔ s(x,y) ∈ E ∧ x ∈ D ∧ y ∈ D := by
  rw [mem_inside, Sym2.forall_mem_pair]

/-- The right side is the ladder's `inducedEdges (graph E) D`. Thus a node
constructed on `fromEdgeSet ↑E` can use its original reservoir directly. -/
theorem inside_eq_induced (hE : On S E) :
    inside E D = D.sym2.filter (· ∈ (graph E).edgeSet) := by
  ext e
  simp only [mem_inside, mem_filter, mem_sym2_iff, graph, edgeSet_fromEdgeSet,
    Set.mem_sdiff, mem_coe, Sym2.mem_diagSet]
  exact ⟨fun ⟨he, hv⟩ ↦ ⟨hv, he, (hE e he).1⟩, fun ⟨hv, he, _⟩ ↦ ⟨he, hv⟩⟩

theorem inside_subset : inside E D ⊆ E := fun _ he ↦ (mem_inside.mp he).1

theorem subset_inside (hU : U ⊆ E) (hD : Supported D U) : U ⊆ inside E D :=
  fun e he ↦ mem_inside.mpr ⟨hU he, hD e he⟩

theorem inside_mono (hXD : X ⊆ D) : inside E X ⊆ inside E D :=
  subset_inside inside_subset (fun _ he _ hv ↦ hXD ((mem_inside.mp he).2 _ hv))

theorem on_inside (hE : On S E) : On D (inside E D) := fun e he ↦
  ⟨(hE e (inside_subset he)).1, (mem_inside.mp he).2⟩

theorem on_dE (hE : On S E) : On D (dE E D U0 U1) :=
  fun e he ↦ on_inside hE e (mem_sdiff.mp he).1

/-- In the induced ledger, adjacency agrees with the host between vertices of `D`. -/
theorem adj_inside (hx : x ∈ D) (hy : y ∈ D) :
    (graph (inside E D)).Adj x y ↔ (graph E).Adj x y := by
  simp only [graph, fromEdgeSet_adj, mem_coe, mk_mem_inside, hx, hy, and_self, and_true]

theorem degreeOn_inside (hCD : C ⊆ D) (hx : x ∈ D) :
    degreeOn (graph (inside E D)) C x = degreeOn (graph E) C x :=
  congrArg card (filter_congr fun _ hy ↦ adj_inside hx (hCD hy))

theorem adj_sdiff : (graph (E \ U)).Adj x y ↔ (graph E).Adj x y ∧ s(x,y) ∉ U := by
  simp only [graph, fromEdgeSet_adj, mem_coe, mem_sdiff]
  tauto

private theorem adj_sdiff_or (h : (graph E).Adj x y) :
    (graph (E \ U)).Adj x y ∨ (graph U).Adj x y := by
  by_cases hu : s(x,y) ∈ U
  · exact Or.inr ⟨hu, h.2⟩
  · exact Or.inl (adj_sdiff.mpr ⟨h, hu⟩)

/-- Outside `X`, restriction to `D` and deletion of the two used sets together
preserve the entire neighbor finset in `D`, hence the degree. -/
theorem degreeOn_dE_outside (h0 : Supported X U0) (h1 : Supported X U1) (hx : x ∈ D \ X) :
    degreeOn (graph (dE E D U0 U1)) D x = degreeOn (graph E) D x := by
  obtain ⟨hxD, hxX⟩ := mem_sdiff.mp hx
  apply congrArg card (filter_congr ?_)
  intro y hy
  have hnot : s(x,y) ∉ U0 ∪ U1 := by
    intro he
    rcases mem_union.mp he with h | h
    · exact hxX (h0 _ h x (Sym2.mem_mk_left ..))
    · exact hxX (h1 _ h x (Sym2.mem_mk_left ..))
  simp only [dE, adj_sdiff, adj_inside hxD hy, hnot, not_false_eq_true, and_true]

/-- A neighbor charged in `C` determines its incident unordered edge injectively. -/
theorem degreeOn_le_incid (U : Finset (Sym2 V)) (C : Finset V) (x : V) :
    degreeOn (graph U) C x ≤ incid U x := by
  apply card_le_card_of_injOn (fun y ↦ s(x,y))
  · intro y hy
    exact mem_filter.mpr ⟨(fromEdgeSet_adj _ |>.mp (mem_filter.mp hy).2).1, Sym2.mem_mk_left ..⟩
  · intro y _ v _ he
    exact Sym2.congr_right.mp he

theorem incid_union_le (U0 U1 : Finset (Sym2 V)) (x : V) :
    incid (U0 ∪ U1) x ≤ incid U0 x + incid U1 x := by
  rw [incid, filter_union]
  exact card_union_le _ _

/-- A single deletion loses at most the number of used edges incident to `x`. -/
theorem degreeOn_sdiff_le_add (E U : Finset (Sym2 V)) (C : Finset V) (x : V) :
    degreeOn (graph E) C x ≤ degreeOn (graph (E \ U)) C x + incid U x := by
  have hsub : C.filter ((graph E).Adj x) ⊆
      C.filter ((graph (E \ U)).Adj x) ∪ C.filter ((graph U).Adj x) := by
    intro y hy
    obtain ⟨hyC, hxy⟩ := mem_filter.mp hy
    rcases adj_sdiff_or (U := U) hxy with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hyC, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hyC, h⟩)
  exact (card_le_card hsub).trans <| (card_union_le _ _).trans <|
    Nat.add_le_add_left (degreeOn_le_incid U C x) _

/-- Charge loss from the original inner degree to the *two individual* phase
loads. No disjointness or support hypotheses on the two used sets are needed. -/
theorem degreeOn_inner_le (hXD : X ⊆ D) (hx : x ∈ X) :
    degreeOn (graph E) X x ≤ degreeOn (graph (dE E D U0 U1)) D x + incid U0 x + incid U1 x := by
  calc
    _ ≤ degreeOn (graph E) D x := card_le_card (filter_subset_filter _ hXD)
    _ = degreeOn (graph (inside E D)) D x := (degreeOn_inside (Subset.refl D) (hXD hx)).symm
    _ ≤ degreeOn (graph (dE E D U0 U1)) D x + incid (U0 ∪ U1) x :=
      degreeOn_sdiff_le_add _ _ _ _
    _ ≤ _ := by rw [Nat.add_assoc]; exact Nat.add_le_add_left (incid_union_le _ _ _) _

/-- The denominator-cleared minimum degree required of the child. The two degree
premises have the form of the ladder's `inner_degree` and `outer_degree`;
the two global load bounds have the form returned by the routers. -/
theorem retained_degree {n z m : ℕ} (h : OuterNumbers.Hyp n z m) (hXD : X ⊆ D)
    (h0 : Supported X U0) (h1 : Supported X U1)
    (hinner : ∀ x ∈ X, n ≤ z * degreeOn (graph E) X x)
    (houter : ∀ x ∈ D, n ≤ z^200 * degreeOn (graph E) D x)
    (b0 : ∀ x, incid U0 x ≤ 2 * OuterNumbers.Λ n z + OuterNumbers.R n z)
    (b1 : ∀ x, incid U1 x ≤ 2 * OuterNumbers.Λ n z + OuterNumbers.R n z) :
    ∀ x ∈ D, n ≤ z^200 * degreeOn (graph (dE E D U0 U1)) D x := by
  intro x hxD
  by_cases hx : x ∈ X
  · apply (h.residual_degree (hinner x hx) (OuterNumbers.double_degree (b0 x) (b1 x))).trans
    apply Nat.mul_le_mul_left
    apply Nat.sub_le_of_le_add
    rw [← Nat.add_assoc]
    exact degreeOn_inner_le hXD hx
  · rw [degreeOn_dE_outside h0 h1 (mem_sdiff.mpr ⟨hxD, hx⟩)]
    exact houter x hxD

/-- Deleting `U` loses at most `b` edges per vertex on the smaller shore of
every cut. In particular `4b ≤ d |C|` (so also the margin `8b ≤ d |C|`)
suffices to keep density `d/2`. No positivity or nonemptiness premise. -/
theorem cutDense_sdiff {d : ℝ} {b : ℕ} (hdense : CutDense (graph E) C d)
    (hdeg : ∀ v ∈ C, incid U v ≤ b) (hsmall : 4 * (b : ℝ) ≤ d * C.card) :
    CutDense (graph (E \ U)) C (d/2) := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · intro A hA
    simp [subset_empty.mp hA, cut]
  · have hd : 0 ≤ d := nonneg_of_mul_nonneg_left ((by positivity : (0 : ℝ) ≤ 4*b).trans hsmall)
        (Nat.cast_pos.mpr hC.card_pos)
    exact NearNumbers.cutDense_half_of_cover (graph E) (graph (E \ U)) (graph U) hdense hd
      (fun _ _ _ _ hxy ↦ adj_sdiff_or hxy)
      (fun v hv ↦ (degreeOn_le_incid U C v).trans (hdeg v hv)) hsmall

/-- The same cut retention for the actual first-phase reservoir `inside E D \ U`.
Restriction does not change any cut with both shores inside `D`. -/
theorem cutDense_inside_sdiff {d : ℝ} {b : ℕ} (hCD : C ⊆ D) (hdense : CutDense (graph E) C d)
    (hdeg : ∀ v ∈ C, incid U v ≤ b) (hsmall : 4 * (b : ℝ) ≤ d * C.card) :
    CutDense (graph (inside E D \ U)) C (d/2) := by
  apply cutDense_sdiff (b := b) _ hdeg hsmall
  intro A hA
  have hcut : cut (graph (inside E D)) A (C \ A) = cut (graph E) A (C \ A) := by
    apply congrArg card
    ext p
    simp only [Rel.mem_interedges_iff]
    apply and_congr_right
    intro ha
    apply and_congr_right
    exact fun hb ↦ adj_inside (hCD (hA ha)) (hCD (mem_sdiff.mp hb).1)
  rw [hcut]
  exact hdense A hA

/-- Exact multiset identity, in the addition order of two applications of `Part.add`. -/
theorem partition_val (h0 : U0 ⊆ inside E D) (h1 : U1 ⊆ inside E D) (h01 : Disjoint U0 U1) :
    U0.val + U1.val + (dE E D U0 U1).val = (inside E D).val := by
  have hu : (U0 ∪ U1).val = U0.val + U1.val := by
    rw [← disjUnion_eq_union U0 U1 h01]; rfl
  rw [← hu, dE, sdiff_val]
  exact add_tsub_cancel_of_le (val_le_iff.mpr (union_subset h0 h1))

end EG.OuterResidue
