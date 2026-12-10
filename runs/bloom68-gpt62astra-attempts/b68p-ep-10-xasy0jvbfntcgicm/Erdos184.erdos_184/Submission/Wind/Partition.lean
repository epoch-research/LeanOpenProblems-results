import Submission.Wind.Winding
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Decomposition

/-! # From simple successor circuits to an exact subgraph decomposition

A slot of a circuit is an edge, represented here by its head vertex. The map
from the cyclic successor graph on the slots into the physical graph is an
injective homomorphism, not necessarily an *induced* embedding. Its image has
as its edges exactly the original edge indices belonging to that circuit.
-/
namespace EG184Winding
open SimpleGraph Equiv Function Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- An oriented partition into vertex-simple circuits on all the edge indices. -/
structure CyclePartition (G : SimpleGraph V) where
  orientation : Orientation G
  next : Perm G.edgeSet
  follows : orientation.Follows next
  simple : orientation.VertexSimple next

namespace CyclePartition
variable (P : CyclePartition G)

private def loopGraph (C : Circuit P.next) : SimpleGraph (Slot C) where
  Adj i j := advance C i = j ∨ advance C j = i
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => P.orientation.no_fixed P.follows i.val (congrArg Subtype.val (h.elim id id))⟩

private lemma loop_connected (C : Circuit P.next) : (P.loopGraph C).Connected := by
  constructor
  intro a b
  have hs : (advance C).SameCycle a b := Perm.sameCycle_subtypePerm.mpr
    (circuit_eq_iff.mp (a.property.trans b.property.symm))
  obtain ⟨n,hn⟩ := hs.exists_nat_pow_eq
  have reach (n : ℕ) : (P.loopGraph C).Reachable a ((advance C ^ n) a) := by
    induction n with
    | zero => exact Reachable.refl _
    | succ n ih =>
      rw [pow_succ',Perm.mul_apply]
      exact ih.trans (Adj.reachable (G := P.loopGraph C) (Or.inl rfl))
  simpa only [hn] using reach n

private lemma loop_regular (C : Circuit P.next) : (P.loopGraph C).IsRegularOfDegree 2 := by
  classical
  let s := advance C
  intro i
  have ne : s i ≠ s.symm i := by
    intro h
    have hh : s (s i) = i := by rw [h,Equiv.apply_symm_apply]
    have he : P.next (P.next i.val) = i.val := congrArg Subtype.val hh
    exact P.orientation.two_step_ne P.follows i.val ((P.follows (P.next i.val)).trans
      (congrArg (fun e => (P.orientation.dart e).fst) he))
  have neigh : (P.loopGraph C).neighborFinset i = {s i, s.symm i} := by
    ext j
    rw [mem_neighborFinset,mem_insert,mem_singleton]
    change s i = j ∨ s j = i ↔ j = s i ∨ j = s.symm i
    rw [s.eq_symm_apply (x := i) (y := j),eq_comm (a := s i) (b := j)]
  rw [← card_neighborFinset_eq_degree,neigh,card_pair ne]

private def head {C : Circuit P.next} (i : Slot C) : V := (P.orientation.dart i.val).snd

omit [Fintype V] in
private lemma head_step {C : Circuit P.next} (i : Slot C) : G.Adj (P.head i) (P.head (advance C i)) := by
  change G.Adj (P.orientation.dart i.val).snd (P.orientation.dart (P.next i.val)).snd
  rw [P.follows i.val]; exact (P.orientation.dart _).adj

private def loopCopy (C : Circuit P.next) : (P.loopGraph C).Copy G :=
  ⟨⟨P.head,fun {i j} h => by
    rcases h with h | h
    · rw [← h]; exact P.head_step i
    · rw [← h]; exact (P.head_step j).symm⟩,
    fun i j h => Subtype.ext (P.simple (circuit_eq_iff.mp (i.property.trans j.property.symm)) h)⟩

/-- The (not necessarily induced) physical subgraph of a circuit. -/
def part (C : Circuit P.next) : G.Subgraph := (P.loopCopy C).toSubgraph

lemma part_cycle (C : Circuit P.next) : (P.part C).coe.Connected ∧ (P.part C).coe.IsRegularOfDegree 2 := by
  let iso := (P.loopCopy C).isoToSubgraph
  refine ⟨iso.connected_iff.mp (P.loop_connected C),?_⟩
  intro y; obtain ⟨x,rfl⟩ := iso.surjective y
  exact (iso.degree_eq x).trans (P.loop_regular C x)

omit [Fintype V] in
private lemma step_edge {C : Circuit P.next} (i : Slot C) :
    s(P.head i, P.head (advance C i)) = (advance C i).val.val := by
  change s((P.orientation.dart i.val).snd,(P.orientation.dart (P.next i.val)).snd) = (P.next i.val).val
  rw [P.follows i.val]; exact P.orientation.represents _

omit [Fintype V] in
/-- Exact physical edge set, with no contribution from other circuits. -/
theorem part_edgeSet (C : Circuit P.next) : (P.part C).edgeSet = Set.range (fun i : Slot C => i.val.val) := by
  change ((⊤ : (P.loopGraph C).Subgraph).map (P.loopCopy C).toHom).edgeSet = _
  rw [Subgraph.edgeSet_map,Subgraph.edgeSet_top]
  ext e
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨i,j⟩ := u
    change advance C i = j ∨ advance C j = i at hu
    change ∃ k : Slot C, k.val.val = s(P.head i,P.head j)
    rcases hu with h | h
    · exact ⟨j,by rw [← h]; exact (P.step_edge i).symm⟩
    · exact ⟨i,by rw [← h]; exact (P.step_edge j).symm.trans Sym2.eq_swap⟩
  · rintro ⟨i,rfl⟩
    let j := (advance C).symm i
    have h : advance C j = i := (advance C).apply_symm_apply i
    exact ⟨s(j,i), Or.inl h, by
      change s(P.head j,P.head i) = i.val.val
      simpa only [h] using P.step_edge j⟩

omit [Fintype V] in
lemma part_injective : Injective P.part := by
  intro C D h
  let i : Slot C := Classical.choice inferInstance
  have hi : i.val.val ∈ (P.part C).edgeSet := by rw [P.part_edgeSet]; exact ⟨i,rfl⟩
  rw [h,P.part_edgeSet] at hi
  obtain ⟨j,hj⟩ := hi
  have he : j.val = i.val := Subtype.ext hj
  exact i.property.symm.trans (he ▸ j.property)

/-- A `Finset G.Subgraph` as required by the problem specification. -/
def family : Finset G.Subgraph := univ.image P.part

@[simp] lemma mem_family {H : G.Subgraph} : H ∈ P.family ↔ ∃ C, P.part C = H := by simp [family]

lemma family_cycle : ∀ H ∈ P.family, H.coe.Connected ∧ H.coe.IsRegularOfDegree 2 := by
  intro H h; obtain ⟨C,rfl⟩ := P.mem_family.mp h; exact P.part_cycle C

lemma family_card : P.family.card = count P.next := by
  simp [family,card_image_of_injective _ P.part_injective,count]

/-- The orbit indices and the physical members of the decomposition correspond bijectively. -/
def partEquiv : Circuit P.next ≃ P.family := Equiv.ofBijective
  (fun C => ⟨P.part C,P.mem_family.mpr ⟨C,rfl⟩⟩) ⟨fun _ _ h => P.part_injective (congrArg Subtype.val h),
  fun H => by obtain ⟨C,h⟩ := P.mem_family.mp H.prop; exact ⟨C,Subtype.ext h⟩⟩

/-- Winding of a member, using its chosen orientation and cyclic order. -/
def winding (label : V ≃ Fin (Fintype.card V)) (H : P.family) : ℚ :=
  P.orientation.winding label (P.partEquiv.symm H)

theorem isDecomposition : G.IsDecomposition P.family := by
  constructor
  · intro H hH J hJ hHJ
    obtain ⟨C,rfl⟩ := P.mem_family.mp hH
    obtain ⟨D,rfl⟩ := P.mem_family.mp hJ
    change Disjoint (P.part C).edgeSet (P.part D).edgeSet
    rw [P.part_edgeSet,P.part_edgeSet,Set.disjoint_left]
    rintro _ ⟨i,rfl⟩ ⟨j,h⟩
    have he : j.val = i.val := Subtype.ext h
    exact hHJ (congrArg P.part (i.property.symm.trans (he ▸ j.property)))
  · ext e; simp only [Set.mem_iUnion,exists_prop]
    refine ⟨fun ⟨H,_,h⟩ => H.edgeSet_subset h, fun he => ?_⟩
    let a : G.edgeSet := ⟨e,he⟩
    let C := circuit P.next a
    exact ⟨P.part C,P.mem_family.mpr ⟨C,rfl⟩,by rw [P.part_edgeSet]; exact ⟨⟨a,rfl⟩,rfl⟩⟩

end CyclePartition
end
end EG184Winding
