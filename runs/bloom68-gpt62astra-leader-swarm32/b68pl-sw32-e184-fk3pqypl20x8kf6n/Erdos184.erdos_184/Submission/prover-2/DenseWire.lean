import Submission.DensePartition
import Submission.PortalPair

/-! # Ambient edge accounting for the reduced graph and the stick bins -/

namespace Erdos184.DensePartition
open SimpleGraph Finset PortalPair

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Undo the split into the ordinary vertices and the removable core. -/
def splitVert (C H : Finset V) : (retained C H ⊕ ↥(C\H : Finset V)) ≃ V where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun v := if hv : v ∈ C\H then Sum.inr ⟨v,hv⟩ else Sum.inl ⟨v, mem_compl.mpr hv⟩
  left_inv := by
    rintro (⟨a,ha⟩|⟨a,ha⟩)
    · change a ∈ (C\H)ᶜ at ha
      simp [mem_compl.mp ha]
    · simp [ha]
  right_inv := by intro v; dsimp only; split <;> rfl

@[simp] lemma splitVert_inl (C H : Finset V) (x : retained C H) :
    splitVert C H (.inl x) = x := rfl

@[simp] lemma splitVert_inr (C H : Finset V) (x : ↥(C\H : Finset V)) :
    splitVert C H (.inr x) = x := rfl

/-- Oriented incidence pairs have a canonical undirected meaning with no repetition,
since a removable vertex is never an ordinary vertex. -/
def pairVert (C H : Finset V) (p : (retained C H) × ↥(C\H : Finset V)) : Sym2 V :=
  s((p.1:V),(p.2:V))

lemma pairVert_injective (C H : Finset V) : Function.Injective (pairVert C H) := by
  rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩ ⟨⟨c,hc⟩,⟨d,hd⟩⟩ h
  rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · exact (mem_compl.mp ha hd).elim

/-- Functorial edge-set image of the sum graph (no injectivity hypothesis needed here). -/
theorem sumGraph_edge_image {X T Z : Type*} (base : SimpleGraph X) (K : Finset (X × T))
    (f : X ⊕ T → Z) :
    (Sym2.map f '' (sumGraph base K).edgeSet) =
      (Sym2.map (f ∘ Sum.inl) '' base.edgeSet) ∪
      (fun p : X × T => s(f (Sum.inl p.1), f (Sum.inr p.2))) '' (K : Set (X × T)) := by
  ext e
  constructor
  · rintro ⟨z,hz,rfl⟩
    induction z using Sym2.ind with | _ a b =>
    cases a with
    | inl x => cases b with
      | inl y => exact Or.inl ⟨s(x,y),hz,rfl⟩
      | inr c => exact Or.inr ⟨(x,c),hz,rfl⟩
    | inr c => cases b with
      | inl x => exact Or.inr ⟨(x,c),hz,Sym2.eq_swap⟩
      | inr d => exact False.elim hz
  · rintro (⟨z,hz,rfl⟩ | ⟨⟨x,c⟩,hm,rfl⟩)
    · induction z using Sym2.ind with | _ x y =>
      exact ⟨s(Sum.inl x,Sum.inl y), hz, rfl⟩
    · exact ⟨s(Sum.inl x,Sum.inr c), hm, rfl⟩

variable (G : SimpleGraph V)

/-- The image of any selected incidence pairs and all ordinary edges. -/
theorem wire_edge_image {C E H : Finset V} (hCE : C ⊆ E)
    (K : Finset ((retained C H) × ↥(C\H : Finset V))) :
    Sym2.map (splitVert C H) '' (sumGraph (ordinarySub G C E H) K).edgeSet =
      (ordinary G C E H).edgeSet ∪ (pairVert C H '' (K : Set _)) := by
  rw [sumGraph_edge_image]
  congr 1
  calc
    _ = ((ordinarySub G C E H).map ((↑) : retained C H → V)).edgeSet :=
      (edgeSet_map (Function.Embedding.subtype (· ∈ retained C H)) _).symm
    _ = _ := congrArg SimpleGraph.edgeSet (ordinary_map G hCE)

/-- Adjacent incidence pairs go to edges of the ambient graph. -/
theorem links_adj [DecidableRel G.Adj] {C E H : Finset V}
    (p : (retained C H) × ↥(C\H : Finset V)) (hp : p ∈ links G C E H) :
    G.Adj (splitVert C H (.inl p.1)) (splitVert C H (.inr p.2)) := ((mem_links G).1 hp).2

/-- Pull a wire graph into the ambient graph.  The vertex map is the equivalence `splitVert`. -/
def wireHom [DecidableRel G.Adj] {C E H : Finset V}
    {S : Finset ((retained C H) × ↥(C\H : Finset V))} (hS : S ⊆ links G C E H) :
    sumGraph (ordinarySub G C E H) S →g G where
  toFun := splitVert C H
  map_rel' := by
    rintro (x|x) (y|y) h
    · exact ((ordinary_adj G _ _ _ _ _).1 h).1
    · exact links_adj G (x,y) (hS h)
    · exact (links_adj G (y,x) (hS h)).symm
    · exact h.elim

@[simp] theorem wireHom_apply [DecidableRel G.Adj] {C E H : Finset V}
    {S : Finset ((retained C H) × ↥(C\H : Finset V))} (hS : S ⊆ links G C E H)
    (x : (retained C H) ⊕ ↥(C\H : Finset V)) :
    wireHom G hS x = splitVert C H x := rfl

/-- Group the four layers into three parts as required by the absorption assembly. -/
theorem layer_summary {C E H : Finset V} (hCE : C ⊆ E) (hHC : H ⊆ C) :
    let ordinary := (ordinary G C E H).edgeSet
    let incidence := (incidence G C E H).edgeSet
    let gray := (gray G C E).edgeSet
    let kernel := (kernel G C).edgeSet
    (ordinary ∪ incidence) ∪ (gray ∪ kernel) = G.edgeSet ∧
    Disjoint ordinary incidence ∧ Disjoint (ordinary ∪ incidence) (gray ∪ kernel) ∧
    Disjoint gray kernel := by
  dsimp only
  have hdis := pairwiseDisjoint_edgeSets G hCE hHC
  refine ⟨?_, hdis (i:=.ordinary) (j:=.incidence) (by decide), ?_,
    hdis (i:=.gray) (j:=.kernel) (by decide)⟩
  · rw [← union_edgeSets G C E H]
    ext e
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro ((he|he)|(he|he))
      exacts [⟨.ordinary,he⟩,⟨.incidence,he⟩,⟨.gray,he⟩,⟨.kernel,he⟩]
    · rintro ⟨i,hi⟩; cases i
      exacts [Or.inr (.inr hi),Or.inr (.inl hi),Or.inl (.inr hi),Or.inl (.inl hi)]
  · rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
    exact ⟨⟨hdis (i:=.ordinary) (j:=.gray) (by decide),
            hdis (i:=.ordinary) (j:=.kernel) (by decide)⟩,
           ⟨hdis (i:=.incidence) (j:=.gray) (by decide),
            hdis (i:=.incidence) (j:=.kernel) (by decide)⟩⟩

open scoped Classical in
/-- **Dense packing input partition.** After `bp` pairs the incidences, the reduced wires
(ordinary edges plus remaining spokes) and all the bulk sticks take the place of the
first two layers. No routing edge has been counted here; those are drawn out of `kernel`.
-/
theorem wire_bulk_partition [DecidableRel G.Adj] {C E H : Finset V} (hCE : C ⊆ E) (hHC : H ⊆ C)
    {P : Type*} {home : ↥(C\H : Finset V) → P} (bp : Pairing home (links G C E H)) :
    let wire := Sym2.map (splitVert C H) '' (sumGraph (ordinarySub G C E H) bp.spoke).edgeSet
    let bulk := pairVert C H '' (↑(bp.sticks.biUnion PortalPair.Stick.edges) : Set _)
    let gray := (gray G C E).edgeSet
    let kernel := (kernel G C).edgeSet
    (wire ∪ bulk) ∪ (gray ∪ kernel) = G.edgeSet ∧
    Disjoint wire bulk ∧ Disjoint (wire ∪ bulk) (gray ∪ kernel) ∧ Disjoint gray kernel := by
  classical
  dsimp only
  rw [wire_edge_image G hCE]
  obtain ⟨hunion, hOI, hsep, hGK⟩ := layer_summary G hCE hHC
  have hjoin : pairVert C H '' (↑bp.spoke : Set _) ∪
      pairVert C H '' (↑(bp.sticks.biUnion Stick.edges) : Set _) = (incidence G C E H).edgeSet := by
    have hc : bp.spoke ∪ bp.sticks.biUnion Stick.edges = links G C E H := by
      convert! bp.covers using 1
      ext; simp
    rw [← Set.image_union, ← Finset.coe_union, hc]
    exact links_image_eq_incidence G hCE
  have hparts : Disjoint (pairVert C H '' (↑bp.spoke : Set _))
      (pairVert C H '' (↑(bp.sticks.biUnion Stick.edges) : Set _)) := by
    apply Set.disjoint_left.2
    rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,he⟩
    have hh : Disjoint bp.spoke (bp.sticks.biUnion Stick.edges) := by
      convert! bp.separate using 1
      ext; simp
    exact Finset.disjoint_left.mp hh ha (pairVert_injective C H he ▸ hb)
  have hu : ((ordinary G C E H).edgeSet ∪ pairVert C H '' (↑bp.spoke : Set _)) ∪
      pairVert C H '' (↑(bp.sticks.biUnion Stick.edges) : Set _) =
      (ordinary G C E H).edgeSet ∪ (incidence G C E H).edgeSet := by rw [Set.union_assoc, hjoin]
  rw [hu]
  refine ⟨hunion, Set.disjoint_union_left.mpr ⟨?_,hparts⟩, hsep, hGK⟩
  apply hOI.mono_right; intro e he; rw [← hjoin]; exact Or.inr he

end Erdos184.DensePartition
