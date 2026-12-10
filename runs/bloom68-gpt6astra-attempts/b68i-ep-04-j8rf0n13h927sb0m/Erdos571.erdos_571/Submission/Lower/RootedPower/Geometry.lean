import Submission.Lower.RootedPower.Family
import Submission.Lower.RootedPower.Union

/-! Distinct tagged union vertices and distinct edge evaluations give the dimension estimate. -/
noncomputable section
namespace Erdos571Proof.RootedPowerLower
open Classical SimpleGraph Erdos571LowerAudit MvPolynomial
open scoped BigOperators
attribute [local instance 2000] IntermediateField.algebra'

variable {V : Type} [Fintype V] {G : SimpleGraph V} {R : Finset V}
variable {a b d s : ℕ} {K : Type} [Field K]

/-- Ordered edge coordinates uniquely determine the ordinary tagged edge. -/
def pointEdge (x : Input b → K) : Sym2 (HostVertex b K) :=
  s((0,fun j => x (Sum.inl j)),(1,fun j => x (Sum.inr j)))

theorem pointEdge_injective : Function.Injective (pointEdge (b := b) (K := K)) := by
  intro x y h
  rcases Sym2.eq_iff.mp h with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · funext j
    rcases j with j | j
    · exact congrFun (congrArg (fun v : HostVertex b K => v.2) hl) j
    · exact congrFun (congrArg (fun v : HostVertex b K => v.2) hr) j
  · exact (Fin.zero_ne_one (congrArg Prod.fst hl)).elim

def copyPoint (k : G.Coloring (Fin 2)) (w : RootCoord R b → K)
    (z : FreeCoord R b → K) (e : OrientedEdge G k) : Input b → K :=
  Sum.elim (vertexCoord R w z e.val.1) (vertexCoord R w z e.val.2)

def copyVertices (k : G.Coloring (Fin 2)) (w : RootCoord R b → K)
    (z : Fin s → FreeCoord R b → K) : Finset (HostVertex b K) :=
  unionVertices R (embeddingMap k w 0) (fun i => embeddingMap k w (z i)) Finset.univ

def copyEdgePoints (k : G.Coloring (Fin 2)) (w : RootCoord R b → K)
    (z : Fin s → FreeCoord R b → K) : Finset (Input b → K) :=
  Finset.univ.biUnion fun i => Finset.univ.image (copyPoint k w (z i))

theorem edgeFinset_eq_oriented (k : G.Coloring (Fin 2)) :
    G.edgeFinset = Finset.univ.image (fun e : OrientedEdge G k => s(e.val.1,e.val.2)) := by
  apply Finset.coe_injective
  simpa only [SimpleGraph.coe_edgeFinset, Finset.coe_image, Finset.coe_univ,
    Set.image_univ] using (orientedEdge_range G k).symm

theorem map_embedding_edge (k : G.Coloring (Fin 2)) (w : RootCoord R b → K)
    (z : FreeCoord R b → K) (e : OrientedEdge G k) :
    Sym2.map (embeddingMap k w z) s(e.val.1,e.val.2) = pointEdge (copyPoint k w z e) := by
  simp [pointEdge,copyPoint,embeddingMap,e.property.2.1,e.property.2.2]

theorem unionEdges_eq_points_image (k : G.Coloring (Fin 2)) (w : RootCoord R b → K)
    (z : Fin s → FreeCoord R b → K) :
    unionEdges G (fun i => embeddingMap k w (z i)) Finset.univ =
      (copyEdgePoints k w z).image pointEdge := by
  simp only [unionEdges,copyEdgePoints,Finset.biUnion_image,edgeFinset_eq_oriented k,
    Finset.image_image,Function.comp_def,map_embedding_edge]
  ext e
  simp only [Finset.mem_biUnion,Finset.mem_image,Finset.mem_univ,true_and]

theorem copyEdgePoints_card_le (k : G.Coloring (Fin 2)) (w : RootCoord R b → K)
    (z : Fin s → FreeCoord R b → K) :
    (copyEdgePoints k w z).card ≤ s * G.edgeSet.ncard := by
  calc
    _ = (unionEdges G (fun i => embeddingMap k w (z i)) Finset.univ).card := by
      rw [unionEdges_eq_points_image,Finset.card_image_of_injective _ pointEdge_injective]
    _ ≤ _ := by simpa only [Finset.card_univ,Fintype.card_fin] using
      unionEdges_card_le G (fun i => embeddingMap k w (z i)) Finset.univ

theorem balanced_copyUnion (k : G.Coloring (Fin 2)) (hbal : RootBalanced G R)
    (w : RootCoord R b → K) (z : Fin s → FreeCoord R b → K)
    (hz : ∀ i, Function.Injective (embeddingMap k w (z i))) :
    G.edgeSet.ncard * (copyVertices k w z).card ≤
      (Fintype.card V-R.card) * (copyEdgePoints k w z).card + G.edgeSet.ncard * R.card := by
  have h := balanced_union G R hbal (embeddingMap k w 0)
    (fun i => embeddingMap k w (z i)) hz (fun i v hv => by simp [hv]) Finset.univ
  rwa [unionEdges_eq_points_image, Finset.card_image_of_injective _ pointEdge_injective] at h

theorem embedding_mem_copyVertices (k : G.Coloring (Fin 2)) (w : RootCoord R b → K)
    (z : Fin s → FreeCoord R b → K) (i : Fin s) (v : V) :
    embeddingMap k w (z i) v ∈ copyVertices k w z := by
  simp only [copyVertices,unionVertices,Finset.mem_union,Finset.mem_biUnion,
    Finset.mem_image,Finset.mem_univ,true_and]
  exact Or.inr ⟨i,v,rfl⟩

theorem root_mem_copyVertices (k : G.Coloring (Fin 2)) (w : RootCoord R b → K)
    (z : Fin s → FreeCoord R b → K) (v : {v // v ∈ R}) :
    (k v,fun j => w (v,j)) ∈ copyVertices k w z := by
  simp only [copyVertices,unionVertices,Finset.mem_union,Finset.mem_biUnion,
    Finset.mem_image,Finset.mem_univ,true_and]
  exact Or.inl ⟨v,v.property,embeddingMap_root k w 0 v.property⟩

/-- A convenient tuple presenting the complete joint field. -/
def jointValues (t : CoeffIndex a b d → K) (w : RootCoord R b → K)
    (z : Fin s → FreeCoord R b → K) :
    (CoeffIndex a b d ⊕ RootCoord R b ⊕ (Fin s × FreeCoord R b)) → K :=
  Sum.elim t (Sum.elim w (fun iz => z iz.1 iz.2))

/-- The key graph-specific dimension estimate. Arbitrary overlaps are allowed, and opposite
sides with equal coordinates are still different vertices in the balanced union. -/
theorem joint_dimension_le [CharZero K] (k : G.Coloring (Fin 2))
    (ha : Fintype.card V - R.card = a) (hb : G.edgeSet.ncard = b)
    (hbal : RootBalanced G R) (hd : s*b-1 ≤ d)
    (t : CoeffIndex a b d → K) (w : RootCoord R b → K)
    (z : Fin s → FreeCoord R b → K) (hz : ∀ i, ValidEmbedding k t w (z i)) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range (jointValues t w z))) ≤
      (a * Fintype.card (Monomials b d) + b * R.card : ℕ) := by
  let U := copyVertices k w z
  let Q := copyEdgePoints k w z
  let y : U × Fin b → K := fun uj => uj.1.val.2 uj.2
  let E := IntermediateField.adjoin ℚ (Set.range y)
  have hmem (v : HostVertex b K) (hv : v ∈ U) (j : Fin b) : v.2 j ∈ E :=
    IntermediateField.subset_adjoin ℚ _ ⟨(⟨v,hv⟩,j),rfl⟩
  have hpMem (q : Q) (j : Input b) : q.val j ∈ E := by
    obtain ⟨i,_,hq⟩ := Finset.mem_biUnion.mp q.property
    obtain ⟨e,_,he⟩ := Finset.mem_image.mp hq
    rw [← he]
    rcases j with j | j
    · exact hmem _ (embedding_mem_copyVertices k w z i e.val.1) j
    · exact hmem _ (embedding_mem_copyVertices k w z i e.val.2) j
  let pts : Q → Input b → E := fun q j => ⟨q.val j,hpMem q j⟩
  have hpts : Function.Injective pts := by
    intro q q' h
    apply Subtype.ext
    funext j
    exact congrArg Subtype.val (congrFun h j)
  have hdegree : Fintype.card Q - 1 ≤ d := by
    rw [Fintype.card_coe]
    exact (Nat.sub_le_sub_right (by simpa [hb] using copyEdgePoints_card_le k w z) 1).trans hd
  have hzero (i : Fin a) (q : Q) :
      eval (fun j => (pts q j : K)) (polynomial t i) = 0 := by
    obtain ⟨j,_,hq⟩ := Finset.mem_biUnion.mp q.property
    obtain ⟨e,_,he⟩ := Finset.mem_image.mp hq
    change eval q.val (polynomial t i) = 0
    rw [← he]
    exact hz j |>.2 e i
  let J := IntermediateField.adjoin ℚ (Set.range y ∪
    Set.range (fun im : Fin a × (Input b →₀ ℕ) => coeff im.2 (polynomial t im.1)))
  have hJ : Algebra.trdeg ℚ J ≤
      (U.card*b + a*(Fintype.card (Monomials b d)-Q.card) : ℕ) := by
    simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] using
      trdeg_joint_point_coefficients_le y (polynomial t) (polynomial_degree t)
        pts hpts hdegree hzero
  have hsub : IntermediateField.adjoin ℚ (Set.range (jointValues t w z)) ≤ J := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    rcases i with im | (wj | ⟨j,vj⟩)
    · apply IntermediateField.subset_adjoin ℚ _
      exact Or.inr ⟨(im.1,im.2.val),polynomial_coeff t im.1 im.2⟩
    · apply IntermediateField.subset_adjoin ℚ _
      exact Or.inl ⟨(⟨_,root_mem_copyVertices k w z wj.1⟩,wj.2),rfl⟩
    · apply IntermediateField.subset_adjoin ℚ _
      refine Or.inl ⟨(⟨embeddingMap k w (z j) vj.1,
        embedding_mem_copyVertices k w z j vj.1⟩,vj.2),?_⟩
      simp [y,embeddingMap,vertexCoord,vj.1.property,jointValues]
  have hbalance : b*U.card ≤ a*Q.card + b*R.card := by
    simpa only [ha,hb] using balanced_copyUnion k hbal w z (fun i => (hz i).1)
  have he : Q.card ≤ Fintype.card (Monomials b d) := by
    simpa only [Fintype.card_coe] using card_points_le_boundedMonomial pts hpts hdegree
  have hcancel : a*(Fintype.card (Monomials b d)-Q.card) + a*Q.card =
      a*Fintype.card (Monomials b d) := by
    rw [← Nat.mul_add,Nat.sub_add_cancel he]
  have hnat : U.card*b + a*(Fintype.card (Monomials b d)-Q.card) ≤
      a*Fintype.card (Monomials b d) + b*R.card := by nlinarith
  exact (trdeg_le_of_injective (IntermediateField.inclusion hsub)
    (IntermediateField.inclusion hsub).injective).trans (hJ.trans (by exact_mod_cast hnat))

end Erdos571Proof.RootedPowerLower
