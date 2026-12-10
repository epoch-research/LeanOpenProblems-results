import Submission.Proof.CleanupSupports

/-! # Actual physical blocks, deletions, and congestion
Only existing physical edges are put in a block or a deletion set. No induced
containment or completion of missing blocks is used. Unions charge repeated
physical deletion instructions only once.
-/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
open Finset Fintype
namespace Cleanup
universe u v
noncomputable section
open scoped Classical
variable {α : Type u} {ι : Type v} [Fintype α] [Fintype ι]

/-- All existing physical edges with an endpoint in each of the two supports. -/
def blockEdges (J : SimpleGraph α) (A B : Finset α) : Finset (Sym2 α) :=
  ((A ×ˢ B).filter (fun p => J.Adj p.1 p.2)).image (fun p => s(p.1,p.2))

omit [Fintype α] in
lemma mem_blockEdges (J : SimpleGraph α) (A B : Finset α) (x y : α) :
    s(x,y) ∈ blockEdges J A B ↔
      J.Adj x y ∧ ((x ∈ A ∧ y ∈ B) ∨ (y ∈ A ∧ x ∈ B)) := by
  simp only [blockEdges, mem_image, mem_filter, mem_product, Prod.exists]
  constructor
  · rintro ⟨u, v, ⟨⟨hu, hv⟩, huv⟩, heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨huv, Or.inl ⟨hu,hv⟩⟩
    · exact ⟨huv.symm, Or.inr ⟨hu,hv⟩⟩
  · rintro ⟨hxy, ⟨hx,hy⟩ | ⟨hy,hx⟩⟩
    · exact ⟨x,y,⟨⟨hx,hy⟩,hxy⟩,rfl⟩
    · exact ⟨y,x,⟨⟨hy,hx⟩,hxy.symm⟩,Sym2.eq_swap⟩

lemma blockEdges_subset (J : SimpleGraph α) (A B : Finset α) :
    blockEdges J A B ⊆ J.edgeFinset := by
  intro e he
  obtain ⟨p, hp, rfl⟩ := mem_image.mp he
  exact SimpleGraph.mem_edgeFinset.mpr (mem_filter.mp hp).2

omit [Fintype α] in
lemma blockEdges_card (J : SimpleGraph α) (A B : Finset α) :
    (blockEdges J A B).card ≤ A.card * B.card := by
  exact card_image_le.trans ((card_filter_le _ _).trans (card_product A B).le)

/-- The actual spanning deletion set for a chosen list of support pairs. -/
def blockCut (J : SimpleGraph α) (S : ι → Finset α) (E : Finset (ι × ι)) :
    Finset (Sym2 α) := E.biUnion (fun e => blockEdges J (S e.1) (S e.2))

omit [Fintype ι] in
lemma blockCut_subset (J : SimpleGraph α) (S : ι → Finset α) (E : Finset (ι × ι)) :
    blockCut J S E ⊆ J.edgeFinset := by
  intro e he
  obtain ⟨p, _, hp⟩ := mem_biUnion.mp he
  exact blockEdges_subset J _ _ hp

omit [Fintype α] [Fintype ι] in
lemma blockCut_card (J : SimpleGraph α) (S : ι → Finset α) (E : Finset (ι × ι))
    (K : ℕ) (hK : ∀ i, (S i).card ≤ K) :
    (blockCut J S E).card ≤ K^2 * E.card := by
  calc
    _ ≤ ∑ p ∈ E, (blockEdges J (S p.1) (S p.2)).card := card_biUnion_le
    _ ≤ ∑ _p ∈ E, K^2 := by
      apply sum_le_sum
      intro p _
      exact (blockEdges_card J _ _).trans (by simpa only [pow_two] using Nat.mul_le_mul (hK p.1) (hK p.2))
    _ = K^2 * E.card := by simp [Nat.mul_comm]

omit [Fintype α] [Fintype ι] in
/-- Every selected physical block is really empty after the deletion. -/
lemma blockCut_kills (J : SimpleGraph α) (S : ι → Finset α) (E : Finset (ι × ι))
    (i j : ι) (hij : (i,j) ∈ E) (x y : α) (hx : x ∈ S i) (hy : y ∈ S j) :
    ¬ (J.deleteEdges (blockCut J S E)).Adj x y := by
  intro h
  have hxy := SimpleGraph.deleteEdges_adj.mp h
  apply hxy.2
  exact mem_biUnion.mpr ⟨(i,j), hij,
    (mem_blockEdges J _ _ x y).mpr ⟨hxy.1, Or.inl ⟨hx,hy⟩⟩⟩

omit [Fintype α] in
/-- An unordered physical edge can occur in at most `2 μ²` ordered support
blocks, counting both orientations and every actual repeated support. -/
theorem physical_edge_congestion (J : SimpleGraph α) (S : ι → Finset α) (μ : ℕ)
    (hμ : ∀ x, (incidence S x).card ≤ μ) (e : Sym2 α) :
    (univ.filter (fun p : ι × ι => e ∈ blockEdges J (S p.1) (S p.2))).card ≤ 2 * μ^2 := by
  obtain ⟨x,y⟩ := e
  have hcover : (univ.filter (fun p : ι × ι => s(x,y) ∈ blockEdges J (S p.1) (S p.2))) ⊆
      (incidence S x ×ˢ incidence S y) ∪ (incidence S y ×ˢ incidence S x) := by
    intro p hp
    have hm := ((mem_blockEdges J _ _ x y).mp (mem_filter.mp hp).2).2
    simpa only [mem_union, mem_product, mem_incidence] using hm
  calc
    _ ≤ ((incidence S x ×ˢ incidence S y) ∪ (incidence S y ×ˢ incidence S x)).card :=
      card_le_card hcover
    _ ≤ (incidence S x ×ˢ incidence S y).card + (incidence S y ×ˢ incidence S x).card :=
      card_union_le _ _
    _ = (incidence S x).card * (incidence S y).card +
        (incidence S y).card * (incidence S x).card := by rw [card_product, card_product]
    _ ≤ μ*μ + μ*μ := Nat.add_le_add (Nat.mul_le_mul (hμ x) (hμ y))
      (Nat.mul_le_mul (hμ y) (hμ x))
    _ = 2 * μ^2 := by simp only [pow_two, two_mul]

/-- Original blocks hit by an arbitrary actual physical cut. Block labels and
supports are the ORIGINAL ones; no current-context persistence is assumed. -/
def hitBlocks (J : SimpleGraph α) (S : ι → Finset α) (C : Finset (Sym2 α)) : Finset (ι × ι) :=
  univ.filter (fun p => ((blockEdges J (S p.1) (S p.2)) ∩ C).Nonempty)

omit [Fintype α] in
/-- Physical-edge congestion pays all original hit blocks, not only distinct
root labels or a retained-label proxy. -/
theorem hitBlocks_card (J : SimpleGraph α) (S : ι → Finset α) (μ : ℕ)
    (hμ : ∀ x, (incidence S x).card ≤ μ) (C : Finset (Sym2 α)) :
    (hitBlocks J S C).card ≤ (2 * μ^2) * C.card := by
  have hcover : hitBlocks J S C ⊆ C.biUnion
      (fun e => univ.filter (fun p : ι × ι => e ∈ blockEdges J (S p.1) (S p.2))) := by
    intro p hp
    obtain ⟨e, he⟩ := (mem_filter.mp hp).2
    exact mem_biUnion.mpr ⟨e, (mem_inter.mp he).2,
      mem_filter.mpr ⟨mem_univ _, (mem_inter.mp he).1⟩⟩
  calc
    _ ≤ (C.biUnion (fun e => univ.filter
        (fun p : ι × ι => e ∈ blockEdges J (S p.1) (S p.2)))).card := card_le_card hcover
    _ ≤ ∑ e ∈ C, (univ.filter (fun p : ι × ι => e ∈ blockEdges J (S p.1) (S p.2))).card :=
      card_biUnion_le
    _ ≤ ∑ _e ∈ C, 2 * μ^2 := sum_le_sum (fun e _ => physical_edge_congestion J S μ hμ e)
    _ = (2 * μ^2) * C.card := by simp [Nat.mul_comm]

end
end Cleanup
