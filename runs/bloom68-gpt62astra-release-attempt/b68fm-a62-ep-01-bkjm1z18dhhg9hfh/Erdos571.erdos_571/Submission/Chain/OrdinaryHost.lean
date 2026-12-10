import Submission.Chain.OrdinaryMass

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A bipartite cut of an ordinary graph on `Fin n`, encoded using the very
same vertex labels. Its underlying ordinary graph has a copy in the original. -/
namespace SC
open Finset SimpleGraph
open scoped Classical
noncomputable section

/-- The ordinary graph on the listed host vertices (no extra isolated labels). -/
def Host.graph (H : Host) : SimpleGraph H.verts where
  Adj x y := H.Adj x y
  symm := ⟨fun _ _ ↦ Or.symm⟩
  loopless := ⟨by
    rintro x (he|he) <;> obtain ⟨_,_,hf,ht⟩ := H.valid _ he <;> exact Bool.false_ne_true (hf.symm.trans ht)⟩

lemma Host.nb_eq_empty_of_notMem {H : Host} {x : ℕ} (hx : x ∉ H.verts) : H.nb x = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr; intro y hy
  rcases (mem_filter.mp hy).2 with he|he
  · exact hx (H.valid _ he).1
  · exact hx (H.valid _ he).2.1

lemma Host.dense_of_minDegree (H : Host) {d : ℕ} (hd : ∀ v ∈ H.verts, d ≤ (H.nb v).card) :
    H.verts.card*d ≤ 2*H.edges.card := by
  classical
  let L (v : ℕ) := H.edges.filter (fun e ↦ e.1=v)
  let R (v : ℕ) := H.edges.filter (fun e ↦ e.2=v)
  have hv (v) : (H.nb v).card ≤ (L v).card + (R v).card := by
    have sub : H.nb v ⊆ (L v).image Prod.snd ∪ (R v).image Prod.fst := by
      intro y hy
      rcases (mem_filter.mp hy).2 with he|he
      · exact mem_union_left _ (mem_image.mpr ⟨(v,y),mem_filter.mpr ⟨he,rfl⟩,rfl⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨(y,v),mem_filter.mpr ⟨he,rfl⟩,rfl⟩)
    exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le))
  have hL : (∑ v∈H.verts, (L v).card) ≤ H.edges.card := (sum_card_fiberwise_eq_card_filter ..).le.trans (card_filter_le ..)
  have hR : (∑ v∈H.verts, (R v).card) ≤ H.edges.card := (sum_card_fiberwise_eq_card_filter ..).le.trans (card_filter_le ..)
  have hb := sum_le_sum fun v (hm : v∈H.verts) ↦ (hd v hm).trans (hv v)
  rw [sum_add_distrib,sum_const,smul_eq_mul] at hb; omega

namespace Ordinary
variable {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Bool) (W : Finset (Fin n))

private def cutEdges := (W ×ˢ W).filter fun e ↦ G.Adj e.1 e.2 ∧ c e.1 = false ∧ c e.2 = true
private def natSide (x : ℕ) := if hx : x<n then c ⟨x,hx⟩ else false
private abbrev edgeLabels (n : ℕ) := (Fin.valEmbedding (n := n)).prodMap (Fin.valEmbedding (n := n))

/-- Restrict the cut to `W` and store each crossing edge just once. -/
def labelledCut : Host where
  verts := W.map Fin.valEmbedding
  edges := (cutEdges G c W).map (edgeLabels n)
  side := natSide c
  valid := by
    intro e he; obtain ⟨⟨x,y⟩,hm,rfl⟩ := mem_map.mp he
    obtain ⟨hxy,_,hx,hy⟩ := mem_filter.mp hm
    obtain ⟨hxW,hyW⟩ := mem_product.mp hxy
    exact ⟨mem_map_of_mem _ hxW,mem_map_of_mem _ hyW,by simpa [natSide] using hx,by simpa [natSide] using hy⟩

@[simp] lemma card_labelledCut : (labelledCut G c W).verts.card = W.card := card_map ..

private lemma cut_mem (x y : Fin n) : (x.val,y.val) ∈ (labelledCut G c W).edges ↔
    (x∈W ∧ y∈W) ∧ G.Adj x y ∧ c x=false ∧ c y=true := by
  change edgeLabels n (x,y) ∈ (cutEdges G c W).map _ ↔ _
  rw [mem_map',cutEdges,mem_filter,mem_product]

lemma labelledCut_adj (x y : Fin n) : (labelledCut G c W).Adj x y ↔
    x ∈ W ∧ y ∈ W ∧ (crossing G c).Adj x y := by
  simp only [Host.Adj,cut_mem,crossing,G.adj_comm y x]
  cases c x <;> cases c y <;> simp <;> tauto

lemma labelledCut_degree {x : Fin n} (hx : x ∈ W) :
    ((labelledCut G c W).nb x).card = degIn (crossing G c) W x := by
  have he : (labelledCut G c W).nb x = (W.filter ((crossing G c).Adj x)).map Fin.valEmbedding := by
    ext y; constructor
    · intro h; obtain ⟨hv,ha⟩ := mem_filter.mp h
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hv
      exact mem_map_of_mem _ (mem_filter.mpr ⟨hz,((labelledCut_adj G c W x z).mp ha).2.2⟩)
    · intro h; obtain ⟨z,hz,rfl⟩ := mem_map.mp h
      obtain ⟨hm,ha⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨mem_map_of_mem _ hm,(labelledCut_adj ..).mpr ⟨hx,hm,ha⟩⟩
  rw [he,card_map]; rfl

/-- Forgetting the cut and the restriction is injective. -/
lemma labelledCut_contained : (labelledCut G c W).graph ⊑ G := by
  let f (x : (labelledCut G c W).verts) : Fin n := ⟨x.val,by
    obtain ⟨z,_,hz⟩ := mem_map.mp x.prop; exact hz ▸ z.isLt⟩
  refine ⟨⟨⟨f,?_⟩,fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)⟩⟩
  intro x y he; exact ((labelledCut_adj G c W (f x) (f y)).mp he).2.2.1

end Ordinary
end
end SC
