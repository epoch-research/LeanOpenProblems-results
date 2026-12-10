import Submission.DenseCells
import Submission.DenseFans
import Submission.DenseSample
import Submission.DenseRandom
import Submission.DenseRoutes
import Submission.DenseClose
import Submission.DenseWindow

/-! # Marked saturation at a polynomial minimum degree

Choose cut-dense cells, build the descending fans in each cell, and sample client vertices
while reserving bridge edges and internal routing capacity. A bounded-endpoint family of
paths in the client graph can then be closed via disjoint routes outside the sample.
-/

open SimpleGraph Finset

namespace EGDense

universe u

open scoped Classical in
/-- The path-partition interface for the client graph. -/
def ClientPartition : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
    ∃ (K : SimpleGraph V) (n : ℕ) (src dst : Fin n → V) (p : ∀ i, G.Walk (src i) (dst i)),
      n ≤ 2 * Fintype.card V ∧ K ≤ G ∧ K.edgeFinset.card ≤ 2 * Fintype.card V ∧
      (∀ i, (p i).IsPath ∧ 0 < (p i).length) ∧
      (Pairwise fun i j => Disjoint (p i).edgeSet (p j).edgeSet) ∧
      (∀ i, Disjoint (p i).edgeSet K.edgeSet) ∧
      G.edgeSet = K.edgeSet ∪ ⋃ i, (p i).edgeSet ∧
      ∀ v, (Finset.univ.filter (fun i => src i = v)).card +
        (Finset.univ.filter (fun i => dst i = v)).card ≤ 4

open scoped Classical in
theorem dense_step (hclients : ClientPartition.{u}) {V : Type u} [Fintype V]
    (G : SimpleGraph V) (T : Finset V) (b : ℕ) (hb : 1000 ≤ b)
    (hlo : b^99 ≤ Fintype.card V) (hhi : Fintype.card V ≤ b^100)
    (hdeg : ∀ v, b^99 ≤ G.degree v) (hT : Fintype.card V ≤ 8*T.card) :
    ∃ (P : SimpleGraph V) (X : Finset V), P ≤ G ∧ X ⊆ T ∧ T.card ≤ 200 * X.card ∧
      (∀ x ∈ X, ∀ y, G.Adj x y → P.Adj x y) ∧ EG.Fits P (16 * Fintype.card V) := by
  classical
  have hb2 : 2 ≤ b := by omega
  have hb1 : 1 ≤ b := by omega
  obtain ⟨C⟩ := exists_cellData G b hb hlo hhi fun v ↦
    (Nat.pow_le_pow_right hb1 (show 98 ≤ 99 by decide)).trans (hdeg v)
  obtain ⟨F⟩ := exists_fanData G b hb hlo hhi C
  obtain ⟨s⟩ := exists_sample_of_thinning G b hb2 hlo hhi C F T hT (by
    intro I _ hI w hbig hcap
    exact exists_sample_subset_of_card_le_eight hb2 hlo hI T hT w hbig hcap)
  obtain ⟨K,m,src,dst,w,hm,hK,htiny,hw,hd,_,hcov,hend⟩ := hclients s.client
  let p : Fin m → PathItem s.client := fun i =>
    ⟨src i, dst i, w i, (hw i).1, fun h ↦ (Nat.ne_of_gt (hw i).2) (((hw i).1.nil_iff_eq.mpr h).length_eq_zero)⟩
  have hnum : Fintype.card (Fin m) ≤ 8 * Fintype.card V := by rw [Fintype.card_fin]; omega
  have hpdisj : Pairwise fun i j ↦ Disjoint (p i).walk.edgeSet (p j).walk.edgeSet := hd
  have hpends (v : V) : (univ.filter fun i ↦ (p i).src = v ∨ (p i).dst = v).card ≤ b^60 := by
    have h := hend v
    change (univ.filter fun i ↦ src i = v ∨ dst i = v).card ≤ _
    calc
      _ ≤ (univ.filter fun i ↦ src i = v).card + (univ.filter fun i ↦ dst i = v).card := by
        rw [Finset.filter_or]; exact card_union_le ..
      _ ≤ 4 := h
      _ ≤ b^60 := (show 4 ≤ b by omega).trans (Nat.le_self_pow (by decide) b)
  obtain ⟨tr⟩ := exists_trips s p hb hpdisj hnum hpends
  obtain ⟨q,hpath,hlong,hout,hpd⟩ := exists_routes s p tr hnum hb hhi
  apply close_of_connectors s p q hpath hlong hout hpd hpdisj hnum K hK (by omega)
  intro x y hxy
  have h : s(x,y) ∈ s.client.edgeSet := hxy
  rw [hcov] at h
  exact h.imp_right Set.mem_iUnion.mp

/-- Remove the integral scale using the power window lemma. -/
theorem dense_marked (hclients : ClientPartition.{u}) :
    ∃ A' : ℕ, EG.MarkedBound.{u} (999/1000:ℝ) A' 200 :=
  EG.marked_of_window (B := 1000) (A := 16) (by decide) (dense_step hclients)

end EGDense
