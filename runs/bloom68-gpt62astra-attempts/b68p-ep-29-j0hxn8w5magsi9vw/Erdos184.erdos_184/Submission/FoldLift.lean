import Submission.FoldContract
import Submission.FoldLiftRequests

/-! # One-for-one lifting of a folded packing

`FoldModel.lift_partition` lifts an arbitrary supplied indexed partition. It
returns the two physical edge ledgers for each child piece. `FoldModel.lift_packs`
packages the result as a packing of exactly the payload and the used router edges.
-/
namespace EG184
open Finset SimpleGraph Routing

universe u w t
variable {V : Type u} {W : Type w} {I : Type t} [Fintype V]
    {J G : SimpleGraph V} {D : Finset V} {f : V → W} {m k h F Δ b : ℕ}

namespace FoldLift

/-- Fill the slots, leaving a single vertex everywhere else, then join in the
original cyclic order. The edge multiset is a *sum*, not a set-theoretic cover. -/
theorem Piece.realize (model : FoldModel J D f m) (p : Piece J f)
    (w : ∀ j : p.Slot D, G.Walk (p.src j) (p.dst j))
    (simple : ∀ j, (w j).IsPath) (inside : ∀ j, ∀ v ∈ (w j).support, v ∈ D)
    (apart : Pairwise fun i j => (w i).support.Disjoint (w j).support) :
    GoodPiece (p.payload + ∑ j, ((w j).edges : Multiset (Sym2 V))) := by
  classical
  cases p with
  | edge x y adj =>
    change GoodPiece ({s(x,y)} + ∑ j : Fin 0, _)
    simpa using GoodPiece.edge adj.ne
  | circle c =>
    let block (j : Fin (c.n+1)) := if hj : c.enter j ∈ D then Strand.ofWalk (w ⟨j,hj⟩)
      else Strand.point (c.enter j)
    have ht (j) : (block j).tip = c.enter j := by
      by_cases hj : c.enter j ∈ D
      · simp only [block, dif_pos hj]; exact Strand.tip_ofWalk _
      · simp [block, hj]
    have hb (j) : (block j).base = c.leave j := by
      by_cases hj : c.enter j ∈ D
      · simp only [block, dif_pos hj]; exact Strand.base_ofWalk _
      · simpa [block, hj] using (c.ports model j).2 hj
    have hs (j) : (block j).vertices.Nodup := by
      by_cases hj : c.enter j ∈ D
      · simpa [block, hj] using (simple ⟨j,hj⟩).support_nodup
      · simp [block, hj]
    have hd : Pairwise fun i j => (block i).vertices.Disjoint (block j).vertices := by
      intro i j hij
      by_cases hi : c.enter i ∈ D <;> by_cases hj : c.enter j ∈ D
      · have hn : (⟨i,hi⟩ : (Piece.circle c).Slot D) ≠ ⟨j,hj⟩ := fun e => hij (congrArg Subtype.val e)
        simpa only [block, dif_pos hi, dif_pos hj, Strand.vertices_ofWalk] using apart hn
      · simp only [block, dif_pos hi, dif_neg hj, Strand.vertices_ofWalk, Strand.vertices,
          List.disjoint_singleton]
        exact fun hm => hj (inside _ _ hm)
      · simp only [block, dif_neg hi, dif_pos hj, Strand.vertices_ofWalk, Strand.vertices,
          List.singleton_disjoint]
        exact fun hm => hi (inside _ _ hm)
      · have hne : c.enter i ≠ c.enter j := fun e => hij (c.distinct ((c.enter_eq i).symm.trans
          ((congrArg f e).trans (c.enter_eq j))))
        simp [block, hi, hj, hne.symm]
    have he : (∑ j, (block j).edges) = ∑ j : (Piece.circle c).Slot D, ((w j).edges : Multiset _) := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun j => c.enter j ∈ D) (fun j => (block j).edges)]
      have z : ∑ j : {j // c.enter j ∉ D}, (block j.val).edges = 0 :=
        sum_eq_zero fun j _ => by simp [block, j.property]
      rw [z, add_zero]
      apply sum_congr rfl
      intro j _
      simp only [block, dif_pos j.property]; exact Strand.edges_ofWalk _
    have hc := GoodPiece.of_circuit (nodup_chain block hs hd) (c.long.trans (length_chain block))
    simpa only [circuit_chain, ht, hb, he, Piece.payload, Circle.payload] using hc

omit [Fintype V] in
/-- A prepared singleton can never acquire connector edges. -/
theorem Piece.no_routes_of_card_one (p : Piece J f) (hc : p.payload.card = 1)
    (w : ∀ j : p.Slot D, G.Walk (p.src j) (p.dst j)) :
    ∑ j, ((w j).edges : Multiset (Sym2 V)) = 0 := by
  cases p with
  | edge => change ∑ j : Fin 0, _ = _; simp
  | circle c =>
    simp [Piece.payload, Circle.payload, Multiset.card_sum] at hc
    have := c.long
    omega

end FoldLift
open FoldLift

open scoped Classical in
/-- The real payload is disjoint from any deletion supported on the router. -/
theorem FoldModel.disjoint_of_supported [Fintype J.edgeSet] (model : FoldModel J D f m) {U : SimpleGraph V}
    [Fintype U.edgeSet] (sup : ∀ ⦃x y⦄, U.Adj x y → x ∈ D) : Disjoint J.edgeFinset U.edgeFinset := by
  apply Finset.disjoint_left.mpr
  intro e he hu
  induction e using Sym2.inductionOn with
  | _ x y =>
    have ha : U.Adj x y := mem_edgeFinset.mp hu
    exact model.independent (mem_edgeFinset.mp he : J.Adj x y) (sup ha) (sup ha.symm)

open scoped Classical in
/-- Lift *this* child partition without changing its index set. `A i` is its
physical payload and `R i` its connector edges. Both columns are exact multiset
partitions. No edges are spent on singleton pieces. -/
theorem FoldModel.lift_partition [Fintype I] [Fintype J.edgeSet] [DecidableEq (Sym2 W)] (model : FoldModel J D f m)
    (Q : I → Multiset (Sym2 W)) (good : ∀ i, GoodPiece (Q i))
    (total : ∑ i, Q i = (J.edgeFinset.image (Sym2.map f)).val)
    (oracle : ShortPathOracle G D h F Δ) (hb : 0 < b) (hΔ : 2*b+m ≤ Δ)
    (hF : m*(h+2) + (Fintype.card V*m)*h/b ≤ F) :
    ∃ U ≤ G, (∀ ⦃x y⦄, U.Adj x y → x ∈ D) ∧
      (∀ v [Fintype (U.neighborSet v)], U.degree v ≤ 2*b+m) ∧
      ∃ A R : I → Multiset (Sym2 V), (∑ i, A i) = J.edgeFinset.val ∧
        (∑ i, R i) = U.edgeFinset.val ∧ ∀ i, (A i).map (Sym2.map f) = Q i ∧
          GoodPiece (A i + R i) ∧ ((Q i).card = 1 → R i = 0) := by
  classical
  have pre (i : I) : ∃ p : Piece J f, p.payload.map (Sym2.map f) = Q i := by
    apply prepare (good i)
    intro e he
    have hm : e ∈ ∑ i, Q i := Multiset.mem_sum.mpr ⟨i, mem_univ _, he⟩
    rwa [total] at hm
  choose p hp using pre
  have hJ := payload_sum model p (by simpa only [hp] using total)
  obtain ⟨w, sol⟩ := route model p hJ oracle hb hΔ hF
  let R (i : I) := ∑ j : (p i).Slot D, ((w ⟨i,j⟩).edges : Multiset (Sym2 V))
  refine ⟨usedGraph univ w, usedGraph_le _ _, (fun _ _ ha => sol.supported (fun _ => Subset.rfl) ha),
    sol.degree_le, fun i => (p i).payload, R, hJ, ?_, ?_⟩
  · rw [sol.used_edges, edgeSum, Fintype.sum_sigma]
  · intro i
    let wi (j : (p i).Slot D) := w ⟨i,j⟩
    refine ⟨hp i, (p i).realize model wi (fun j => sol.simple ⟨i,j⟩)
      (fun j => sol.inside ⟨i,j⟩) ?_, fun hc => (p i).no_routes_of_card_one ?_ wi⟩
    · intro a b hab
      exact sol.disjoint_support ((Function.Embedding.sigmaMk i).injective.ne hab) rfl ((p i).separate hab)
    · simpa only [← hp i, Multiset.card_map] using hc

open scoped Classical in
/-- One-for-one lifting in budget form. `U` is on the original vertex type
and consists of precisely the edges committed by the router. -/
theorem FoldModel.lift_packs [Fintype J.edgeSet] [DecidableEq (Sym2 W)] [DecidableEq (Sym2 V)]
    (model : FoldModel J D f m)
    (hp : Packs (J.edgeFinset.image (Sym2.map f)) k) (oracle : ShortPathOracle G D h F Δ)
    (hb : 0 < b) (hΔ : 2*b+m ≤ Δ) (hF : m*(h+2) + (Fintype.card V*m)*h/b ≤ F) :
    ∃ U ≤ G, (∀ ⦃x y⦄, U.Adj x y → x ∈ D) ∧ (∀ v, U.degree v ≤ 2*b+m) ∧
      Packs (J.edgeFinset ∪ U.edgeFinset) k := by
  classical
  obtain ⟨Q, good, total, len⟩ := hp
  obtain ⟨U, hUG, sup, deg, A, R, hA, hR, hpieces⟩ := model.lift_partition Q.get
    (fun i => good _ (Q.get_mem i)) (by rwa [← List.sum_ofFn, List.ofFn_get]) oracle hb hΔ hF
  refine ⟨U, hUG, sup, fun v => deg v, List.ofFn (fun i => A i + R i), ?_, ?_, ?_⟩
  · intro M hM
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hM
    exact (hpieces i).2.1
  · rw [List.sum_ofFn, sum_add_distrib, hA, hR, ← disjUnion_eq_union _ _ (model.disjoint_of_supported sup)]
    rfl
  · simpa only [List.length_ofFn] using len

end EG184
