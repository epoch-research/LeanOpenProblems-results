import Submission.Support.BoundaryReplication

/-!
# Edge accounting for cleaned replicated blocks

Delete all edges incident to the cleanup set and all edges internal to the
boundary. The remaining edges occur independently in every replicated block.
-/

namespace Erdos713
namespace BoundaryReplication

open SimpleGraph
open scoped Classical

noncomputable section

/-- The edges that will contribute once per replicated block. Vertices removed
by cleanup remain as isolated vertices in this auxiliary graph only. -/
def keptGraph {W : Type*} (G : SimpleGraph W) (S D : Finset W) : SimpleGraph W where
  Adj u v := G.Adj u v ∧ u ∉ D ∧ v ∉ D ∧ (u ∉ S ∨ v ∉ S)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.symm⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

/-- Cleanup loses at most the total original degree of its vertices; removing
boundary-internal edges costs at most the square of the boundary size. -/
theorem card_edges_le_kept_add {W : Type*} [Fintype W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (S D : Finset W) :
    G.edgeFinset.card ≤ (keptGraph G S D).edgeFinset.card +
      (∑ v ∈ D, G.degree v) + S.card ^ 2 := by
  classical
  let A := D.biUnion (fun v => G.incidenceFinset v)
  let B := (S ×ˢ S).image (fun p : W × W => s(p.1, p.2))
  have hcover : G.edgeFinset ⊆ (keptGraph G S D).edgeFinset ∪ A ∪ B := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      have huv : G.Adj u v := by simpa only [mem_edgeFinset, mem_edgeSet] using he
      by_cases huD : u ∈ D
      · apply Finset.mem_union_left
        apply Finset.mem_union_right
        exact Finset.mem_biUnion.mpr ⟨u, huD, by simpa using huv⟩
      by_cases hvD : v ∈ D
      · apply Finset.mem_union_left
        apply Finset.mem_union_right
        exact Finset.mem_biUnion.mpr ⟨v, hvD, by simpa only [mem_incidenceFinset, mk'_mem_incidenceSet_right_iff] using huv⟩
      by_cases hS : u ∈ S ∧ v ∈ S
      · apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr hS, rfl⟩
      · apply Finset.mem_union_left
        apply Finset.mem_union_left
        simp only [mem_edgeFinset, mem_edgeSet]
        exact ⟨huv, huD, hvD, not_and_or.mp hS⟩
  have hA : A.card ≤ ∑ v ∈ D, G.degree v := by
    simpa only [card_incidenceFinset_eq_degree] using Finset.card_biUnion_le (s := D)
      (t := fun v => G.incidenceFinset v)
  have hB : B.card ≤ S.card ^ 2 := by
    simpa only [Finset.card_product, pow_two] using
      (Finset.card_image_le : B.card ≤ (S ×ˢ S).card)
  calc
    G.edgeFinset.card ≤ ((keptGraph G S D).edgeFinset ∪ A ∪ B).card := Finset.card_le_card hcover
    _ ≤ ((keptGraph G S D).edgeFinset ∪ A).card + B.card := Finset.card_union_le _ _
    _ ≤ (keptGraph G S D).edgeFinset.card + A.card + B.card :=
      Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ (keptGraph G S D).edgeFinset.card + (∑ v ∈ D, G.degree v) + S.card ^ 2 := by omega

/-- Place an undeleted vertex in the boundary or in the specified block. -/
def put {W I : Type*} {S D : Finset W} (i : I) (v : {w : W // w ∉ D}) :
    RepVertex S D I :=
  if hv : v.val ∈ S then Sum.inl ⟨v.val, hv⟩ else Sum.inr (i, ⟨v.val, hv, v.property⟩)

@[simp] lemma project_put {W I : Type*} {S D : Finset W}
    (i : I) (v : {w : W // w ∉ D}) : project (put (S := S) i v) = v := by
  unfold put
  split <;> rfl

lemma tag_put_eq {W I : Type*} {S D : Finset W}
    (i : I) (v : {w : W // w ∉ D}) (hv : v.val ∉ S) :
    tag (put (S := S) i v) = some i := by simp [put, hv, tag]

lemma index_eq_of_put_eq {W I : Type*} {S D : Finset W}
    {i j : I} {u v : {w : W // w ∉ D}}
    (hu : u.val ∉ S) (heq : put (S := S) i u = put j v) : i = j := by
  have huv : u.val = v.val := by simpa using congrArg project heq
  have hv : v.val ∉ S := huv ▸ hu
  have ht := congrArg tag heq
  simpa only [tag_put_eq i u hu, tag_put_eq j v hv, Option.some.injEq] using ht

lemma put_adj {W I : Type*} {G : SimpleGraph W} {S D : Finset W}
    (i : I) {u v : {w : W // w ∉ D}} (h : G.Adj u.val v.val) :
    (graph G S D I).Adj (put i u) (put i v) := by
  refine ⟨by simpa only [project_put] using h, ?_⟩
  intro j k hj hk
  have hj' : i = j := by
    unfold put at hj
    split at hj <;> simp_all [tag]
  have hk' : i = k := by
    unfold put at hk
    split at hk <;> simp_all [tag]
  exact hj'.symm.trans hk'

/-- Each kept oriented edge has a copy in every block. -/
def putDart {W I : Type*} {G : SimpleGraph W} {S D : Finset W}
    (i : I) (d : (keptGraph G S D).Dart) : (graph G S D I).Dart where
  fst := put i ⟨d.fst, d.adj.2.1⟩
  snd := put i ⟨d.snd, d.adj.2.2.1⟩
  adj := put_adj i d.adj.1

lemma putDart_injective {W I : Type*} {G : SimpleGraph W} {S D : Finset W} :
    Function.Injective (fun p : I × (keptGraph G S D).Dart => putDart p.1 p.2) := by
  rintro ⟨i, d⟩ ⟨j, e⟩ heq
  have hf := congrArg (fun d => d.fst) heq
  have hs := congrArg (fun d => d.snd) heq
  have hij : i = j := by
    rcases d.adj.2.2.2 with hd | hd
    · exact index_eq_of_put_eq hd hf
    · exact index_eq_of_put_eq hd hs
  have hde : d = e := by
    apply Dart.ext
    apply Prod.ext
    · simpa only [putDart, project_put] using congrArg project hf
    · simpa only [putDart, project_put] using congrArg project hs
  exact Prod.ext hij hde

/-- A finite replicated host has at least `k` times as many edges as the kept
block. This is a lower bound: boundary-internal edges are not counted. -/
theorem mul_card_kept_le {W I : Type*} [Fintype W] [Fintype I]
    (G : SimpleGraph W) (S D : Finset W) :
    Fintype.card I * (keptGraph G S D).edgeFinset.card ≤
      (graph G S D I).edgeFinset.card := by
  have h := Fintype.card_le_of_injective
    (fun p : I × (keptGraph G S D).Dart => putDart p.1 p.2) putDart_injective
  rw [Fintype.card_prod, dart_card_eq_twice_card_edges, dart_card_eq_twice_card_edges] at h
  nlinarith

end
end BoundaryReplication
end Erdos713
