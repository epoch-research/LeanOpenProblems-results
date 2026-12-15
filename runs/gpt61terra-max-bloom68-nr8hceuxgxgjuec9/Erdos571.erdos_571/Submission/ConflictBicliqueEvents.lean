import Submission.ConflictBicliqueMaps

/-!
# Locally bounded bad tuple events in a biclique

Each specified vertex-conflict or edge-conflict event has a coordinate
whose remaining fiber has size at most the local conflict parameter.  This
works even when one edge or vertex has arbitrarily many global conflicts.
-/

open Finset SimpleGraph
open scoped Classical

namespace E571ConflictBiclique

open E571CompleteBipartiteUpper E571EdgeConflict E571VertexEdgeConflict
open E571ConflictTuple

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (RV : V → V → Prop) (RE : Sym2 V → Sym2 V → Prop)
variable {m N : ℕ} (F : SimpleGraph (Fin m)) (col : F.Coloring (Fin 2))
variable (i : (K N N).Copy G)

/-- Tuples in which two specified distinct pattern vertices conflict. -/
noncomputable def vertexBad (a b : Fin m) : Finset (Fin m → Fin N) :=
  if a ≠ b then univ.filter fun f => RV (sample G F col i f a) (sample G F col i f b)
  else ∅

/-- Each vertex-conflict event has at most `qV*N^(m-1)` tuples. -/
theorem card_vertexBad_le (hN : 0 < N) (qV : ℕ) (hV : LocallyVertexBounded G RV qV)
    (a b : Fin m) : (vertexBad G RV F col i a b).card ≤ qV*N^(m-1) := by
  classical
  by_cases hab : a ≠ b
  · simp only [vertexBad, if_pos hab]
    apply card_filter_le_of_update_fiber m N qV b
    intro f
    let h : Fin N → V := fun x => i (side (col b) x)
    have hcount := card_vertex_filter_le G RV qV hV (sample G F col i f a)
      (i (anchor hN (col b))) N h (sample_side_injective G i (col b))
      (sample_anchor_adj G i hN (col b))
    have heq : ((univ : Finset (Fin N)).filter fun x =>
        RV (sample G F col i (Function.update f b x) a)
          (sample G F col i (Function.update f b x) b)) =
        ((univ : Finset (Fin N)).filter fun x => RV (sample G F col i f a) (h x)) := by
      apply Finset.filter_congr
      intro x hx
      rw [sample_update_ne G F col i f hab x, sample_update_same G F col i f b x]
    rw [heq]
    exact hcount
  · simp [vertexBad, hab]

/-- Tuples in which the images of two distinct pattern edges conflict. -/
noncomputable def edgeBad (a b c d : Fin m) : Finset (Fin m → Fin N) :=
  if F.Adj a b ∧ F.Adj c d ∧ s(a,b) ≠ s(c,d) then
    univ.filter fun f => RE s(sample G F col i f a,sample G F col i f b)
      s(sample G F col i f c,sample G F col i f d)
  else ∅

/-- If two physical edges are distinct, one endpoint of the second edge
is outside the first edge. -/
theorem distinct_edge_has_new_endpoint {W : Type*} {a b c d : W}
    (hcd : c ≠ d) (hne : s(a,b) ≠ s(c,d)) :
    (c ≠ a ∧ c ≠ b) ∨ (d ≠ a ∧ d ≠ b) := by
  classical
  by_contra h
  have hc : c = a ∨ c = b := by
    by_contra hc
    push Not at hc
    exact h (Or.inl hc)
  have hd : d = a ∨ d = b := by
    by_contra hd
    push Not at hd
    exact h (Or.inr hd)
  rcases hc with hc | hc <;> rcases hd with hd | hd <;> subst_vars
  · exact hcd rfl
  · exact hne rfl
  · exact hne Sym2.eq_swap
  · exact hcd rfl

/-- A single edge-conflict event is small when the last coordinate of the
second edge does not occur in the first edge. -/
theorem card_edge_event_le_of_fresh (qE : ℕ) (hE : LocallyBounded G RE qE)
    (a b c d : Fin m) (hab : F.Adj a b) (hcd : F.Adj c d)
    (hda : d ≠ a) (hdb : d ≠ b) :
    ((univ : Finset (Fin m → Fin N)).filter fun f =>
      RE s(sample G F col i f a,sample G F col i f b)
        s(sample G F col i f c,sample G F col i f d)).card ≤ qE*N^(m-1) := by
  classical
  apply card_filter_le_of_update_fiber m N qE d
  intro f
  let e : Sym2 V := s(sample G F col i f a,sample G F col i f b)
  let h : Fin N → V := fun x => i (side (col d) x)
  have he : e ∈ G.edgeSet := (G.mem_edgeSet).mpr (sample_adj G F col i f hab)
  have hnear (x : Fin N) : G.Adj (sample G F col i f c) (h x) := by
    exact i.toHom.map_adj (side_adj (col c) (col d) (col.valid hcd) (f c) x)
  have hcount := card_edge_filter_le G RE qE hE e he (sample G F col i f c) N h
    (sample_side_injective G i (col d)) hnear
  have heq : ((univ : Finset (Fin N)).filter fun x =>
      RE s(sample G F col i (Function.update f d x) a,
          sample G F col i (Function.update f d x) b)
        s(sample G F col i (Function.update f d x) c,
          sample G F col i (Function.update f d x) d)) =
      ((univ : Finset (Fin N)).filter fun x => RE e s(sample G F col i f c,h x)) := by
    apply Finset.filter_congr
    intro x hx
    rw [sample_update_ne G F col i f hda.symm x,
      sample_update_ne G F col i f hdb.symm x,
      sample_update_ne G F col i f hcd.ne x,
      sample_update_same G F col i f d x]
  rw [heq]
  exact hcount

/-- Each edge-conflict event has at most `qE*N^(m-1)` tuples, even for
disjoint physical edges and an arbitrary symmetric or nonsymmetric local
relation. -/
theorem card_edgeBad_le (qE : ℕ) (hE : LocallyBounded G RE qE)
    (a b c d : Fin m) : (edgeBad G RE F col i a b c d).card ≤ qE*N^(m-1) := by
  classical
  by_cases h : F.Adj a b ∧ F.Adj c d ∧ s(a,b) ≠ s(c,d)
  · simp only [edgeBad, if_pos h]
    obtain ⟨hab, hcd, hne⟩ := h
    rcases distinct_edge_has_new_endpoint hcd.ne hne with hc | hd
    · have hswap : ((univ : Finset (Fin m → Fin N)).filter fun f =>
          RE s(sample G F col i f a,sample G F col i f b)
            s(sample G F col i f c,sample G F col i f d)) =
        ((univ : Finset (Fin m → Fin N)).filter fun f =>
          RE s(sample G F col i f a,sample G F col i f b)
            s(sample G F col i f d,sample G F col i f c)) := by
        apply Finset.filter_congr
        intro f hf
        rw [show s(sample G F col i f c,sample G F col i f d) =
          s(sample G F col i f d,sample G F col i f c) from Sym2.eq_swap]
      rw [hswap]
      exact card_edge_event_le_of_fresh G RE F col i qE hE a b d c hab hcd.symm hc.1 hc.2
    · exact card_edge_event_le_of_fresh G RE F col i qE hE a b c d hab hcd hd.1 hd.2
  · simp only [edgeBad, if_neg h, Finset.card_empty, Nat.zero_le]

end E571ConflictBiclique
