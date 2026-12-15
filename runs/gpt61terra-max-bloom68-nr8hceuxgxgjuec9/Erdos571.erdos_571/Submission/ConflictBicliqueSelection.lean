import Submission.ConflictBicliqueEvents

/-!
# A locally conflict-free copy inside a large biclique

Sample one independent biclique-side coordinate per pattern vertex.  The
bad events are repeated coordinates, vertex conflicts, and conflicts of
two distinct pattern edges.  Each event fixes at least one coordinate to
at most the local conflict parameter, so a union bound leaves a good tuple.
-/

open Finset SimpleGraph
open scoped Classical

namespace E571ConflictBiclique

open E571CompleteBipartiteUpper E571EdgeConflict E571VertexEdgeConflict
open E571ConflictTuple

/-- An intentionally nonoptimal bound on the number of bad-event fibers. -/
def budget (m qV qE : ℕ) : ℕ := m^2 + m^2*qV + m^4*qE

/-- A biclique of this size has more possible values in each coordinate
than the total bad-event fiber budget. -/
def bicliqueSize (m qV qE : ℕ) : ℕ := budget m qV qE + 1

@[simp] theorem bicliqueSize_pos (m qV qE : ℕ) : 0 < bicliqueSize m qV qE := by
  simp [bicliqueSize]

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (RV : V → V → Prop) (RE : Sym2 V → Sym2 V → Prop)
variable {m N : ℕ} (F : SimpleGraph (Fin m)) (col : F.Coloring (Fin 2))
variable (i : (K N N).Copy G)

/-- The union of all specified vertex-conflict events. -/
noncomputable def allVertexBad : Finset (Fin m → Fin N) :=
  (univ : Finset (Fin m × Fin m)).biUnion fun ab => vertexBad G RV F col i ab.1 ab.2

/-- The union of all specified ordered edge-conflict events. -/
noncomputable def allEdgeBad : Finset (Fin m → Fin N) :=
  (univ : Finset ((Fin m × Fin m) × (Fin m × Fin m))).biUnion fun e =>
    edgeBad G RE F col i e.1.1 e.1.2 e.2.1 e.2.2

/-- All tuples that fail injectivity or one of the two conflict conditions. -/
noncomputable def allBad : Finset (Fin m → Fin N) :=
  E571CompleteBipartiteUpper.repeated (V := Fin N) m ∪ allVertexBad G RV F col i ∪
    allEdgeBad G RE F col i

theorem card_allVertexBad_le (hN : 0 < N) (qV : ℕ) (hV : LocallyVertexBounded G RV qV) :
    (allVertexBad G RV F col i).card ≤ m^2*qV*N^(m-1) := by
  have h := Finset.card_biUnion_le_card_mul (univ : Finset (Fin m × Fin m))
    (fun ab => vertexBad G RV F col i ab.1 ab.2) (qV*N^(m-1))
    (fun ab _ => card_vertexBad_le G RV F col i hN qV hV ab.1 ab.2)
  simpa [allVertexBad, Fintype.card_prod, pow_two, Nat.mul_assoc] using h

theorem card_allEdgeBad_le (qE : ℕ) (hE : LocallyBounded G RE qE) :
    (allEdgeBad G RE F col i).card ≤ m^4*qE*N^(m-1) := by
  have h := Finset.card_biUnion_le_card_mul (univ : Finset ((Fin m × Fin m) × (Fin m × Fin m)))
    (fun e => edgeBad G RE F col i e.1.1 e.1.2 e.2.1 e.2.2) (qE*N^(m-1))
    (fun e _ => card_edgeBad_le G RE F col i qE hE e.1.1 e.1.2 e.2.1 e.2.2)
  have hcard : (univ : Finset ((Fin m × Fin m) × (Fin m × Fin m))).card = m^4 := by
    simp [Fintype.card_prod, pow_succ]
    ring
  rw [hcard] at h
  simpa only [allEdgeBad, Nat.mul_assoc] using h

theorem card_allBad_le (hN : 0 < N) (qV qE : ℕ)
    (hV : LocallyVertexBounded G RV qV) (hE : LocallyBounded G RE qE) :
    (allBad G RV RE F col i).card ≤ budget m qV qE * N^(m-1) := by
  have hr := E571CompleteBipartiteUpper.card_repeated_le (V := Fin N) m
  simp only [Fintype.card_fin] at hr
  have hv := card_allVertexBad_le G RV F col i hN qV hV
  have he := card_allEdgeBad_le G RE F col i qE hE
  have hu₁ := Finset.card_union_le (E571CompleteBipartiteUpper.repeated (V := Fin N) m)
    (allVertexBad G RV F col i)
  have hu₂ := Finset.card_union_le
    (E571CompleteBipartiteUpper.repeated (V := Fin N) m ∪ allVertexBad G RV F col i)
    (allEdgeBad G RE F col i)
  dsimp only [allBad]
  unfold budget
  nlinarith

include col i in
/-- Every sufficiently large host biclique forces a jointly clean copy of
any fixed nonempty bipartite pattern.  The symmetric hypotheses are not
needed in this selection lemma: ordered conflicts are counted separately. -/
theorem joint_of_biclique_copy (hm : 0 < m) (qV qE : ℕ)
    (hV : LocallyVertexBounded G RV qV) (hE : LocallyBounded G RE qE)
    (hN : budget m qV qE < N) : JointCleanCopy G RV RE F := by
  classical
  have hNpos : 0 < N := by omega
  let B := allBad G RV RE F col i
  have hB := card_allBad_le G RV RE F col i hNpos qV qE hV hE
  have hpow : 0 < N^(m-1) := Nat.pow_pos hNpos
  have hstrict : budget m qV qE * N^(m-1) < N * N^(m-1) :=
    Nat.mul_lt_mul_of_pos_right hN hpow
  have hpoweq : N * N^(m-1) = N^m := by
    rw [Nat.mul_comm, ← Nat.pow_succ]
    congr 1
    omega
  have hall : (univ : Finset (Fin m → Fin N)).card = N^m := by
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  have hlt : B.card < (univ : Finset (Fin m → Fin N)).card := by
    rw [hall, ← hpoweq]
    exact lt_of_le_of_lt hB hstrict
  have hnot : ¬ (univ : Finset (Fin m → Fin N)) ⊆ B :=
    fun hsub => (not_lt_of_ge (Finset.card_le_card hsub)) hlt
  obtain ⟨f, _, hf⟩ := Finset.not_subset.mp hnot
  have hf_inj : Function.Injective f := by
    by_contra hn
    have hr : f ∈ E571CompleteBipartiteUpper.repeated (V := Fin N) m := by
      simp [E571CompleteBipartiteUpper.repeated, hn]
    apply hf
    simp [B, allBad, hr]
  let g := sample G F col i f
  let gc : F.Copy G := ⟨⟨g, fun {_ _} h => sample_adj G F col i f h⟩,
    sample_injective G F col i f hf_inj⟩
  refine ⟨gc, ?_, ?_⟩
  · intro a b hab hrel
    change RV (sample G F col i f a) (sample G F col i f b) at hrel
    have hb : f ∈ vertexBad G RV F col i a b := by
      simp only [vertexBad, if_pos hab, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hrel
    have hv : f ∈ allVertexBad G RV F col i := Finset.mem_biUnion.mpr
      ⟨(a,b), Finset.mem_univ _, hb⟩
    apply hf
    simp [B, allBad, hv]
  · intro a b c d hab hcd hne hrel
    change s(g a,g b) ≠ s(g c,g d) at hne
    change RE s(g a,g b) s(g c,g d) at hrel
    have hpat : s(a,b) ≠ s(c,d) := by
      intro heq
      have hh := congrArg (Sym2.map g) heq
      simp only [Sym2.map_mk] at hh
      exact hne hh
    have hb : f ∈ edgeBad G RE F col i a b c d := by
      have hvalid : F.Adj a b ∧ F.Adj c d ∧ s(a,b) ≠ s(c,d) := ⟨hab,hcd,hpat⟩
      simp only [edgeBad, if_pos hvalid, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hrel
    have he : f ∈ allEdgeBad G RE F col i := Finset.mem_biUnion.mpr
      ⟨((a,b),(c,d)), Finset.mem_univ _, hb⟩
    apply hf
    simp [B, allBad, he]

end E571ConflictBiclique
