import Submission.Base
import Submission.AlgBase

namespace T571.Lower

open T571.Alg SimpleGraph Finset
open scoped Sym2

/-- The two shores, with the right tuple split into free coordinates and outputs. -/
abbrev Vertex (a b : ℕ) (K : Type) :=
  (Fin b → K) ⊕ ((Fin (b-a) → K) × (Fin a → K))

variable {a b : ℕ} {K : Type}

theorem card_vertex (hab : a ≤ b) [Fintype K] :
    Fintype.card (Vertex a b K) = 2 * Fintype.card K ^ b := by
  simp [Vertex, ← pow_add, Nat.sub_add_cancel hab, two_mul]

/-- An input `u = (x,z)` labels the unordered edge `x -- (z,f u)`. -/
def keyedEdge (f : Inputs a b K → Fin a → K) (u : Inputs a b K) : Sym2 (Vertex a b K) :=
  s(Sum.inl (fun j ↦ u (Fin.castAdd (b-a) j)), Sum.inr ((fun j ↦ u (Fin.natAdd b j)), f u))

theorem keyedEdge_injective (f : Inputs a b K → Fin a → K) : Function.Injective (keyedEdge f) := by
  intro u v h
  simp only [keyedEdge, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
    Sum.inl_ne_inr, false_and, or_false] at h
  funext j
  exact Fin.addCases (fun i ↦ congrFun h.1 i) (fun i ↦ congrFun h.2.1 i) j

def host (f : Inputs a b K → Fin a → K) : SimpleGraph (Vertex a b K) :=
  fromEdgeSet (Set.range (keyedEdge f))

theorem host_adj (f : Inputs a b K → Fin a → K) (x : Fin b → K) (z : Fin (b-a) → K)
    (h : Fin a → K) : (host f).Adj (.inl x) (.inr (z,h)) ↔ f (Fin.append x z) = h := by
  constructor
  · intro hadj
    obtain ⟨u, hu⟩ := hadj.1
    simp only [keyedEdge, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
      Sum.inl_ne_inr, false_and, or_false] at hu
    rw [← hu.1, ← hu.2.1, Fin.append_castAdd_natAdd]
    exact hu.2.2
  · intro hout
    exact ⟨⟨Fin.append x z, by simp [keyedEdge, hout]⟩, by simp⟩

theorem host_isBipartite (f : Inputs a b K → Fin a → K) : (host f).IsBipartite := by
  refine ⟨Sum.elim (fun _ ↦ 0) (fun _ ↦ 1), fun {v w} hvw ↦ ?_⟩
  obtain ⟨u,hu⟩ := hvw.1
  rcases Sym2.eq_iff.mp hu with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [completeGraph]

private theorem host_edgeSet (f : Inputs a b K → Fin a → K) :
    (host f).edgeSet = Set.range (keyedEdge f) := by
  rw [host, edgeSet_fromEdgeSet]
  ext e
  refine ⟨And.left, fun h ↦ ⟨h, ?_⟩⟩
  rcases h with ⟨u, rfl⟩
  simp [keyedEdge]

open scoped Classical in
theorem card_host_edges (hab : a ≤ b) [Fintype K] (f : Inputs a b K → Fin a → K) :
    (host f).edgeFinset.card = Fintype.card K ^ (2*b-a) := by
  classical
  let e : Inputs a b K ≃ (host f).edgeSet :=
    (Equiv.ofInjective _ (keyedEdge_injective f)).trans (Equiv.setCongr (host_edgeSet f).symm)
  rw [edgeFinset_card, ← Fintype.card_congr e]
  simp [Inputs, Dim, show b + (b-a) = 2*b-a by omega]

open scoped Classical in
/-- Exactly the scalar entries of one vertex, without the shore tag. -/
noncomputable def entries : Vertex a b K → Finset K
  | .inl x => univ.image x
  | .inr (z,h) => univ.image z ∪ univ.image h

theorem card_entries (hab : a ≤ b) (v : Vertex a b K) : (entries v).card ≤ b := by
  classical
  rcases v with x | ⟨z,h⟩
  · simpa [entries] using (Finset.card_image_le (s := univ) (f := x))
  · calc
      (univ.image z ∪ univ.image h).card ≤ (univ.image z).card + (univ.image h).card :=
        Finset.card_union_le _ _
      _ ≤ (b-a) + a := Nat.add_le_add (by simpa using (Finset.card_image_le (s := univ) (f := z)))
        (by simpa using (Finset.card_image_le (s := univ) (f := h)))
      _ = b := Nat.sub_add_cancel hab

/-- Relabel the scalars. A tuple all of whose entries belong to `A` can be
lifted to a vertex over `A`, preserving its shore. -/
def mapVertex {L : Type} (g : K → L) : Vertex a b K → Vertex a b L
  | .inl x => .inl (g ∘ x)
  | .inr (z,h) => .inr (g ∘ z, g ∘ h)

theorem lift_vertex (A : Finset K) {v : Vertex a b K} (h : entries v ⊆ A) :
    ∃ w : Vertex a b A, mapVertex Subtype.val w = v := by
  classical
  rcases v with x | ⟨z,u⟩
  · exact ⟨.inl (fun j ↦ ⟨x j, h (mem_image_of_mem x (mem_univ j))⟩), rfl⟩
  · exact ⟨.inr ((fun j ↦ ⟨z j, h (mem_union_left _ (mem_image_of_mem z (mem_univ j)))⟩),
      (fun i ↦ ⟨u i, h (mem_union_right _ (mem_image_of_mem u (mem_univ i)))⟩)), rfl⟩

/-- Reading an edge in either orientation uses only entries of its two endpoints. -/
theorem keyedEdge_entries (f : Inputs a b K → Fin a → K) (u : Inputs a b K)
    {v w : Vertex a b K} (he : keyedEdge f u = s(v,w)) {U : Set K}
    (hv : (entries v : Set K) ⊆ U) (hw : (entries w : Set K) ⊆ U) :
    (∀ j, u j ∈ U) ∧ ∀ i, f u i ∈ U := by
  classical
  let x := fun j : Fin b ↦ u (Fin.castAdd (b-a) j)
  let z := fun j : Fin (b-a) ↦ u (Fin.natAdd b j)
  change s(Sum.inl x, Sum.inr (z, f u)) = s(v,w) at he
  have h : (↑(univ.image x) : Set K) ⊆ U ∧ (↑(univ.image z ∪ univ.image (f u)) : Set K) ⊆ U := by
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨hv, hw⟩
    · exact ⟨hw, hv⟩
  exact ⟨Fin.addCases (fun j ↦ h.1 (mem_image_of_mem x (mem_univ j)))
    (fun j ↦ h.2 (mem_union_left _ (mem_image_of_mem z (mem_univ j)))),
    fun i ↦ h.2 (mem_union_right _ (mem_image_of_mem (f u) (mem_univ i)))⟩

/-- Pull the input label of every diagram edge back along an arbitrary copy.
Simplicity of the diagram makes all these labels distinct. -/
theorem label_copy {D : Diagram} (hs : D.Simple) {f : Inputs a b K → Fin a → K}
    (g : D.graph.Copy (host f)) : ∃ u : D.E ↪ Inputs a b K,
      ∀ e, keyedEdge f (u e) = s(g (D.src e), g (D.dst e)) := by
  have hadj (e : D.E) : D.graph.Adj (D.src e) (D.dst e) := ⟨e, Or.inl ⟨rfl,rfl⟩⟩
  have hex (e : D.E) : ∃ x, keyedEdge f x = s(g (D.src e), g (D.dst e)) :=
    (g.toHom.map_adj (hadj e)).1
  choose u hu using hex
  refine ⟨⟨u, ?_⟩, hu⟩
  intro e e' he
  apply hs
  apply g.toEmbedding.sym2Map.injective
  exact (hu e).symm.trans ((congrArg (keyedEdge f) he).trans (hu e'))

end T571.Lower
