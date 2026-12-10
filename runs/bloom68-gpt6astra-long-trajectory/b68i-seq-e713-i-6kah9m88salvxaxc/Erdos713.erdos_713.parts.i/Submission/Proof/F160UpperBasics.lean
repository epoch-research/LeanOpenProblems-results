import Mathlib

/-! Generic finite graph counts and real edge deletions on an unchanged carrier.
The cut accounting is adapted from R107 RegularPotential, without its imports,
current-codegree cleaning theorem, or any old-source upper theorem. -/
set_option autoImplicit false
set_option maxHeartbeats 0
namespace F160.Upper
open SimpleGraph Finset
open scoped Classical
universe u
variable {V : Type u} [Fintype V]

@[instance_reducible] noncomputable def graphDecidable (G : SimpleGraph V) : DecidableRel G.Adj :=
  fun _ _ => Classical.propDecidable _
attribute [local instance 2000] graphDecidable

noncomputable def common (G : SimpleGraph V) (a b : V) : Finset V :=
  G.neighborFinset a ∩ G.neighborFinset b
noncomputable def codeg (G : SimpleGraph V) (a b : V) : ℕ := (common G a b).card
@[simp] theorem mem_common (G : SimpleGraph V) (a b x : V) :
    x ∈ common G a b ↔ G.Adj a x ∧ G.Adj b x := by simp [common]
theorem codeg_comm (G : SimpleGraph V) (a b : V) : codeg G a b = codeg G b a := by
  simp only [codeg, common, inter_comm]
theorem codeg_mono {G H : SimpleGraph V} (h : H ≤ G) (a b : V) :
    codeg H a b ≤ codeg G a b := by
  apply card_le_card
  intro x hx
  exact (mem_common G a b x).2 ⟨h ((mem_common H a b x).1 hx).1,
    h ((mem_common H a b x).1 hx).2⟩

def cutEdge (G : SimpleGraph V) (u v : V) : SimpleGraph V := G.deleteEdges {s(u,v)}
@[simp] theorem cutEdge_adj (G : SimpleGraph V) (u v a b : V) :
    (cutEdge G u v).Adj a b ↔ G.Adj a b ∧ s(a,b) ≠ s(u,v) := by simp [cutEdge]
theorem cutEdge_le (G : SimpleGraph V) (u v : V) : cutEdge G u v ≤ G := deleteEdges_le _

noncomputable def activeCount (G : SimpleGraph V) : ℕ := Fintype.card G.support
theorem activeCount_le_order (G : SimpleGraph V) : activeCount G ≤ Fintype.card V :=
  Fintype.card_subtype_le _
theorem activeCount_mono {G H : SimpleGraph V} (h : H ≤ G) : activeCount H ≤ activeCount G := by
  apply Fintype.card_le_of_injective (fun v : H.support =>
    (⟨v.1, by obtain ⟨w,hw⟩ := v.2; exact ⟨w,h hw⟩⟩ : G.support))
  intro a b hab
  exact Subtype.ext (congrArg (fun z : G.support => z.1) hab)

theorem cutVertex_active (G : SimpleGraph V) (u : V) (hu : 0 < G.degree u) :
    activeCount (G.deleteIncidenceSet u) + 1 ≤ activeCount G := by
  have hm : u ∈ G.support := (G.degree_pos_iff_mem_support u).mp hu
  have hp : 0 < activeCount G := Fintype.card_pos_iff.mpr ⟨⟨u,hm⟩⟩
  have hc := SimpleGraph.card_support_deleteIncidenceSet G hm
  have hc' : activeCount (G.deleteIncidenceSet u) ≤ activeCount G - 1 := by
    convert hc using 1
    · unfold activeCount; congr 1; exact Subsingleton.elim _ _
    · congr 1
  omega

theorem cutVertex_edges (G : SimpleGraph V) (u : V) :
    (G.deleteIncidenceSet u).edgeFinset.card + G.degree u = G.edgeFinset.card := by
  have hc := SimpleGraph.card_edgeFinset_deleteIncidenceSet G u
  have he : (G.deleteIncidenceSet u).edgeFinset.card = G.edgeFinset.card - G.degree u := by
    convert hc using 1
    simp only [SimpleGraph.edgeFinset_card]
    congr 1
    exact Subsingleton.elim _ _
  rw [he]
  exact Nat.sub_add_cancel (G.degree_le_card_edgeFinset u)

theorem cutEdge_edges (G : SimpleGraph V) (u v : V) (h : G.Adj u v) :
    (cutEdge G u v).edgeFinset.card + 1 = G.edgeFinset.card := by
  have he : s(u,v) ∈ G.edgeFinset := by simpa using h
  have hs : (cutEdge G u v).edgeFinset = G.edgeFinset.erase s(u,v) := by
    ext e
    rw [SimpleGraph.mem_edgeFinset (G := cutEdge G u v)]
    simp [cutEdge, and_comm]
  rw [hs]
  exact Finset.card_erase_add_one he

/-- Includes the diagonal a=b. -/
theorem cutEdge_codeg_drop (G : SimpleGraph V) (p a b : V)
    (hpa : G.Adj p a) (hpb : G.Adj p b) :
    codeg (cutEdge G p a) a b + 1 ≤ codeg G a b := by
  have hn : p ∉ common (cutEdge G p a) a b := by simp
  have hs : insert p (common (cutEdge G p a) a b) ⊆ common G a b := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact (mem_common G a b _).2 ⟨hpa.symm,hpb.symm⟩
    · rw [mem_common] at hx ⊢
      exact ⟨cutEdge_le G p a hx.1,cutEdge_le G p a hx.2⟩
  have h := card_le_card hs
  rw [card_insert_of_notMem hn] at h
  exact h

/-- All original vertices, including every isolate, occur in n. -/
theorem twice_edges_le_order_sq (G : SimpleGraph V) :
    2 * (G.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ)^2 := by
  have hd : ∑ v : V, G.degree v ≤ ∑ _v : V, Fintype.card V :=
    sum_le_sum fun v _ => (G.degree_lt_card_verts v).le
  rw [G.sum_degrees_eq_twice_card_edges] at hd
  have h : 2 * G.edgeFinset.card ≤ Fintype.card V * Fintype.card V := by simpa using hd
  exact_mod_cast (show 2 * G.edgeFinset.card ≤ Fintype.card V ^ 2 by nlinarith)

/-- A pool of size n pays for every prior image in a globally injective
construction of fewer than n vertices. No bipartition is used. -/
theorem fresh_of_card (P S : Finset V) {n : ℕ} (hP : n ≤ P.card) (hS : S.card < n) :
    ∃ x ∈ P, x ∉ S := exists_mem_notMem_of_card_lt_card (hS.trans_le hP)
end F160.Upper
