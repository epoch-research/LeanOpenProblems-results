import Submission.Trident.Tri
import Submission.Trident.ClusterQuot
import Submission.Trident.PencilError

/-!
# Peeling the complete-block quotient

Isolating a vertex of degree less than `K` costs at most `K` edges and reduces
the support, without removing a label. At the threshold of `tri_cap_converse`,
any surviving flag configuration would lift to a trident in the original graph.
-/
namespace Trident.Descent
open Finset SimpleGraph

variable {V : Type*} [Fintype V]

open Classical in
/-- Isolate low-degree vertices without changing the vertex type. Each step costs
at most `K` edges and strictly shrinks the support. -/
private theorem peel_aux (H : SimpleGraph V) (K : ℕ) :
    ∃ R : SimpleGraph V, R ≤ H ∧ (∀ v ∈ R.support, K ≤ R.degree v) ∧
      Nat.card H.edgeSet ≤ Nat.card R.edgeSet + K * Nat.card H.support := by
  classical
  by_cases hd : ∀ v ∈ H.support, K ≤ H.degree v
  · exact ⟨H, le_rfl, hd, Nat.le_add_right ..⟩
  push Not at hd
  obtain ⟨v, hv, hvdeg⟩ := hd
  let H' := H.deleteIncidenceSet v
  have hsup : Nat.card H'.support < Nat.card H.support := by
    have hpos : 0 < Fintype.card H.support := Fintype.card_pos_iff.mpr ⟨⟨v, hv⟩⟩
    have h : Fintype.card H'.support ≤ Fintype.card H.support - 1 :=
      H.card_support_deleteIncidenceSet hv
    simp only [Nat.card_eq_fintype_card]
    omega
  obtain ⟨R, hR, hm, he⟩ := peel_aux H' K
  refine ⟨R, hR.trans (H.deleteIncidenceSet_le v), hm, ?_⟩
  calc
    Nat.card H.edgeSet ≤ Nat.card H'.edgeSet + H.degree v := by
      dsimp only [H']
      simp only [Nat.card_eq_fintype_card, card_edgeSet, card_edgeFinset_deleteIncidenceSet]
      omega
    _ ≤ (Nat.card R.edgeSet + K * Nat.card H'.support) + K := Nat.add_le_add he hvdeg.le
    _ = Nat.card R.edgeSet + K * (Nat.card H'.support + 1) := by ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left K hsup) _
termination_by Nat.card H.support
decreasing_by exact hsup

open Classical in
/-- Keeping the original labels, isolate all vertices of degree below `K` at a cost of
at most `K` edges per vertex, counted twice in the volume. -/
theorem exists_peeled_graph (H : SimpleGraph V) (K : ℕ) :
    ∃ R : SimpleGraph V, R ≤ H ∧ (∀ v ∈ R.support, K ≤ R.degree v) ∧
      vol H ≤ vol R + 2 * K * Fintype.card V := by
  classical
  obtain ⟨R, hsub, hmin, hcost⟩ := peel_aux H K
  refine ⟨R, hsub, hmin, ?_⟩
  have hsize : Nat.card H.support ≤ Fintype.card V := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_le _
  have he := hcost.trans (Nat.add_le_add_left (Nat.mul_le_mul_left K hsize) _)
  simp only [Nat.card_eq_fintype_card, card_edgeSet] at he
  rw [vol_eq_twice_card_edges, vol_eq_twice_card_edges, Nat.mul_assoc 2 K, ← Nat.mul_add]
  exact Nat.mul_le_mul_left _ he

private theorem excess_mono {H J : SimpleGraph V} (h : H ≤ J) (k : ℕ) :
    excess k H ≤ excess k J := by
  classical
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  by_cases he : x = y
  · simp [he]
  · simp only [if_neg he]
    apply Nat.sub_le_sub_right
    apply card_le_card
    intro z hz
    obtain ⟨hx, hy⟩ := mem_cn.mp hz
    exact mem_cn.mpr ⟨h hx, h hy⟩

variable {W : Type*} [Fintype W] {H : SimpleGraph V} {J : SimpleGraph W}

private theorem w_iso (b : H ≃g J) (x y : V) : w H x y = w J (b x) (b y) :=
  Finset.card_equiv b.toEquiv fun z => by
    change z ∈ cn H x y ↔ b z ∈ cn J (b x) (b y)
    simp only [mem_cn, b.map_rel_iff]

private theorem excess_iso (b : H ≃g J) (k : ℕ) : excess k H = excess k J := by
  classical
  unfold excess
  apply Fintype.sum_equiv b.toEquiv
  intro x
  apply Fintype.sum_equiv b.toEquiv
  intro y
  change (if x = y then 0 else w H x y - k) = (if b x = b y then 0 else w J (b x) (b y) - k)
  simp only [b.injective.eq_iff, w_iso b x y]

private theorem vol_iso (b : H ≃g J) : vol H = vol J := by
  classical
  rw [vol_eq_twice_card_edges, vol_eq_twice_card_edges, b.card_edgeFinset_eq]

/-- Every logical point has an incident logical line, so a flag embedding
places each of its seven points in the support. -/
private theorem point_has_line : ∀ p : Fin 7, ∃ l : Fin 8, F2Inc p l := by decide +kernel

namespace Packing

open Classical in
/-- A trident-free host has a peeled, flag-free quotient on all its block labels.
The degree bound is pointwise, including on the isolated labels. -/
theorem exists_peeled_quotient (P : Packing V 25) (G : SimpleGraph V) (hfree : tri.graph.Free G) :
    ∃ Q : SimpleGraph (Fin P.blocks.card),
      (∀ e : (Fin 7 ⊕ Fin 8) ↪ Fin P.blocks.card, ¬ F2Flags Q e) ∧
      excess 1 Q ≤ excess 1 (P.quotient G) ∧
      vol (P.quotient G) ≤ vol Q + 2 * (Fintype.card tri.Vertex + 16) * P.blocks.card ∧
      ∀ v, Q.degree v ≤ (P.quotient G).maxDegree := by
  classical
  obtain ⟨R, hsub, hmin, hcost⟩ :=
    exists_peeled_graph (P.quotient G) (Fintype.card tri.Vertex + 16)
  have hno (e : (Fin 7 ⊕ Fin 8) ↪ P.I) (hf : F2Flags R e) : False := by
    have hd (p : Fin 7) : Fintype.card tri.Vertex + 16 ≤ R.degree (e (.inl p)) := by
      obtain ⟨l, hl⟩ := point_has_line p
      exact hmin _ (hf p l hl).left_mem_support
    have hblow : blow 25 R ≤ blow 25 (P.quotient G) := fun _ _ h => hsub h
    exact hfree (((tri_cap_converse R e hf hd).mono_right hblow).trans
      (P.blow_quotient_isContained G))
  let b : Fin P.blocks.card ≃ P.I := P.blocks.equivFin.symm
  let Q := R.comap b
  let i : Q ≃g R := Iso.comap b R
  refine ⟨Q, ?_, (excess_iso i 1).le.trans (excess_mono hsub 1), ?_, ?_⟩
  · intro e hf
    exact hno (e.trans b.toEmbedding) hf
  · rw [vol_iso i]
    simpa only [I, Fintype.card_coe] using hcost
  · intro v
    calc Q.degree v = R.degree (i v) := (i.degree_eq v).symm
         _ ≤ (P.quotient G).degree (i v) := degree_le_of_le hsub
         _ ≤ _ := (P.quotient G).degree_le_maxDegree _

end Packing
end Trident.Descent
