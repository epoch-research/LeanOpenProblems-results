import Submission.Global.Weights
import Submission.PackOps

/-! Amortized accounting on the residual graph. The vertex type stays fixed;
retirement permanently removes the credit at a newly isolated vertex. -/

noncomputable section
open scoped Classical
open SimpleGraph

namespace EG.Global

variable {V : Type*} {G : SimpleGraph V}

def rest (P : Pack G) : SimpleGraph V := G.deleteEdges (P.used : Set (Sym2 V))

lemma rest_le (P : Pack G) : rest P ≤ G := deleteEdges_le _

variable [Fintype V]

lemma mem_GEdges {e : Sym2 V} : e ∈ GEdges G ↔ e ∈ G.edgeSet := mem_edgeFinset

lemma used_subset (P : Pack G) : P.used ⊆ GEdges G :=
  fun _ he ↦ mem_edgeFinset.mpr (Pack.mem_edges he)

lemma rest_edges (P : Pack G) : GEdges (rest P) = GEdges G \ P.used := by
  ext e
  rw [mem_GEdges, Finset.mem_sdiff, mem_GEdges]
  simp only [rest, edgeSet_deleteEdges, Set.mem_sdiff, Finset.mem_coe]

lemma rest_smaller (P : Pack G) (h : P.used.Nonempty) : (GEdges (rest P)).card < (GEdges G).card := by
  rw [rest_edges, Finset.card_sdiff_of_subset (used_subset P)]
  have := Finset.card_le_card (used_subset P)
  have := h.card_pos
  omega

/-- The budget remaining on the fixed vertex set. -/
def potential (D : ℕ) (G : SimpleGraph V) : ℝ := ∑ v, mass D (G.degree v)

lemma potential_nonneg (D : ℕ) (G : SimpleGraph V) : 0 ≤ potential D G :=
  Finset.sum_nonneg (fun _ _ ↦ mass_nonneg ..)

lemma potential_le (D : ℕ) (G : SimpleGraph V) :
    potential D G ≤ (D + ∑' j, weight j) * (Fintype.card V : ℝ) := by
  unfold potential
  calc ∑ v, mass D (G.degree v) ≤ ∑ _ : V, (D + ∑' j, weight j) := Finset.sum_le_sum fun _ _ ↦ mass_le ..
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_comm]

/-- A nonempty partial packing whose cost is paid by the potential difference. -/
def PaidStep (D : ℕ) (G : SimpleGraph V) : Prop := ∃ P : Pack G, P.used.Nonempty ∧
  (P.parts.card : ℝ) + potential D (rest P) ≤ potential D G

/-- All degree charges decrease monotonically under deletion, so we can just
sum lower bounds on the savings at a chosen set `B`. -/
private lemma collect (D : ℕ) (P : Pack G) (B : Finset V) (fee : V → ℝ)
    (hpay : ∀ v ∈ B, mass D ((rest P).degree v) + fee v ≤ mass D (G.degree v)) :
    ∑ v ∈ B, fee v ≤ potential D G - potential D (rest P) := by
  let diff := fun v ↦ mass D (G.degree v) - mass D ((rest P).degree v)
  have hdiff (v) : 0 ≤ diff v := sub_nonneg.mpr (mass_mono D (degree_le_of_le (rest_le P)))
  calc ∑ v ∈ B, fee v ≤ ∑ v ∈ B, diff v := Finset.sum_le_sum fun v hv ↦ le_sub_iff_add_le'.mpr (hpay v hv)
    _ ≤ ∑ v, diff v := Finset.sum_le_univ_sum_of_nonneg hdiff
    _ = _ := Finset.sum_sub_distrib _ _

private lemma rest_degree_lt (P : Pack G) {v b : V} (he : s(v,b) ∈ P.used) :
    (rest P).degree v < G.degree v := by
  have hs : (rest P).neighborFinset v ⊆ G.neighborFinset v := by
    intro x hx
    exact (G.mem_neighborFinset v x).mpr (rest_le P (((rest P).mem_neighborFinset v x).mp hx))
  apply Finset.card_lt_card ((Finset.ssubset_iff_of_subset hs).mpr ⟨b, ?_, ?_⟩)
  · exact (G.mem_neighborFinset v b).mpr (Pack.mem_edges he)
  · intro h
    exact (deleteEdges_adj.mp (((rest P).mem_neighborFinset v b).mp h)).2 he

/-- Retired vertices had positive degree and now have degree zero. -/
lemma retirement_step (D : ℕ) (P : Pack G) (R : Finset V) (hn : R.Nonempty)
    (hr : ∀ v ∈ R, 0 < G.degree v) (hc : CoversAt P R) (hcost : P.parts.card ≤ D * R.card) :
    PaidStep D G := by
  have hz (v) (hv : v ∈ R) : (rest P).degree v = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro ha
    obtain ⟨b,hb⟩ := ((rest P).degree_pos_iff_exists_adj v).mp ha
    have hh := deleteEdges_adj.mp hb
    exact hh.2 (hc v hv b hh.1)
  obtain ⟨v, hv⟩ := hn
  obtain ⟨b,hb⟩ := (G.degree_pos_iff_exists_adj v).mp (hr v hv)
  refine ⟨P, ⟨s(v,b), hc v hv b hb⟩, ?_⟩
  have hpaid := collect D P R (fun _ ↦ (D : ℝ)) fun x hx ↦ by
    rw [hz x hx]; exact mass_retire D (hr x hx)
  have hcost' : (P.parts.card : ℝ) ≤ (D : ℝ)*R.card := by exact_mod_cast hcost
  simp only [Finset.sum_const, nsmul_eq_mul, mul_comm (R.card : ℝ)] at hpaid
  linarith

/-- Cover all incident edges of a bounded, positive-degree vertex singly.
We need not do anything to vertices that are already isolated. -/
lemma bounded_step (D : ℕ) (v : V) (hv : 0 < G.degree v) (hd : G.degree v ≤ D) : PaidStep D G := by
  let E := G.incidenceFinset v
  have he : ∀ e ∈ E, e ∈ G.edgeSet := fun e h ↦ G.incidenceSet_subset v ((G.mem_incidenceFinset v e).mp h)
  let P := Pack.singles E he
  apply retirement_step D P {v} (Finset.singleton_nonempty v)
  · simpa using hv
  · intro a ha b hab
    obtain rfl := Finset.mem_singleton.mp ha
    rw [show P.used = E from Pack.used_singles ..]
    exact (G.mem_incidenceFinset a _).mpr ((G.mem_incidenceSet a b).mpr hab)
  · simpa [P, E] using (Pack.card_singles E he).trans ((G.card_incidenceFinset_eq_degree v).le.trans hd)

/-- Removing all the edges of the common cycle takes at least one neighbor
away from each vertex of `B`. Its total weight thus pays for the one piece. -/
lemma cycle_step (D : ℕ) (B : Finset V) (hB : B.Nonempty) {z : V} (c : G.Walk z z)
    (hc : c.IsCycle) (hs : B ⊆ c.support.toFinset) (hw : 1 ≤ ∑ v ∈ B, weight (G.degree v)) :
    PaidStep D G := by
  let P := Pack.single (show Good G c.edges.toFinset from .inl ⟨z,c,hc,rfl⟩)
  have hit (x) (hx : x ∈ B) : ∃ b, s(x,b) ∈ P.used := by
    obtain ⟨e,he,hxe⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hc.not_nil).mp (List.mem_toFinset.mp (hs hx))
    obtain ⟨b,rfl⟩ := Sym2.mem_iff_exists.mp hxe
    exact ⟨b, by simpa [P] using he⟩
  obtain ⟨v,hv⟩ := hB
  obtain ⟨b,hb⟩ := hit v hv
  refine ⟨P, ⟨_, hb⟩, ?_⟩
  have hpaid := collect D P B (fun x ↦ weight (G.degree x)) fun x hx ↦ by
    obtain ⟨b,hb⟩ := hit x hx
    exact mass_add_weight_le D (rest_degree_lt P hb)
  have hcard : P.parts.card = 1 := by simp [P]
  rw [hcard, Nat.cast_one]
  linarith

end EG.Global
