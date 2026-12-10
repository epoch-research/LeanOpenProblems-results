import FormalConjecturesUtil

/-!
# Initial exceptional-edge deletion with a protected reservoir

Partition the original graph into a reserved subgraph, unreserved edges touching designated
low/bad vertices, and eligible unreserved edges avoiding those vertices. Reserved edges are
never deleted, even when a reserved terminal is low or bad. The paid edge count is charged
to original endpoint degrees, with no double-counting or disjointness requirement on the
low/bad sets. This module is finite graph bookkeeping only.
-/

namespace InitialDeletion23

universe u

variable {V : Type u}

/-- The edges of a graph incident with a specified vertex set. -/
def incident (G : SimpleGraph V) (X : Finset V) : SimpleGraph V where
  Adj v w := G.Adj v w ∧ (v ∈ X ∨ w ∈ X)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

instance instDecidableRelIncident [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    DecidableRel (incident G X).Adj := by
  change DecidableRel (fun v w => G.Adj v w ∧ (v ∈ X ∨ w ∈ X))
  infer_instance

@[simp] lemma incident_adj (G : SimpleGraph V) (X : Finset V) (v w : V) :
    (incident G X).Adj v w ↔ G.Adj v w ∧ (v ∈ X ∨ w ∈ X) := Iff.rfl

lemma incident_le (G : SimpleGraph V) (X : Finset V) : incident G X ≤ G :=
  fun _ _ h => h.1

lemma incident_mono {G H : SimpleGraph V} {X Y : Finset V}
    (hGH : G ≤ H) (hXY : X ⊆ Y) : incident G X ≤ incident H Y := by
  intro v w h
  exact ⟨hGH h.1, h.2.imp (fun hx => hXY hx) (fun hx => hXY hx)⟩

variable [DecidableEq V]

/-- All unreserved edges incident with at least one low or bad vertex. -/
def paid (G S : SimpleGraph V) (low bad : Finset V) : SimpleGraph V :=
  incident (G \ S) (low ∪ bad)

/-- Eligible edges avoid both the reserved graph and every low/bad endpoint. -/
def eligible (G S : SimpleGraph V) (low bad : Finset V) : SimpleGraph V :=
  (G \ S) \ paid G S low bad

instance instDecidableRelPaid (G S : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel S.Adj] (low bad : Finset V) :
    DecidableRel (paid G S low bad).Adj := by
  unfold paid
  infer_instance

instance instDecidableRelEligible (G S : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel S.Adj] (low bad : Finset V) :
    DecidableRel (eligible G S low bad).Adj := by
  unfold eligible
  infer_instance

@[simp] lemma paid_adj (G S : SimpleGraph V) (low bad : Finset V) (v w : V) :
    (paid G S low bad).Adj v w ↔
      G.Adj v w ∧ ¬ S.Adj v w ∧ (v ∈ low ∨ v ∈ bad ∨ w ∈ low ∨ w ∈ bad) := by
  simp only [paid, incident_adj, SimpleGraph.sdiff_adj, Finset.mem_union]
  tauto

@[simp] lemma eligible_adj (G S : SimpleGraph V) (low bad : Finset V) (v w : V) :
    (eligible G S low bad).Adj v w ↔
      G.Adj v w ∧ ¬ S.Adj v w ∧ v ∉ low ∧ v ∉ bad ∧ w ∉ low ∧ w ∉ bad := by
  simp only [eligible, SimpleGraph.sdiff_adj, paid_adj]
  tauto

lemma paid_le_sdiff (G S : SimpleGraph V) (low bad : Finset V) :
    paid G S low bad ≤ G \ S := incident_le _ _

lemma paid_le (G S : SimpleGraph V) (low bad : Finset V) :
    paid G S low bad ≤ G := (paid_le_sdiff G S low bad).trans sdiff_le

lemma eligible_le_sdiff (G S : SimpleGraph V) (low bad : Finset V) :
    eligible G S low bad ≤ G \ S := sdiff_le

lemma eligible_le (G S : SimpleGraph V) (low bad : Finset V) :
    eligible G S low bad ≤ G := (eligible_le_sdiff G S low bad).trans sdiff_le

lemma reserved_disjoint_paid (G S : SimpleGraph V) (low bad : Finset V) :
    Disjoint S (paid G S low bad) := by
  apply SimpleGraph.disjoint_left.mpr
  intro v w hs hp
  exact ((paid_adj G S low bad v w).mp hp).2.1 hs

lemma reserved_disjoint_eligible (G S : SimpleGraph V) (low bad : Finset V) :
    Disjoint S (eligible G S low bad) := by
  apply SimpleGraph.disjoint_left.mpr
  intro v w hs he
  exact ((eligible_adj G S low bad v w).mp he).2.1 hs

lemma paid_disjoint_eligible (G S : SimpleGraph V) (low bad : Finset V) :
    Disjoint (paid G S low bad) (eligible G S low bad) := by
  apply SimpleGraph.disjoint_left.mpr
  intro v w hp he
  exact he.2 hp

lemma paid_sup_eligible (G S : SimpleGraph V) (low bad : Finset V) :
    paid G S low bad ⊔ eligible G S low bad = G \ S := by
  rw [sup_comm]
  exact sdiff_sup_cancel (paid_le_sdiff G S low bad)

/-- Exact original graph partition; all reserved edges stay in the first part. -/
lemma reserved_sup_paid_sup_eligible (G S : SimpleGraph V) (hS : S ≤ G)
    (low bad : Finset V) :
    S ⊔ paid G S low bad ⊔ eligible G S low bad = G := by
  rw [sup_assoc, paid_sup_eligible, sup_comm]
  exact sdiff_sup_cancel hS

lemma edgeSet_partition (G S : SimpleGraph V) (hS : S ≤ G) (low bad : Finset V) :
    G.edgeSet = S.edgeSet ∪ (paid G S low bad).edgeSet ∪
      (eligible G S low bad).edgeSet := by
  conv_lhs => rw [← reserved_sup_paid_sup_eligible G S hS low bad]
  simp only [SimpleGraph.edgeSet_sup]

lemma pairwise_disjoint_edgeSet (G S : SimpleGraph V) (low bad : Finset V) :
    Disjoint S.edgeSet (paid G S low bad).edgeSet ∧
      Disjoint S.edgeSet (eligible G S low bad).edgeSet ∧
      Disjoint (paid G S low bad).edgeSet (eligible G S low bad).edgeSet := by
  simp only [SimpleGraph.disjoint_edgeSet]
  exact ⟨reserved_disjoint_paid G S low bad, reserved_disjoint_eligible G S low bad,
    paid_disjoint_eligible G S low bad⟩

lemma eligible_avoids {G S : SimpleGraph V} {low bad : Finset V} {v w : V}
    (h : (eligible G S low bad).Adj v w) :
    v ∉ low ∧ v ∉ bad ∧ w ∉ low ∧ w ∉ bad :=
  ((eligible_adj G S low bad v w).mp h).2.2

section Finite

variable [Fintype V] (G S : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel S.Adj]

lemma edgeFinset_incident (X : Finset V) :
    (incident G X).edgeFinset = X.biUnion (fun v => G.incidenceFinset v) := by
  ext e
  induction e using Sym2.ind with
  | _ v w =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, incident_adj,
      Finset.mem_biUnion, SimpleGraph.mem_incidenceFinset,
      SimpleGraph.mk'_mem_incidenceSet_iff]
    aesop

lemma card_incident_le (X : Finset V) :
    (incident G X).edgeFinset.card ≤ ∑ v ∈ X, G.degree v := by
  rw [edgeFinset_incident]
  simpa only [SimpleGraph.card_incidenceFinset_eq_degree] using
    (Finset.card_biUnion_le (s := X) (t := fun v => G.incidenceFinset v))

/-- The paid cost is charged only to original degrees, even when the two sets overlap. -/
theorem card_paid_le (low bad : Finset V) :
    (paid G S low bad).edgeFinset.card ≤
      (∑ v ∈ low, G.degree v) + ∑ v ∈ bad, G.degree v := by
  calc
    (paid G S low bad).edgeFinset.card ≤ (incident G (low ∪ bad)).edgeFinset.card :=
      Finset.card_le_card (SimpleGraph.edgeFinset_mono (incident_mono sdiff_le (by rfl)))
    _ ≤ ∑ v ∈ low ∪ bad, G.degree v := card_incident_le G _
    _ ≤ (∑ v ∈ low, G.degree v) + ∑ v ∈ bad, G.degree v := by
      have h := Finset.sum_union_inter (s₁ := low) (s₂ := bad) (f := fun v => G.degree v)
      omega

/-- A uniform original-degree cutoff gives the usual low-bin plus bad-owner budget. -/
theorem card_paid_le_cutoff (low bad : Finset V) (D : ℕ)
    (hlow : ∀ v ∈ low, G.degree v ≤ D) :
    (paid G S low bad).edgeFinset.card ≤
      D * Fintype.card V + ∑ v ∈ bad, G.degree v := by
  have hlowSum : (∑ v ∈ low, G.degree v) ≤ D * Fintype.card V := by
    calc
      (∑ v ∈ low, G.degree v) ≤ ∑ _v ∈ low, D := Finset.sum_le_sum hlow
      _ = low.card * D := by simp
      _ ≤ Fintype.card V * D := Nat.mul_le_mul_right D (Finset.card_le_univ low)
      _ = D * Fintype.card V := Nat.mul_comm _ _
  exact (card_paid_le G S low bad).trans (Nat.add_le_add_right hlowSum _)

lemma edgeFinset_partition (hS : S ≤ G) (low bad : Finset V) :
    G.edgeFinset = S.edgeFinset ∪ (paid G S low bad).edgeFinset ∪
      (eligible G S low bad).edgeFinset := by
  ext e
  simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset]
  have h := congrArg (fun X : Set (Sym2 V) => e ∈ X) (edgeSet_partition G S hS low bad)
  simpa only [Set.mem_union] using (Iff.of_eq h)

lemma card_edgeFinset_partition (hS : S ≤ G) (low bad : Finset V) :
    G.edgeFinset.card = S.edgeFinset.card + (paid G S low bad).edgeFinset.card +
      (eligible G S low bad).edgeFinset.card := by
  have hdis := pairwise_disjoint_edgeSet G S low bad
  have hSP : Disjoint S.edgeFinset (paid G S low bad).edgeFinset := by
    simpa only [← Finset.disjoint_coe, SimpleGraph.coe_edgeFinset] using hdis.1
  have hSE : Disjoint S.edgeFinset (eligible G S low bad).edgeFinset := by
    simpa only [← Finset.disjoint_coe, SimpleGraph.coe_edgeFinset] using hdis.2.1
  have hPE : Disjoint (paid G S low bad).edgeFinset (eligible G S low bad).edgeFinset := by
    simpa only [← Finset.disjoint_coe, SimpleGraph.coe_edgeFinset] using hdis.2.2
  have hSPE : Disjoint (S.edgeFinset ∪ (paid G S low bad).edgeFinset)
      (eligible G S low bad).edgeFinset := Finset.disjoint_union_left.mpr ⟨hSE, hPE⟩
  rw [edgeFinset_partition G S hS low bad, Finset.card_union_of_disjoint hSPE,
    Finset.card_union_of_disjoint hSP]

end Finite

end InitialDeletion23
