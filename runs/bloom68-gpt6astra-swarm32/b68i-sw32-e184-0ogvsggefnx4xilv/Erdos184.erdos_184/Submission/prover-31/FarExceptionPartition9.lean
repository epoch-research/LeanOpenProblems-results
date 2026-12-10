import FormalConjecturesUtil

/-!
# Far-rank edge packets and their exact graph partition

This file provides the graph-theoretic packet bookkeeping for separating comparable,
exceptional far, and remaining far edges. It contains no decomposition conjecture assumption.
-/

open scoped BigOperators Classical

noncomputable section

namespace FarExceptionPartition9

variable {V : Type*} [Fintype V]

/-- The vertices in one prescribed rank class. -/
def bin (ρ : V → ℕ) (j : ℕ) : Finset V :=
  Finset.univ.filter (fun v ↦ ρ v = j)

/-- Neighbors in a prescribed rank class, counted in the original graph. -/
def packet (G : SimpleGraph V) (ρ : V → ℕ) (j : ℕ) (v : V) : Finset V :=
  Finset.univ.filter (fun u ↦ G.Adj v u ∧ ρ u = j)

@[simp] theorem mem_bin (ρ : V → ℕ) (j : ℕ) (v : V) :
    v ∈ bin ρ j ↔ ρ v = j := by
  simp [bin]

@[simp] theorem mem_packet (G : SimpleGraph V) (ρ : V → ℕ) (j : ℕ) (v u : V) :
    u ∈ packet G ρ j v ↔ G.Adj v u ∧ ρ u = j := by
  simp [packet]

theorem packet_subset_bin (G : SimpleGraph V) (ρ : V → ℕ) (j : ℕ) (v : V) :
    packet G ρ j v ⊆ bin ρ j := by
  intro u hu
  exact (mem_bin ρ j u).2 ((mem_packet G ρ j v u).1 hu).2

theorem packet_mono {G B : SimpleGraph V} (hBG : B ≤ G)
    (ρ : V → ℕ) (j : ℕ) (v : V) :
    packet B ρ j v ⊆ packet G ρ j v := by
  intro u hu
  rcases (mem_packet B ρ j v u).1 hu with ⟨hvu, hρ⟩
  exact (mem_packet G ρ j v u).2 ⟨hBG hvu, hρ⟩

theorem packet_card_le_degree (G : SimpleGraph V) (ρ : V → ℕ) (j : ℕ) (v : V) :
    (packet G ρ j v).card ≤ G.degree v := by
  rw [← G.card_neighborFinset_eq_degree]
  apply Finset.card_le_card
  intro u hu
  exact (G.mem_neighborFinset v u).2 ((mem_packet G ρ j v u).1 hu).1

/-- Each original bin-incidence is counted once from its other endpoint. -/
theorem packet_mass_eq (G : SimpleGraph V) (ρ : V → ℕ) (j : ℕ) :
    ∑ v : V, (packet G ρ j v).card = ∑ u ∈ bin ρ j, G.degree u := by
  simp only [packet, Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    (∑ u : V, ∑ v : V, if G.Adj v u ∧ ρ u = j then (1 : ℕ) else 0) =
        (∑ u : V, if ρ u = j then G.degree u else 0) := by
      apply Finset.sum_congr rfl
      intro u _
      by_cases hu : ρ u = j
      · simp only [hu, and_true, if_true]
        rw [← G.card_neighborFinset_eq_degree]
        have heq : G.neighborFinset u = Finset.univ.filter (fun v ↦ G.Adj v u) := by
          ext v
          simp only [G.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
          exact G.adj_comm _ _
        rw [heq, Finset.card_filter]
      · simp [hu]
    _ = ∑ u ∈ bin ρ j, G.degree u := by simp [bin, Finset.sum_filter]

/-- The packet mass uses only the original degree cap on the lower bin. -/
theorem packet_mass_le (G : SimpleGraph V) (ρ : V → ℕ) (D : ℕ → ℕ)
    (hdegree : ∀ v, G.degree v ≤ D (ρ v)) (j : ℕ) :
    ∑ v : V, (packet G ρ j v).card ≤ (bin ρ j).card * D j := by
  rw [packet_mass_eq]
  calc
    ∑ u ∈ bin ρ j, G.degree u ≤ ∑ u ∈ bin ρ j, D j := by
      apply Finset.sum_le_sum
      intro u hu
      simpa only [(mem_bin ρ j u).1 hu] using hdegree u
    _ = (bin ρ j).card * D j := by simp

/-- Edges whose endpoint ranks differ by at least the chosen gap. -/
def farGraph (B : SimpleGraph V) (ρ : V → ℕ) (h : ℕ) : SimpleGraph V where
  Adj v u := B.Adj v u ∧ (ρ u + h ≤ ρ v ∨ ρ v + h ≤ ρ u)
  symm := ⟨fun _ _ huv ↦ ⟨B.adj_symm huv.1, huv.2.symm⟩⟩
  loopless := ⟨fun _ hv ↦ B.irrefl hv.1⟩

omit [Fintype V] in
@[simp] theorem farGraph_adj (B : SimpleGraph V) (ρ : V → ℕ) (h : ℕ) (v u : V) :
    (farGraph B ρ h).Adj v u ↔
      B.Adj v u ∧ (ρ u + h ≤ ρ v ∨ ρ v + h ≤ ρ u) := Iff.rfl

omit [Fintype V] in
theorem farGraph_le (B : SimpleGraph V) (ρ : V → ℕ) (h : ℕ) :
    farGraph B ρ h ≤ B := fun _ _ hvu ↦ hvu.1

/-- An exceptional direction goes from a high endpoint toward its large original lower packet. -/
def exceptionDir (G B : SimpleGraph V) (ρ : V → ℕ) (D : ℕ → ℕ) (h : ℕ)
    (v u : V) : Prop :=
  B.Adj v u ∧ ρ u + h ≤ ρ v ∧ D (ρ u) ^ 2 ≤ (packet G ρ (ρ u) v).card

/-- The actual exception graph, using eligible edges but ORIGINAL packet thresholds. -/
def exceptionGraph (G B : SimpleGraph V) (ρ : V → ℕ) (D : ℕ → ℕ)
    (h : ℕ) : SimpleGraph V where
  Adj v u := exceptionDir G B ρ D h v u ∨ exceptionDir G B ρ D h u v
  symm := ⟨fun _ _ ↦ Or.symm⟩
  loopless := ⟨fun v hv ↦ by
    rcases hv with hv | hv <;> exact B.irrefl hv.1⟩

@[simp] theorem exceptionGraph_adj (G B : SimpleGraph V) (ρ : V → ℕ)
    (D : ℕ → ℕ) (h : ℕ) (v u : V) :
    (exceptionGraph G B ρ D h).Adj v u ↔
      exceptionDir G B ρ D h v u ∨ exceptionDir G B ρ D h u v := Iff.rfl

theorem exceptionDir_asymm (G B : SimpleGraph V) (ρ : V → ℕ) (D : ℕ → ℕ)
    {h : ℕ} (hh : 0 < h) {v u : V} (hvu : exceptionDir G B ρ D h v u) :
    ¬ exceptionDir G B ρ D h u v := by
  intro huv
  have h₁ := hvu.2.1
  have h₂ := huv.2.1
  omega

theorem exceptionGraph_le_far (G B : SimpleGraph V) (ρ : V → ℕ)
    (D : ℕ → ℕ) (h : ℕ) :
    exceptionGraph G B ρ D h ≤ farGraph B ρ h := by
  intro v u hvu
  rcases hvu with hvu | huv
  · exact ⟨hvu.1, Or.inl hvu.2.1⟩
  · exact ⟨B.adj_symm huv.1, Or.inr huv.2.1⟩

theorem exceptionGraph_le (G B : SimpleGraph V) (ρ : V → ℕ)
    (D : ℕ → ℕ) (h : ℕ) :
    exceptionGraph G B ρ D h ≤ B :=
  (exceptionGraph_le_far G B ρ D h).trans (farGraph_le B ρ h)

/-- Eligible comparable edges. -/
def comparableGraph (B : SimpleGraph V) (ρ : V → ℕ) (h : ℕ) : SimpleGraph V :=
  B \ farGraph B ρ h

/-- Far eligible edges whose original lower packets are not large. -/
def remainderGraph (G B : SimpleGraph V) (ρ : V → ℕ) (D : ℕ → ℕ)
    (h : ℕ) : SimpleGraph V :=
  farGraph B ρ h \ exceptionGraph G B ρ D h

theorem remainderGraph_le (G B : SimpleGraph V) (ρ : V → ℕ)
    (D : ℕ → ℕ) (h : ℕ) : remainderGraph G B ρ D h ≤ B := by
  intro v u hvu
  exact hvu.1.1

/-- An actual eligible edge in a high-to-low remaining packet certifies that its original
packet was below threshold. This keeps the distinction between original and residual counts. -/
theorem remainder_adj_original_packet_lt (G B : SimpleGraph V) (ρ : V → ℕ)
    (D : ℕ → ℕ) (h : ℕ) {v u : V}
    (hvu : (remainderGraph G B ρ D h).Adj v u) (hr : ρ u + h ≤ ρ v) :
    (packet G ρ (ρ u) v).card < D (ρ u) ^ 2 := by
  by_contra hn
  have hd : D (ρ u) ^ 2 ≤ (packet G ρ (ρ u) v).card := Nat.le_of_not_gt hn
  exact hvu.2 (Or.inl ⟨hvu.1.1, hr, hd⟩)



/-- All original edges in a large high-to-low bin packet disappear from the remainder. -/
theorem remainder_packet_eq_empty_of_large (G B : SimpleGraph V) (ρ : V → ℕ)
    (D : ℕ → ℕ) (h j : ℕ) (v : V) (hr : j + h ≤ ρ v)
    (hlarge : D j ^ 2 ≤ (packet G ρ j v).card) :
    packet (remainderGraph G B ρ D h) ρ j v = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro u hu
  rcases (mem_packet _ ρ j v u).1 hu with ⟨hvu, huj⟩
  have hlt := remainder_adj_original_packet_lt G B ρ D h hvu (by simpa [huj] using hr)
  rw [huj] at hlt
  exact (Nat.not_lt_of_ge hlarge) hlt

/-- The remaining far graph has a small actual lower-bin neighborhood. -/
theorem remainder_packet_card_lt {G B : SimpleGraph V} (hBG : B ≤ G)
    (ρ : V → ℕ) (D : ℕ → ℕ) (h j : ℕ) (v : V) (hr : j + h ≤ ρ v)
    (hD : 0 < D j) :
    (packet (remainderGraph G B ρ D h) ρ j v).card < D j ^ 2 := by
  by_cases hb : D j ^ 2 ≤ (packet G ρ j v).card
  · rw [remainder_packet_eq_empty_of_large G B ρ D h j v hr hb]
    simpa using pow_pos hD 2
  · exact lt_of_le_of_lt
      (Finset.card_le_card (packet_mono ((remainderGraph_le G B ρ D h).trans hBG) ρ j v))
      (Nat.lt_of_not_ge hb)

theorem remainder_degree_le {G B : SimpleGraph V} (hBG : B ≤ G)
    (ρ : V → ℕ) (D : ℕ → ℕ) (h : ℕ) (v : V) :
    (remainderGraph G B ρ D h).degree v ≤ G.degree v :=
  SimpleGraph.degree_le_of_le ((remainderGraph_le G B ρ D h).trans hBG)

/-- The three actual simple graphs cover the eligible graph exactly. -/
theorem graph_partition (G B : SimpleGraph V) (ρ : V → ℕ) (D : ℕ → ℕ) (h : ℕ) :
    comparableGraph B ρ h ⊔ exceptionGraph G B ρ D h ⊔
      remainderGraph G B ρ D h = B := by
  ext v u
  have hXF := exceptionGraph_le_far G B ρ D h
  have hFB := farGraph_le B ρ h
  simp only [SimpleGraph.sup_adj, comparableGraph, remainderGraph, SimpleGraph.sdiff_adj]
  constructor
  · rintro ((hv | hv) | hv)
    · exact hv.1
    · exact hFB (hXF hv)
    · exact hFB hv.1
  · intro hv
    by_cases hf : (farGraph B ρ h).Adj v u
    · by_cases hx : (exceptionGraph G B ρ D h).Adj v u
      · exact Or.inl (Or.inr hx)
      · exact Or.inr ⟨hf, hx⟩
    · exact Or.inl (Or.inl ⟨hv, hf⟩)

omit [Fintype V] in
theorem comparable_disjoint_far (B : SimpleGraph V) (ρ : V → ℕ) (h : ℕ) :
    Disjoint (comparableGraph B ρ h) (farGraph B ρ h) := by
  apply disjoint_iff_inf_le.mpr
  intro v u hvu
  exact hvu.1.2 hvu.2

theorem comparable_disjoint_exception (G B : SimpleGraph V) (ρ : V → ℕ)
    (D : ℕ → ℕ) (h : ℕ) :
    Disjoint (comparableGraph B ρ h) (exceptionGraph G B ρ D h) :=
  (comparable_disjoint_far B ρ h).mono_right (exceptionGraph_le_far G B ρ D h)

theorem comparable_disjoint_remainder (G B : SimpleGraph V) (ρ : V → ℕ)
    (D : ℕ → ℕ) (h : ℕ) :
    Disjoint (comparableGraph B ρ h) (remainderGraph G B ρ D h) := by
  apply (comparable_disjoint_far B ρ h).mono_right
  intro v u hvu
  exact hvu.1

theorem exception_disjoint_remainder (G B : SimpleGraph V) (ρ : V → ℕ)
    (D : ℕ → ℕ) (h : ℕ) :
    Disjoint (exceptionGraph G B ρ D h) (remainderGraph G B ρ D h) := by
  apply disjoint_iff_inf_le.mpr
  intro v u hvu
  exact hvu.2.2 hvu.1

/-- A ready-to-use exact disjoint edge-set partition. -/
theorem edgeSet_partition (G B : SimpleGraph V) (ρ : V → ℕ)
    (D : ℕ → ℕ) (h : ℕ) :
    (comparableGraph B ρ h).edgeSet ∪ (exceptionGraph G B ρ D h).edgeSet ∪
      (remainderGraph G B ρ D h).edgeSet = B.edgeSet ∧
    Disjoint (comparableGraph B ρ h).edgeSet (exceptionGraph G B ρ D h).edgeSet ∧
    Disjoint (comparableGraph B ρ h).edgeSet (remainderGraph G B ρ D h).edgeSet ∧
    Disjoint (exceptionGraph G B ρ D h).edgeSet (remainderGraph G B ρ D h).edgeSet := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [SimpleGraph.edgeSet_sup] using
      congrArg SimpleGraph.edgeSet (graph_partition G B ρ D h)
  · exact SimpleGraph.disjoint_edgeSet.mpr (comparable_disjoint_exception G B ρ D h)
  · exact SimpleGraph.disjoint_edgeSet.mpr (comparable_disjoint_remainder G B ρ D h)
  · exact SimpleGraph.disjoint_edgeSet.mpr (exception_disjoint_remainder G B ρ D h)

/-- A ready-to-use exact finite edge partition, with pairwise disjointness. -/
theorem edgeFinset_partition (G B : SimpleGraph V) (ρ : V → ℕ)
    (D : ℕ → ℕ) (h : ℕ) :
    (comparableGraph B ρ h).edgeFinset ∪ (exceptionGraph G B ρ D h).edgeFinset ∪
      (remainderGraph G B ρ D h).edgeFinset = B.edgeFinset ∧
    Disjoint (comparableGraph B ρ h).edgeFinset (exceptionGraph G B ρ D h).edgeFinset ∧
    Disjoint (comparableGraph B ρ h).edgeFinset (remainderGraph G B ρ D h).edgeFinset ∧
    Disjoint (exceptionGraph G B ρ D h).edgeFinset (remainderGraph G B ρ D h).edgeFinset := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [SimpleGraph.edgeFinset_sup] using
      congrArg (fun H : SimpleGraph V ↦ H.edgeFinset) (graph_partition G B ρ D h)
  · exact SimpleGraph.disjoint_edgeFinset.mpr (comparable_disjoint_exception G B ρ D h)
  · exact SimpleGraph.disjoint_edgeFinset.mpr (comparable_disjoint_remainder G B ρ D h)
  · exact SimpleGraph.disjoint_edgeFinset.mpr (exception_disjoint_remainder G B ρ D h)

/-- The outgoing neighbors in the genuine reverse exceptional orientation. -/
def exceptionOutNeighbors (G B : SimpleGraph V) (ρ : V → ℕ) (D : ℕ → ℕ)
    (h : ℕ) (v : V) : Finset V :=
  Finset.univ.filter (exceptionDir G B ρ D h v)

@[simp] theorem mem_exceptionOutNeighbors (G B : SimpleGraph V) (ρ : V → ℕ)
    (D : ℕ → ℕ) (h : ℕ) (v u : V) :
    u ∈ exceptionOutNeighbors G B ρ D h v ↔ exceptionDir G B ρ D h v u := by
  simp [exceptionOutNeighbors]

/-- The large ORIGINAL packet, or zero when this is not an exceptional rank direction. -/
def largePacket (G : SimpleGraph V) (ρ : V → ℕ) (D : ℕ → ℕ)
    (h j : ℕ) (v : V) : ℕ :=
  if j + h ≤ ρ v ∧ D j ^ 2 ≤ (packet G ρ j v).card then
    (packet G ρ j v).card else 0

theorem largePacket_le (G : SimpleGraph V) (ρ : V → ℕ) (D : ℕ → ℕ)
    (h j : ℕ) (v : V) :
    largePacket G ρ D h j v ≤ (packet G ρ j v).card := by
  unfold largePacket
  split <;> omega

theorem largePacket_zero_or_large (G : SimpleGraph V) (ρ : V → ℕ)
    (D : ℕ → ℕ) (h j : ℕ) (v : V) :
    largePacket G ρ D h j v = 0 ∨ D j ^ 2 ≤ largePacket G ρ D h j v := by
  unfold largePacket
  split_ifs with hc
  · exact Or.inr hc.2
  · exact Or.inl rfl

theorem largePacket_mass_le (G : SimpleGraph V) (ρ : V → ℕ) (D : ℕ → ℕ)
    (hdegree : ∀ v, G.degree v ≤ D (ρ v)) (h j : ℕ) :
    ∑ v : V, largePacket G ρ D h j v ≤ (bin ρ j).card * D j := by
  exact (Finset.sum_le_sum (fun v _ ↦ largePacket_le G ρ D h j v)).trans
    (packet_mass_le G ρ D hdegree j)

/-- Exact rank-fiber formula for the ACTUAL oriented exception degree. -/
theorem exception_outdegree_eq (G B : SimpleGraph V) (ρ : V → ℕ) (D : ℕ → ℕ)
    (h : ℕ) (I : Finset ℕ) (hI : ∀ u, ρ u ∈ I) (v : V) :
    (exceptionOutNeighbors G B ρ D h v).card =
      ∑ j ∈ I, if j + h ≤ ρ v ∧ D j ^ 2 ≤ (packet G ρ j v).card then
        (packet B ρ j v).card else 0 := by
  have hfiber := Finset.card_eq_sum_card_fiberwise
    (s := exceptionOutNeighbors G B ρ D h v) (t := I) (f := ρ)
    (fun u _ ↦ hI u)
  rw [hfiber]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hc : j + h ≤ ρ v ∧ D j ^ 2 ≤ (packet G ρ j v).card
  · rw [if_pos hc]
    congr 1
    ext u
    simp only [Finset.mem_filter, mem_exceptionOutNeighbors, mem_packet]
    constructor
    · rintro ⟨hvu, huj⟩
      exact ⟨hvu.1, huj⟩
    · rintro ⟨hvu, huj⟩
      refine ⟨⟨hvu, ?_, ?_⟩, huj⟩
      · simpa only [huj] using hc.1
      · simpa only [huj] using hc.2
  · rw [if_neg hc]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hu, huj⟩
    have hdir := (mem_exceptionOutNeighbors G B ρ D h v u).1 hu
    apply hc
    simpa only [huj] using hdir.2

/-- Original large packets dominate the degree of the ACTUAL reverse orientation.
This is the direct input to a packet-profile theorem. -/
theorem exception_outdegree_le {G B : SimpleGraph V} (hBG : B ≤ G)
    (ρ : V → ℕ) (D : ℕ → ℕ) (h : ℕ)
    (I : Finset ℕ) (hI : ∀ u, ρ u ∈ I) (v : V) :
    (exceptionOutNeighbors G B ρ D h v).card ≤
      ∑ j ∈ I, largePacket G ρ D h j v := by
  rw [exception_outdegree_eq G B ρ D h I hI v]
  apply Finset.sum_le_sum
  intro j _
  unfold largePacket
  split_ifs
  · exact Finset.card_le_card (packet_mono hBG ρ j v)
  · exact le_rfl

/-- The natural direction of remaining far edges goes from low rank to high rank. -/
def remainderDir (G B : SimpleGraph V) (ρ : V → ℕ) (D : ℕ → ℕ) (h : ℕ)
    (v u : V) : Prop :=
  (remainderGraph G B ρ D h).Adj v u ∧ ρ v + h ≤ ρ u

theorem remainderDir_asymm (G B : SimpleGraph V) (ρ : V → ℕ) (D : ℕ → ℕ)
    {h : ℕ} (hh : 0 < h) {v u : V} (hvu : remainderDir G B ρ D h v u) :
    ¬ remainderDir G B ρ D h u v := by
  intro huv
  have h₁ := hvu.2
  have h₂ := huv.2
  omega

theorem remainder_adj_iff_direction (G B : SimpleGraph V) (ρ : V → ℕ)
    (D : ℕ → ℕ) (h : ℕ) (v u : V) :
    (remainderGraph G B ρ D h).Adj v u ↔
      remainderDir G B ρ D h v u ∨ remainderDir G B ρ D h u v := by
  constructor
  · intro hvu
    rcases hvu.1.2 with hdown | hup
    · exact Or.inr ⟨(remainderGraph G B ρ D h).adj_symm hvu, hdown⟩
    · exact Or.inl ⟨hvu, hup⟩
  · rintro (hvu | huv)
    · exact hvu.1
    · exact (remainderGraph G B ρ D h).adj_symm huv.1

/-- Summing lower-bin packets counts the earlier incoming neighbors exactly. -/
theorem packet_range_sum_eq (G : SimpleGraph V) (ρ : V → ℕ) (m : ℕ) (v : V) :
    ∑ j ∈ Finset.range (m + 1), (packet G ρ j v).card =
      (Finset.univ.filter (fun u ↦ G.Adj v u ∧ ρ u ≤ m)).card := by
  have h := Finset.sum_card_fiberwise_eq_card_filter
    (G.neighborFinset v) (Finset.range (m + 1)) ρ
  convert h using 1
  · apply Finset.sum_congr rfl
    intro j _
    congr 1
    ext u
    simp only [mem_packet, Finset.mem_filter, G.mem_neighborFinset]
  · congr 1
    ext u
    simp only [Finset.mem_filter, G.mem_neighborFinset, Finset.mem_range,
      Finset.mem_univ, true_and, Nat.lt_add_one_iff]

/-- The all-earlier-centers bound needed for lifetime internal-label frequencies. -/
theorem remainder_lower_neighbor_bound {G B : SimpleGraph V} (hBG : B ≤ G)
    (ρ : V → ℕ) (D : ℕ → ℕ) (h m : ℕ) (v : V)
    (hr : m + h ≤ ρ v) (hD : ∀ j ≤ m, 0 < D j) :
    (Finset.univ.filter (fun u ↦ (remainderGraph G B ρ D h).Adj v u ∧
      ρ u ≤ m)).card ≤ ∑ j ∈ Finset.range (m + 1), D j ^ 2 := by
  rw [← packet_range_sum_eq]
  apply Finset.sum_le_sum
  intro j hj
  have hjm : j ≤ m := Nat.lt_add_one_iff.mp (Finset.mem_range.mp hj)
  exact (remainder_packet_card_lt hBG ρ D h j v (by omega) (hD j hjm)).le



/-- The finite set of ranks actually used by the vertex type. -/
def ranks (ρ : V → ℕ) : Finset ℕ := Finset.univ.image ρ

@[simp] theorem rank_mem_ranks (ρ : V → ℕ) (v : V) : ρ v ∈ ranks ρ := by
  exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩

/-- Bin cardinalities over any finite rank set count exactly the vertices in those bins. -/
theorem sum_card_bin_eq (ρ : V → ℕ) (I : Finset ℕ) :
    ∑ j ∈ I, (bin ρ j).card = (Finset.univ.filter (fun v ↦ ρ v ∈ I)).card := by
  exact Finset.sum_card_fiberwise_eq_card_filter Finset.univ I ρ

theorem sum_card_bin_le (ρ : V → ℕ) (I : Finset ℕ) :
    ∑ j ∈ I, (bin ρ j).card ≤ Fintype.card V := by
  rw [sum_card_bin_eq]
  exact Finset.card_le_univ _

theorem sum_card_bin_eq_card (ρ : V → ℕ) (I : Finset ℕ) (hI : ∀ v, ρ v ∈ I) :
    ∑ j ∈ I, (bin ρ j).card = Fintype.card V := by
  rw [sum_card_bin_eq]
  simp [hI]

theorem exception_outdegree_le_ranks {G B : SimpleGraph V} (hBG : B ≤ G)
    (ρ : V → ℕ) (D : ℕ → ℕ) (h : ℕ) (v : V) :
    (exceptionOutNeighbors G B ρ D h v).card ≤
      ∑ j ∈ ranks ρ, largePacket G ρ D h j v :=
  exception_outdegree_le hBG ρ D h (ranks ρ) (rank_mem_ranks ρ) v

/-- Restricting eligible edges also restricts the genuine exception orientation. -/
theorem exceptionOutNeighbors_mono (G : SimpleGraph V) {B B' : SimpleGraph V}
    (hBB : B ≤ B') (ρ : V → ℕ) (D : ℕ → ℕ) (h : ℕ) (v : V) :
    exceptionOutNeighbors G B ρ D h v ⊆ exceptionOutNeighbors G B' ρ D h v := by
  intro u hu
  have hd := (mem_exceptionOutNeighbors G B ρ D h v u).1 hu
  exact (mem_exceptionOutNeighbors G B' ρ D h v u).2 ⟨hBB hd.1, hd.2⟩

omit [Fintype V] in
/-- The comparable part has the expected strict two-sided rank bound. -/
theorem comparableGraph_adj_iff (B : SimpleGraph V) (ρ : V → ℕ) (h : ℕ) (v u : V) :
    (comparableGraph B ρ h).Adj v u ↔
      B.Adj v u ∧ ρ u < ρ v + h ∧ ρ v < ρ u + h := by
  simp only [comparableGraph, SimpleGraph.sdiff_adj, farGraph_adj]
  constructor
  · rintro ⟨hB, hn⟩
    refine ⟨hB, ?_, ?_⟩
    · exact Nat.lt_of_not_ge (fun hr ↦ hn ⟨hB, Or.inr hr⟩)
    · exact Nat.lt_of_not_ge (fun hr ↦ hn ⟨hB, Or.inl hr⟩)
  · rintro ⟨hB, h₁, h₂⟩
    refine ⟨hB, ?_⟩
    rintro ⟨_, hdown | hup⟩ <;> omega

/-- The actual outgoing far star used by a lower-rank center. -/
def remainderOutNeighbors (G B : SimpleGraph V) (ρ : V → ℕ) (D : ℕ → ℕ)
    (h : ℕ) (v : V) : Finset V :=
  Finset.univ.filter (remainderDir G B ρ D h v)

@[simp] theorem mem_remainderOutNeighbors (G B : SimpleGraph V) (ρ : V → ℕ)
    (D : ℕ → ℕ) (h : ℕ) (v u : V) :
    u ∈ remainderOutNeighbors G B ρ D h v ↔ remainderDir G B ρ D h v u := by
  simp [remainderOutNeighbors]

theorem remainder_outdegree_le {G B : SimpleGraph V} (hBG : B ≤ G)
    (ρ : V → ℕ) (D : ℕ → ℕ) (h : ℕ) (v : V) :
    (remainderOutNeighbors G B ρ D h v).card ≤ G.degree v := by
  rw [← G.card_neighborFinset_eq_degree]
  apply Finset.card_le_card
  intro u hu
  have hd := (mem_remainderOutNeighbors G B ρ D h v u).1 hu
  exact (G.mem_neighborFinset v u).2
    (hBG ((remainderGraph_le G B ρ D h) hd.1))

/-- The future-head count may be expressed using the directed center stars instead of adjacency. -/
theorem remainder_incoming_bin_eq_packet (G B : SimpleGraph V) (ρ : V → ℕ)
    (D : ℕ → ℕ) (h j : ℕ) (v : V) (hr : j + h ≤ ρ v) :
    Finset.univ.filter (fun u ↦ remainderDir G B ρ D h u v ∧ ρ u = j) =
      packet (remainderGraph G B ρ D h) ρ j v := by
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_packet]
  constructor
  · rintro ⟨huv, huj⟩
    exact ⟨(remainderGraph G B ρ D h).adj_symm huv.1, huj⟩
  · rintro ⟨hvu, huj⟩
    refine ⟨⟨(remainderGraph G B ρ D h).adj_symm hvu, ?_⟩, huj⟩
    simpa only [huj] using hr

theorem remainder_incoming_bin_card_lt {G B : SimpleGraph V} (hBG : B ≤ G)
    (ρ : V → ℕ) (D : ℕ → ℕ) (h j : ℕ) (v : V)
    (hr : j + h ≤ ρ v) (hD : 0 < D j) :
    (Finset.univ.filter (fun u ↦ remainderDir G B ρ D h u v ∧ ρ u = j)).card < D j ^ 2 := by
  rw [remainder_incoming_bin_eq_packet G B ρ D h j v hr]
  exact remainder_packet_card_lt hBG ρ D h j v hr hD

end FarExceptionPartition9
