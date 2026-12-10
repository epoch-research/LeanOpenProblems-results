import Submission.FarStarPairing

/-!
# Original-edge ledger for pairing oriented stars

All ledger entries are unordered physical edges in `Sym2 V`, not auxiliary
certificates. Each complete outgoing star is paired just once. Asymmetry of the
orientation makes every original edge belong to a unique center, so distinct
pair tokens, distinct parity remainders, and pairs versus remainders are
edge-disjoint globally. The finite-family statements do not require a finite
ambient type. The graph bridge specializes them to a finite simple graph and
bounds the parent module's incident budget by the actual graph degree.
-/

universe u

namespace FarStarPairingGraph

open FinitePairing12 FarStarPairing

variable {V : Type u} [DecidableEq V]
variable (N : V → Finset V) (P : ∀ v, Pairing (N v))

/-- The original unordered edges of one complete outgoing star. -/
def starEdges (c : V) : Finset (Sym2 V) :=
  (N c).image fun v => s(c, v)

/-- The two original edges consumed by a pair token. -/
def pairEdges (e : Token N) : Finset (Sym2 V) :=
  (heads N P e).image fun v => s(e.1, v)

/-- The original edge, if any, left by pairing the whole star once. -/
def parityEdges (c : V) : Finset (Sym2 V) :=
  (P c).rest.image fun v => s(c, v)

@[simp] lemma mem_starEdges {c : V} {a : Sym2 V} :
    a ∈ starEdges N c ↔ ∃ v ∈ N c, s(c, v) = a :=
  Finset.mem_image

@[simp] lemma mem_pairEdges {e : Token N} {a : Sym2 V} :
    a ∈ pairEdges N P e ↔ ∃ v ∈ heads N P e, s(e.1, v) = a :=
  Finset.mem_image

@[simp] lemma mem_parityEdges {c : V} {a : Sym2 V} :
    a ∈ parityEdges N P c ↔ ∃ v ∈ (P c).rest, s(c, v) = a :=
  Finset.mem_image

@[simp] lemma card_starEdges (c : V) : (starEdges N c).card = (N c).card := by
  exact Finset.card_image_of_injective _ fun _ _ h => Sym2.congr_right.mp h

@[simp] lemma card_pairEdges (e : Token N) : (pairEdges N P e).card = 2 := by
  unfold pairEdges
  rw [Finset.card_image_of_injective _ (fun _ _ h => Sym2.congr_right.mp h)]
  exact card_heads N P e

@[simp] lemma card_parityEdges (c : V) :
    (parityEdges N P c).card = (P c).rest.card := by
  exact Finset.card_image_of_injective _ fun _ _ h => Sym2.congr_right.mp h

lemma card_parityEdges_eq_mod (c : V) :
    (parityEdges N P c).card = (N c).card % 2 := by
  rw [card_parityEdges, (P c).rest_card]

lemma card_parityEdges_le_one (c : V) : (parityEdges N P c).card ≤ 1 := by
  rw [card_parityEdges]
  exact (P c).rest_card_le_one

lemma pairEdges_subset_starEdges (e : Token N) :
    pairEdges N P e ⊆ starEdges N e.1 :=
  Finset.image_subset_image (heads_subset N P e)

lemma parityEdges_subset_starEdges (c : V) :
    parityEdges N P c ⊆ starEdges N c :=
  Finset.image_subset_image (P c).rest_subset

/-- Exact partition of a star into its parity remainder and all its pair edges. -/
lemma starEdges_eq_parity_union_pairs (c : V) :
    starEdges N c = parityEdges N P c ∪
      Finset.univ.biUnion (fun i : Fin ((N c).card / 2) => pairEdges N P ⟨c, i⟩) := by
  ext a
  constructor
  · intro ha
    obtain ⟨v, hv, rfl⟩ := (mem_starEdges N).mp ha
    rcases (P c).mem_iff_rest_or_pair2.mp hv with hr | ⟨i, hi⟩
    · exact Finset.mem_union_left _ ((mem_parityEdges N P).mpr ⟨v, hr, rfl⟩)
    · apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ _, (mem_pairEdges N P).mpr ⟨v, hi, rfl⟩⟩
  · intro ha
    rcases Finset.mem_union.mp ha with hr | hp
    · exact parityEdges_subset_starEdges N P c hr
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp
      exact pairEdges_subset_starEdges N P ⟨c, i⟩ hi

omit [DecidableEq V] in
/-- An orientation forbids identifying an edge with one having reversed endpoints. -/
lemma oriented_edge_eq_iff
    (hasym : ∀ c v, v ∈ N c → c ∉ N v) {c v d w : V}
    (hcv : v ∈ N c) (hdw : w ∈ N d) :
    s(c, v) = s(d, w) ↔ c = d ∧ v = w := by
  constructor
  · intro h
    rcases Sym2.eq_iff.mp h with he | he
    · exact he
    · exfalso
      apply hasym c v hcv
      rw [he.1, he.2]
      exact hdw
  · rintro ⟨rfl, rfl⟩
    rfl

lemma starEdges_disjoint
    (hasym : ∀ c v, v ∈ N c → c ∉ N v) {c d : V} (hcd : c ≠ d) :
    Disjoint (starEdges N c) (starEdges N d) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  obtain ⟨v, hv, hva⟩ := (mem_starEdges N).mp ha
  obtain ⟨w, hw, hwa⟩ := (mem_starEdges N).mp hb
  exact hcd ((oriented_edge_eq_iff N hasym hv hw).mp (hva.trans hwa.symm)).1

/-- Distinct tokens never consume the same original unordered edge. -/
lemma pairEdges_disjoint
    (hasym : ∀ c v, v ∈ N c → c ∉ N v) {e f : Token N} (hef : e ≠ f) :
    Disjoint (pairEdges N P e) (pairEdges N P f) := by
  rcases e with ⟨c, i⟩
  rcases f with ⟨d, j⟩
  apply Finset.disjoint_left.mpr
  intro a ha hb
  obtain ⟨v, hv, hva⟩ := (mem_pairEdges N P).mp ha
  obtain ⟨w, hw, hwa⟩ := (mem_pairEdges N P).mp hb
  obtain ⟨hcd, hvw⟩ := (oriented_edge_eq_iff N hasym
    (heads_subset N P ⟨c, i⟩ hv) (heads_subset N P ⟨d, j⟩ hw)).mp
      (hva.trans hwa.symm)
  dsimp only at hcd
  subst d
  subst w
  have hij : i = j := (P c).index_eq_of_mem_pair2 hv hw
  exact hef (congrArg (Sigma.mk c) hij)

lemma parityEdges_disjoint
    (hasym : ∀ c v, v ∈ N c → c ∉ N v) {c d : V} (hcd : c ≠ d) :
    Disjoint (parityEdges N P c) (parityEdges N P d) :=
  (starEdges_disjoint N hasym hcd).mono
    (parityEdges_subset_starEdges N P c) (parityEdges_subset_starEdges N P d)

/-- A pair cannot consume any parity edge, even one from another center. -/
lemma pairEdges_disjoint_parityEdges
    (hasym : ∀ c v, v ∈ N c → c ∉ N v) (e : Token N) (c : V) :
    Disjoint (pairEdges N P e) (parityEdges N P c) := by
  rcases e with ⟨d, i⟩
  apply Finset.disjoint_left.mpr
  intro a ha hb
  obtain ⟨v, hv, hva⟩ := (mem_pairEdges N P).mp ha
  obtain ⟨w, hw, hwa⟩ := (mem_parityEdges N P).mp hb
  obtain ⟨hdc, hvw⟩ := (oriented_edge_eq_iff N hasym
    (heads_subset N P ⟨d, i⟩ hv) ((P c).rest_subset hw)).mp
      (hva.trans hwa.symm)
  dsimp only at hdc
  subst d
  subst w
  exact Finset.disjoint_left.mp ((P c).pair2_disjoint_rest i) hv hw

/-- The ledger for any finite family of centers, with all pairs of each star included. -/
lemma starEdges_biUnion_eq (C : Finset V) :
    C.biUnion (starEdges N) = C.biUnion (parityEdges N P) ∪
      (tokensOn N C).biUnion (pairEdges N P) := by
  ext a
  constructor
  · intro ha
    obtain ⟨c, hc, hca⟩ := Finset.mem_biUnion.mp ha
    rw [starEdges_eq_parity_union_pairs N P] at hca
    rcases Finset.mem_union.mp hca with hr | hp
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨c, hc, hr⟩)
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨⟨c, i⟩, (mem_tokensOn N).mpr hc, hi⟩)
  · intro ha
    rcases Finset.mem_union.mp ha with hr | hp
    · obtain ⟨c, hc, hca⟩ := Finset.mem_biUnion.mp hr
      exact Finset.mem_biUnion.mpr ⟨c, hc, parityEdges_subset_starEdges N P c hca⟩
    · obtain ⟨e, he, hea⟩ := Finset.mem_biUnion.mp hp
      exact Finset.mem_biUnion.mpr
        ⟨e.1, (mem_tokensOn N).mp he, pairEdges_subset_starEdges N P e hea⟩

lemma parityEdges_biUnion_disjoint_pairEdges_biUnion
    (hasym : ∀ c v, v ∈ N c → c ∉ N v) (C : Finset V) (E : Finset (Token N)) :
    Disjoint (C.biUnion (parityEdges N P)) (E.biUnion (pairEdges N P)) := by
  apply (Finset.disjoint_biUnion_left _ _ _).mpr
  intro c _
  apply (Finset.disjoint_biUnion_right _ _ _).mpr
  intro e _
  exact (pairEdges_disjoint_parityEdges N P hasym e c).symm

/-- There is at most one original parity edge per center, without any rank subdivision. -/
lemma parityEdges_biUnion_card_le (C : Finset V) :
    (C.biUnion (parityEdges N P)).card ≤ C.card := by
  calc
    (C.biUnion (parityEdges N P)).card ≤ ∑ c ∈ C, (parityEdges N P c).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ C, 1 :=
      Finset.sum_le_sum fun c _ => card_parityEdges_le_one N P c
    _ = C.card := by simp

lemma parityEdges_biUnion_card
    (hasym : ∀ c v, v ∈ N c → c ∉ N v) (C : Finset V) :
    (C.biUnion (parityEdges N P)).card = ∑ c ∈ C, (P c).rest.card := by
  have hd : (C : Set V).PairwiseDisjoint (parityEdges N P) :=
    fun _ _ _ _ hcd => parityEdges_disjoint N P hasym hcd
  rw [Finset.card_biUnion hd]
  simp only [card_parityEdges]

lemma pairEdges_biUnion_card
    (hasym : ∀ c v, v ∈ N c → c ∉ N v) (E : Finset (Token N)) :
    (E.biUnion (pairEdges N P)).card = 2 * E.card := by
  have hd : (E : Set (Token N)).PairwiseDisjoint (pairEdges N P) :=
    fun _ _ _ _ hef => pairEdges_disjoint N P hasym hef
  rw [Finset.card_biUnion hd]
  simp [Nat.mul_comm]

/-- Exact original-edge count for a finite family of fully paired stars. -/
lemma starEdges_biUnion_card
    (hasym : ∀ c v, v ∈ N c → c ∉ N v) (C : Finset V) :
    (C.biUnion (starEdges N)).card =
      (∑ c ∈ C, (P c).rest.card) + 2 * (tokensOn N C).card := by
  rw [starEdges_biUnion_eq N P,
    Finset.card_union_of_disjoint
      (parityEdges_biUnion_disjoint_pairEdges_biUnion N P hasym C (tokensOn N C)),
    parityEdges_biUnion_card N P hasym, pairEdges_biUnion_card N P hasym]

section Graph

variable (G : SimpleGraph V)

omit [DecidableEq V] in
lemma not_mem_self (hadj : ∀ c v, v ∈ N c → G.Adj c v) (v : V) : v ∉ N v := by
  intro hv
  exact G.irrefl (hadj v v hv)

lemma center_not_mem_heads (hadj : ∀ c v, v ∈ N c → G.Adj c v) (e : Token N) :
    e.1 ∉ heads N P e := by
  intro he
  exact not_mem_self N G hadj e.1 (heads_subset N P e he)

/-- In a simple graph each token has exactly three distinct internal labels. -/
lemma card_labels (hadj : ∀ c v, v ∈ N c → G.Adj c v) (e : Token N) :
    (labels N P e).card = 3 := by
  rw [labels, Finset.card_insert_of_notMem (center_not_mem_heads N P G hadj e),
    card_heads]

variable [Fintype V] [DecidableRel G.Adj]

@[simp] lemma mem_incoming {v c : V} : c ∈ incoming N v ↔ v ∈ N c := by
  simp [incoming]

lemma outgoing_disjoint_incoming
    (hasym : ∀ c v, v ∈ N c → c ∉ N v) (v : V) :
    Disjoint (N v) (incoming N v) := by
  apply Finset.disjoint_left.mpr
  intro c hc hcv
  exact hasym v c hc ((mem_incoming N).mp hcv)

omit [DecidableEq V] in
lemma outgoing_subset_neighborFinset
    (hadj : ∀ c v, v ∈ N c → G.Adj c v) (v : V) :
    N v ⊆ G.neighborFinset v := by
  intro w hw
  exact (G.mem_neighborFinset v w).mpr (hadj v w hw)

lemma incoming_subset_neighborFinset
    (hadj : ∀ c v, v ∈ N c → G.Adj c v) (v : V) :
    incoming N v ⊆ G.neighborFinset v := by
  intro c hc
  exact (G.mem_neighborFinset v c).mpr (G.adj_symm (hadj c v ((mem_incoming N).mp hc)))

omit [DecidableEq V] in
lemma outgoing_card_le_degree
    (hadj : ∀ c v, v ∈ N c → G.Adj c v) (v : V) :
    (N v).card ≤ G.degree v :=
  Finset.card_le_card (outgoing_subset_neighborFinset N G hadj v)

/-- The numerical incident budget in the parent is bounded by actual graph degree. -/
lemma incident_card_le_degree
    (hadj : ∀ c v, v ∈ N c → G.Adj c v)
    (hasym : ∀ c v, v ∈ N c → c ∉ N v) (v : V) :
    (N v).card + (incoming N v).card ≤ G.degree v := by
  calc
    (N v).card + (incoming N v).card = (N v ∪ incoming N v).card :=
      (Finset.card_union_of_disjoint (outgoing_disjoint_incoming N hasym v)).symm
    _ ≤ (G.neighborFinset v).card := Finset.card_le_card
      (Finset.union_subset (outgoing_subset_neighborFinset N G hadj v)
        (incoming_subset_neighborFinset N G hadj v))
    _ = G.degree v := G.card_neighborFinset_eq_degree v

lemma neighborFinset_eq_outgoing_union_incoming
    (horient : ∀ c v, G.Adj c v ↔ v ∈ N c ∨ c ∈ N v) (v : V) :
    G.neighborFinset v = N v ∪ incoming N v := by
  ext w
  simp only [G.mem_neighborFinset, Finset.mem_union, mem_incoming, horient]

lemma incident_card_eq_degree
    (hasym : ∀ c v, v ∈ N c → c ∉ N v)
    (horient : ∀ c v, G.Adj c v ↔ v ∈ N c ∨ c ∈ N v) (v : V) :
    (N v).card + (incoming N v).card = G.degree v := by
  rw [← G.card_neighborFinset_eq_degree,
    neighborFinset_eq_outgoing_union_incoming N G horient,
    Finset.card_union_of_disjoint (outgoing_disjoint_incoming N hasym v)]

lemma starEdges_subset_edgeFinset
    (hadj : ∀ c v, v ∈ N c → G.Adj c v) (c : V) :
    starEdges N c ⊆ G.edgeFinset := by
  intro a ha
  obtain ⟨v, hv, rfl⟩ := (mem_starEdges N).mp ha
  exact SimpleGraph.mem_edgeFinset.mpr (G.mem_edgeSet.mpr (hadj c v hv))

lemma pairEdges_subset_edgeFinset
    (hadj : ∀ c v, v ∈ N c → G.Adj c v) (e : Token N) :
    pairEdges N P e ⊆ G.edgeFinset :=
  (pairEdges_subset_starEdges N P e).trans (starEdges_subset_edgeFinset N G hadj e.1)

lemma parityEdges_subset_edgeFinset
    (hadj : ∀ c v, v ∈ N c → G.Adj c v) (c : V) :
    parityEdges N P c ⊆ G.edgeFinset :=
  (parityEdges_subset_starEdges N P c).trans (starEdges_subset_edgeFinset N G hadj c)

omit [DecidableEq V] in
@[simp] lemma tokensOn_univ : tokensOn N Finset.univ = Finset.univ := by
  ext e
  simp only [mem_tokensOn, Finset.mem_univ]

lemma all_parityEdges_card_le :
    (Finset.univ.biUnion (parityEdges N P)).card ≤ Fintype.card V := by
  simpa using parityEdges_biUnion_card_le N P Finset.univ

lemma all_parityEdges_disjoint_pairEdges
    (hasym : ∀ c v, v ∈ N c → c ∉ N v) :
    Disjoint (Finset.univ.biUnion (parityEdges N P))
      (Finset.univ.biUnion (pairEdges N P)) :=
  parityEdges_biUnion_disjoint_pairEdges_biUnion N P hasym Finset.univ Finset.univ

lemma edgeFinset_eq_biUnion_starEdges
    (horient : ∀ c v, G.Adj c v ↔ v ∈ N c ∨ c ∈ N v) :
    G.edgeFinset = Finset.univ.biUnion (starEdges N) := by
  ext a
  refine Sym2.ind (fun c v => ?_) a
  constructor
  · intro ha
    have hcv := G.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp ha)
    rcases (horient c v).mp hcv with hv | hc
    · exact Finset.mem_biUnion.mpr
        ⟨c, Finset.mem_univ _, (mem_starEdges N).mpr ⟨v, hv, rfl⟩⟩
    · exact Finset.mem_biUnion.mpr
        ⟨v, Finset.mem_univ _, (mem_starEdges N).mpr ⟨c, hc, Sym2.eq_swap⟩⟩
  · intro ha
    obtain ⟨d, _, hd⟩ := Finset.mem_biUnion.mp ha
    exact starEdges_subset_edgeFinset N G
      (fun c v hv => (horient c v).mpr (Or.inl hv)) d hd

/-- The complete original graph edge set is exactly the parity/pair ledger. -/
lemma edgeFinset_eq_parity_union_pairs
    (horient : ∀ c v, G.Adj c v ↔ v ∈ N c ∨ c ∈ N v) :
    G.edgeFinset = Finset.univ.biUnion (parityEdges N P) ∪
      Finset.univ.biUnion (pairEdges N P) := by
  rw [edgeFinset_eq_biUnion_starEdges N G horient, starEdges_biUnion_eq N P, tokensOn_univ]

/-- Exact counting of actual physical edges: parity edges plus two per pair token. -/
lemma edgeFinset_card_eq
    (hasym : ∀ c v, v ∈ N c → c ∉ N v)
    (horient : ∀ c v, G.Adj c v ↔ v ∈ N c ∨ c ∈ N v) :
    G.edgeFinset.card = (Finset.univ.biUnion (parityEdges N P)).card +
      2 * Fintype.card (Token N) := by
  rw [edgeFinset_eq_parity_union_pairs N P G horient,
    Finset.card_union_of_disjoint (all_parityEdges_disjoint_pairEdges N P hasym),
    pairEdges_biUnion_card N P hasym, Finset.card_univ]

lemma edgeFinset_card_eq_sum
    (hasym : ∀ c v, v ∈ N c → c ∉ N v)
    (horient : ∀ c v, G.Adj c v ↔ v ∈ N c ∨ c ∈ N v) :
    G.edgeFinset.card = (∑ c : V, (P c).rest.card) + 2 * Fintype.card (Token N) := by
  rw [edgeFinset_card_eq N P G hasym horient, parityEdges_biUnion_card N P hasym]

include P in
lemma edgeFinset_card_le
    (hasym : ∀ c v, v ∈ N c → c ∉ N v)
    (horient : ∀ c v, G.Adj c v ↔ v ∈ N c ∨ c ∈ N v) :
    G.edgeFinset.card ≤ Fintype.card V + 2 * Fintype.card (Token N) := by
  rw [edgeFinset_card_eq N P G hasym horient]
  exact Nat.add_le_add_right (all_parityEdges_card_le N P) _

lemma labelCount_le_degree
    (hadj : ∀ c v, v ∈ N c → G.Adj c v)
    (hasym : ∀ c v, v ∈ N c → c ∉ N v) (C : Finset V) (v : V) :
    labelCount N P C v ≤ G.degree v :=
  (labelCount_le_incident N P C v).trans (incident_card_le_degree N G hadj hasym v)

/-- Graph-degree version of the parent's all-ever lifetime frequency bound. -/
lemma lifetime_labelCount_le_of_degree
    (hadj : ∀ c v, v ∈ N c → G.Adj c v)
    (hasym : ∀ c v, v ∈ N c → c ∉ N v) (rank : V → ℕ)
    (hdegree : ∀ v, G.degree v ≤ OwnedBankScales.D (rank v))
    (hcap : ∀ i v, ((atRank rank i).filter fun c => v ∈ N c).card ≤
      OwnedBankScales.D i ^ 2) (j : ℕ) (v : V) :
    labelCount N P (before rank j) v ≤ 2 * OwnedBankScales.D j ^ 2 :=
  FarStarPairing.lifetime_labelCount_le N P rank
    (fun w => (incident_card_le_degree N G hadj hasym w).trans (hdegree w)) hcap j v

/-- Graph-degree version of the parent's one-bin frequency bound. -/
lemma bin_labelCount_le_of_degree
    (hadj : ∀ c v, v ∈ N c → G.Adj c v) (rank : V → ℕ)
    (hup : ∀ c v, v ∈ N c → rank c < rank v)
    (hdegree : ∀ v, G.degree v ≤ OwnedBankScales.D (rank v))
    (hcap : ∀ i v, ((atRank rank i).filter fun c => v ∈ N c).card ≤
      OwnedBankScales.D i ^ 2) (j : ℕ) (v : V) :
    labelCount N P (atRank rank j) v ≤ OwnedBankScales.D j ^ 2 :=
  FarStarPairing.bin_labelCount_le N P rank hup
    (fun w => (outgoing_card_le_degree N G hadj w).trans (hdegree w)) hcap j v

end Graph

end FarStarPairingGraph
