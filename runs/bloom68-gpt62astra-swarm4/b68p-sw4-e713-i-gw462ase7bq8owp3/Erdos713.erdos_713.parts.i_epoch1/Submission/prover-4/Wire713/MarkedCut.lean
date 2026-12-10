import Submission.Wire713.CleanBase
import Submission.Wire713.CoreReady

/-! # Marked edges and the one-shore deletion bound

All deletions are on the original vertex type. The marked graph is defined by
page support in the *original* host; page edges do not have to be marked. A
finite red/blue average is used both for its high-degree core and for the
edges incident with an arbitrary prescribed set of possible book roots.
-/

open Finset SimpleGraph
open scoped Classical
noncomputable section

namespace Wire713.Clean

variable {V : Type*} (G : SimpleGraph V)

/-- Page support is monotone in the host (even if the central pair is not an edge). -/
theorem strong_mono {H : SimpleGraph V} (h : H ≤ G) {T : ℕ} {x y : V}
    (hs : Strong H T x y) : Strong G T x y := by
  intro S hS
  obtain ⟨a, ha, b, hb, h₁, h₂, h₃, h₄, h₅⟩ := hs S hS
  exact ⟨a, ha, b, hb, h h₁, h h₂, h h₃, h₄, h₅⟩

/-- Exactly the host edges admitting fresh pages against every `T`-set. -/
def markedGraph (T : ℕ) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ Strong G T x y
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, strong_symm h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

@[simp] theorem markedGraph_adj {T : ℕ} {x y : V} :
    (markedGraph G T).Adj x y ↔ G.Adj x y ∧ Strong G T x y := Iff.rfl

theorem markedGraph_le (T : ℕ) : markedGraph G T ≤ G := fun _ _ h ↦ h.1

/-- The residual obtained by removing all marked edges, not their witnesses. -/
def looseGraph (T : ℕ) : SimpleGraph V := G \ markedGraph G T

@[simp] theorem looseGraph_adj {T : ℕ} {x y : V} :
    (looseGraph G T).Adj x y ↔ G.Adj x y ∧ ¬ Strong G T x y := by
  rw [looseGraph, sdiff_adj, markedGraph_adj]
  tauto

theorem looseGraph_le (T : ℕ) : looseGraph G T ≤ G := sdiff_le

theorem blocked_looseGraph (T : ℕ) : Blocked (looseGraph G T) T := by
  intro x y hxy hstrong
  exact ((looseGraph_adj G).mp hxy).2 (strong_mono G (looseGraph_le G T) hstrong)

variable [Fintype V]

theorem loose_add_marked (T : ℕ) :
    (looseGraph G T).edgeFinset.card + (markedGraph G T).edgeFinset.card = G.edgeFinset.card := by
  classical
  have he : (looseGraph G T).edgeFinset = G.edgeFinset \ (markedGraph G T).edgeFinset := by
    ext e
    rw [mem_edgeFinset, mem_sdiff, mem_edgeFinset, mem_edgeFinset]
    change e ∈ (G \ markedGraph G T).edgeSet ↔ _
    rw [edgeSet_sdiff, Set.mem_sdiff]
  rw [he]
  exact card_sdiff_add_card_eq_card (edgeFinset_mono (markedGraph_le G T))

/-- Inclusion of spanning graphs gives inclusion of every row. -/
theorem neighborFinset_mono_of_le {H : SimpleGraph V} (h : H ≤ G) (x : V) :
    H.neighborFinset x ⊆ G.neighborFinset x := fun y hy ↦
  (G.mem_neighborFinset x y).mpr (h ((H.mem_neighborFinset x y).mp hy))

/-- Simultaneous monotonicity in the host and the two (not necessarily disjoint) shores. -/
theorem cutCount_mono {H : SimpleGraph V} (h : H ≤ G) {A A' B B' : Finset V}
    (ha : A ⊆ A') (hb : B ⊆ B') : cutCount H A B ≤ cutCount G A' B' := by
  unfold cutCount
  exact (sum_le_sum fun x _ ↦ card_le_card (inter_subset_inter
    (neighborFinset_mono_of_le G h x) hb)).trans (sum_le_sum_of_subset ha)

/-- Peel low-degree vertices from a finite live set. The condition on `U` says
that vertices outside it are already isolated. A deletion is charged its *current*
degree, so the bound still holds if many rounds of peeling are necessary. -/
theorem peel_low_degree (G : SimpleGraph V) (b : ℕ) (U : Finset V)
    (hs : ∀ x y, G.Adj x y → x ∈ U) :
    ∃ H ≤ G, ∃ W ⊆ U, (∀ x y, H.Adj x y → x ∈ W) ∧ (∀ x ∈ W, b < H.degree x) ∧
      G.edgeFinset.card ≤ H.edgeFinset.card + b * U.card := by
  classical
  by_cases h : ∀ x ∈ U, b < G.degree x
  · exact ⟨G, le_rfl, U, Subset.rfl, hs, h, Nat.le_add_right ..⟩
  push Not at h
  obtain ⟨x, hx, hxdeg⟩ := h
  let H := G.deleteIncidenceSet x
  let : DecidableRel H.Adj := fun _ _ ↦ Classical.propDecidable _
  have hs' : ∀ u v, H.Adj u v → u ∈ U.erase x := by
    intro u v huv
    obtain ⟨huv', hne, _⟩ := deleteIncidenceSet_adj.mp huv
    exact mem_erase.mpr ⟨hne, hs u v huv'⟩
  obtain ⟨J, hJ, W, hW, hsJ, hdJ, heJ⟩ := peel_low_degree H b (U.erase x) hs'
  refine ⟨J, hJ.trans (G.deleteIncidenceSet_le x), W, hW.trans (erase_subset _ _), hsJ, hdJ, ?_⟩
  have hedge : H.edgeFinset.card = G.edgeFinset.card - G.degree x := by
    convert! G.card_edgeFinset_deleteIncidenceSet x using 2
    congr 1
    exact Subsingleton.elim _ _
  have hbudget : b * U.card = b * (U.erase x).card + b := by
    rw [← card_erase_add_one hx, Nat.mul_add, Nat.mul_one]
  have hcost : G.edgeFinset.card - G.degree x ≤ J.edgeFinset.card + b * (U.erase x).card :=
    hedge.symm.trans_le heJ
  omega
termination_by U.card
decreasing_by exact card_erase_lt_of_mem hx

/-- Prescribe the colors of two distinct vertices; the other colors are free. -/
private lemma quarter_states {x y : V} (hxy : x ≠ y) :
    4 * ((univ : Finset (Finset V)).filter fun R ↦ x ∈ R ∧ y ∉ R).card =
      (univ : Finset (Finset V)).card := by
  classical
  let U := ((univ : Finset V).erase x).erase y
  have hstate : ((univ : Finset (Finset V)).filter fun R ↦ x ∈ R ∧ y ∉ R).card =
      U.powerset.card := by
    refine card_bij' (fun R _ ↦ R.erase x) (fun S _ ↦ insert x S) ?_ ?_ ?_ ?_
    · intro R hR
      obtain ⟨_, hxR, hyR⟩ := mem_filter.mp hR
      apply mem_powerset.mpr
      intro z hz
      exact mem_erase.mpr ⟨fun h ↦ hyR (h ▸ (mem_erase.mp hz).2),
        mem_erase.mpr ⟨(mem_erase.mp hz).1, mem_univ _⟩⟩
    · intro S hS
      have hS' := mem_powerset.mp hS
      exact mem_filter.mpr ⟨mem_univ _, mem_insert_self .., fun hy ↦
        (mem_insert.mp hy).elim hxy.symm (fun h ↦ (mem_erase.mp (hS' h)).1 rfl)⟩
    · intro R hR
      exact insert_erase (mem_filter.mp hR).2.1
    · intro S hS
      exact erase_insert (fun hx ↦
        (mem_erase.mp (mem_erase.mp (mem_powerset.mp hS hx)).2).1 rfl)
  have hcard : U.card + 2 = Fintype.card V := by
    have h₁ := card_erase_add_one (s := (univ : Finset V)) (mem_univ x)
    have h₂ := card_erase_add_one (mem_erase.mpr ⟨hxy.symm, mem_univ y⟩ : y ∈ (univ : Finset V).erase x)
    dsimp [U]; rw [card_univ] at h₁; omega
  rw [hstate, card_powerset, card_univ, Fintype.card_finset, ← hcard, pow_add]
  omega

private lemma split_cut (P Q R : Finset V) :
    cutCount G (P ∩ R) (Q \ R) = ∑ x ∈ P, ∑ y ∈ G.neighborFinset x ∩ Q,
      if x ∈ R ∧ y ∉ R then 1 else 0 := by
  classical
  unfold cutCount
  have hP : P ∩ R = P.filter (· ∈ R) := by ext; simp
  rw [hP, sum_filter]
  apply sum_congr rfl
  intro x hx
  by_cases hxR : x ∈ R
  · simp only [hxR, true_and, if_true]
    rw [← card_filter]
    congr 1
    ext; simp [and_assoc]
  · simp [hxR]

/-- Summing over all red classes: every ordered edge from `P` to `Q`
occurs in exactly a quarter of these disjoint oriented cuts. -/
theorem sum_four_mul_cutCount (P Q : Finset V) :
    ∑ R : Finset V, 4 * cutCount G (P ∩ R) (Q \ R) =
      (univ : Finset (Finset V)).card * cutCount G P Q := by
  classical
  simp_rw [split_cut, mul_sum]
  rw [sum_comm]
  unfold cutCount
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  calc
    _ = ∑ _y ∈ G.neighborFinset x ∩ Q, (univ : Finset (Finset V)).card := by
      apply sum_congr rfl
      intro y hy
      rw [← mul_sum, ← card_filter]
      exact quarter_states ((G.mem_neighborFinset x y).mp (mem_inter.mp hy).1).ne
    _ = _ := by simp [Nat.mul_comm]

/-- Deterministic witness from the preceding finite average. -/
theorem exists_quarter_cut (P Q : Finset V) :
    ∃ A ⊆ P, ∃ B ⊆ Q, Disjoint A B ∧ cutCount G P Q ≤ 4 * cutCount G A B := by
  classical
  let f := fun R : Finset V ↦ 4 * cutCount G (P ∩ R) (Q \ R)
  obtain ⟨R, _, hR⟩ := exists_max_image univ f univ_nonempty
  refine ⟨P ∩ R, inter_subset_left, Q \ R, sdiff_subset, disjoint_left.mpr
    (fun _ h₁ h₂ ↦ (mem_sdiff.mp h₂).2 (mem_inter.mp h₁).2), ?_⟩
  apply Nat.le_of_mul_le_mul_left (c := (univ : Finset (Finset V)).card) _ (card_pos.mpr univ_nonempty)
  rw [← sum_four_mul_cutCount]
  simpa only [sum_const, smul_eq_mul] using
    (sum_le_sum (s := univ) fun R' hR' ↦ hR R' hR')

/-- If `U` supports all edges, counting both orientations in `U × U` counts each edge twice. -/
theorem cutCount_support (U : Finset V) (hs : ∀ x y, G.Adj x y → x ∈ U) :
    cutCount G U U = 2 * G.edgeFinset.card := by
  classical
  calc
    cutCount G U U = ∑ x ∈ U, G.degree x := by
      apply sum_congr rfl
      intro x _
      rw [inter_eq_left.mpr (fun y hy ↦ hs y x ((G.mem_neighborFinset x y).mp hy).symm),
        card_neighborFinset_eq_degree]
    _ = ∑ x, G.degree x := by
      apply sum_subset_zero_on_sdiff (subset_univ _) _ (fun _ _ ↦ rfl)
      intro x hx
      exact (G.degree_eq_zero x).mpr fun y hxy ↦ (mem_sdiff.mp hx).2 (hs x y hxy)
    _ = _ := G.sum_degrees_eq_twice_card_edges

/-- A marked cut after true low-degree peeling. Every vertex on either shore
has a fresh central neighbor for *every* later forbidden set (including vertices
off the cut). The cost is `b*n` edges before the factor of two for the cut. -/
theorem exists_marked_cut (T b : ℕ) :
    ∃ A B : Finset V, Disjoint A B ∧
      (∀ x ∈ A ∪ B, ∀ S : Finset V, S.card ≤ b → ∃ y ∉ S, G.Adj x y ∧ Strong G T x y) ∧
      (markedGraph G T).edgeFinset.card ≤ 2 * cutCount (markedGraph G T) A B + b * Fintype.card V := by
  classical
  let M := markedGraph G T
  obtain ⟨H, hHM, U, _, hsH, hdH, he⟩ := peel_low_degree M b univ (fun x _ _ ↦ mem_univ x)
  obtain ⟨A, hA, B, hB, hd, hcut⟩ := exists_quarter_cut H U U
  refine ⟨A, B, hd, ?_, ?_⟩
  · intro x hx S hS
    have hlarge : S.card < (H.neighborFinset x).card := hS.trans_lt
      (hdH x ((mem_union.mp hx).elim (fun h ↦ hA h) fun h ↦ hB h))
    obtain ⟨y, hy, hyS⟩ := exists_mem_notMem_of_card_lt_card hlarge
    exact ⟨y, hyS, hHM ((H.mem_neighborFinset x y).mp hy)⟩
  · rw [cutCount_support H U hsH] at hcut
    have hm : cutCount H A B ≤ cutCount M A B := cutCount_mono M hHM Subset.rfl Subset.rfl
    rw [card_univ] at he
    change M.edgeFinset.card ≤ 2 * cutCount M A B + _
    omega

/-- Convenient real-valued version of the marked estimate. Apply the ordinary
oriented `Ready` criterion in `G` itself; only the book centers need be marked. -/
theorem markedEdges_le_of_no_ready (T b : ℕ) {r : ℕ} {L : ℝ}
    (hforce : ∀ A₀ B₀ : Finset V, Disjoint A₀ B₀ → L < (cutCount G A₀ B₀ : ℝ) →
      ∃ A ⊆ A₀, ∃ B ⊆ B₀, Ready G A B r b)
    (hexcl : ∀ A B : Finset V, (∀ x ∈ A, ∀ S : Finset V, S.card ≤ b →
      ∃ y ∉ S, G.Adj x y ∧ Strong G T x y) → ¬ Ready G A B r b) :
    ((markedGraph G T).edgeFinset.card : ℝ) ≤ 2 * L + (b : ℝ) * Fintype.card V := by
  obtain ⟨A₀, B₀, hd, hfresh, he⟩ := exists_marked_cut G T b
  have hcap : (cutCount G A₀ B₀ : ℝ) ≤ L := by
    by_contra! hbig
    obtain ⟨A, hA, B, _, hr⟩ := hforce A₀ B₀ hd hbig
    exact hexcl A B (fun x hx ↦ hfresh x (mem_union_left _ (hA hx))) hr
  have hm : cutCount (markedGraph G T) A₀ B₀ ≤ cutCount G A₀ B₀ :=
    cutCount_mono G (markedGraph_le G T) Subset.rfl Subset.rfl
  calc
    _ ≤ 2 * (cutCount (markedGraph G T) A₀ B₀ : ℝ) + (b : ℝ) * Fintype.card V := by exact_mod_cast he
    _ ≤ _ := by
      have hm' : (cutCount (markedGraph G T) A₀ B₀ : ℝ) ≤ (cutCount G A₀ B₀ : ℝ) := by exact_mod_cast hm
      linarith

/-- Undirected host edges touching `P`. Internal edges of `P` occur just once. -/
def incidentEdges (P : Finset V) : Finset (Sym2 V) := P.biUnion (fun x ↦ G.incidenceFinset x)

theorem incidentEdges_subset (P : Finset V) : incidentEdges G P ⊆ G.edgeFinset :=
  biUnion_subset.mpr fun v _ ↦ G.incidenceFinset_subset v

theorem mk_mem_incidentEdges {P : Finset V} {x y : V} :
    s(x, y) ∈ incidentEdges G P ↔ G.Adj x y ∧ (x ∈ P ∨ y ∈ P) := by
  classical
  simp only [incidentEdges, mem_biUnion, mem_incidenceFinset, mk'_mem_incidenceSet_iff]
  constructor
  · rintro ⟨z, hz, hxy, rfl | rfl⟩
    · exact ⟨hxy, Or.inl hz⟩
    · exact ⟨hxy, Or.inr hz⟩
  · rintro ⟨hxy, hx | hy⟩
    · exact ⟨x, hx, hxy, Or.inl rfl⟩
    · exact ⟨y, hy, hxy, Or.inr rfl⟩

/-- Productive-shore counting uses no closure or independence assumption on `P`. -/
theorem exists_incident_cut (P : Finset V) :
    ∃ A ⊆ P, ∃ B : Finset V, Disjoint A B ∧
      (incidentEdges G P).card ≤ 4 * cutCount G A B := by
  classical
  obtain ⟨A, hA, B, _, hd, hc⟩ := exists_quarter_cut G P univ
  refine ⟨A, hA, B, hd, le_trans ?_ hc⟩
  simpa only [incidentEdges, cutCount, inter_univ, card_incidenceFinset_eq_degree,
    card_neighborFinset_eq_degree] using
    (card_biUnion_le (s := P) (t := fun x ↦ G.incidenceFinset x))

theorem incidentEdges_card_le_of_cut_bound (P : Finset V) (L : ℕ)
    (hcut : ∀ A ⊆ P, ∀ B, Disjoint A B → cutCount G A B ≤ L) :
    (incidentEdges G P).card ≤ 4 * L := by
  obtain ⟨A, hA, B, hd, h⟩ := exists_incident_cut G P
  exact h.trans (Nat.mul_le_mul_left 4 (hcut A hA B hd))

/-- Composition with a real-valued oriented cutoff such as `readyCut_of_stars`.
The predicate excluding `Ready` is needed only on subshores with point shore in `P`. -/
theorem incidentEdges_le_of_no_ready (P : Finset V) {r b : ℕ} {L : ℝ}
    (hforce : ∀ A₀ B₀ : Finset V, Disjoint A₀ B₀ → L < (cutCount G A₀ B₀ : ℝ) →
      ∃ A ⊆ A₀, ∃ B ⊆ B₀, Ready G A B r b)
    (hexcl : ∀ A ⊆ P, ∀ B, Disjoint A B → ¬ Ready G A B r b) :
    ((incidentEdges G P).card : ℝ) ≤ 4 * L := by
  obtain ⟨A₀, hA₀, B₀, hd, hc⟩ := exists_incident_cut G P
  have h₀ : (cutCount G A₀ B₀ : ℝ) ≤ L := by
    by_contra! hf
    obtain ⟨A, hA, B, _, hr⟩ := hforce A₀ B₀ hd hf
    exact hexcl A (hA.trans hA₀) B hr.disj hr
  exact (show ((incidentEdges G P).card : ℝ) ≤ 4 * (cutCount G A₀ B₀ : ℝ) by
    exact_mod_cast hc).trans (by linarith)

/-- Isolate `P`, leaving all nonincident edges unchanged. -/
def dropIncident (P : Finset V) : SimpleGraph V := G.deleteEdges (incidentEdges G P : Set (Sym2 V))

@[simp] theorem dropIncident_adj {P : Finset V} {x y : V} :
    (dropIncident G P).Adj x y ↔ G.Adj x y ∧ x ∉ P ∧ y ∉ P := by
  rw [dropIncident, deleteEdges_adj]
  change G.Adj x y ∧ s(x, y) ∉ incidentEdges G P ↔ _
  rw [mk_mem_incidentEdges]
  tauto

theorem dropIncident_le (P : Finset V) : dropIncident G P ≤ G := deleteEdges_le _

theorem dropIncident_add_incident (P : Finset V) :
    (dropIncident G P).edgeFinset.card + (incidentEdges G P).card = G.edgeFinset.card := by
  classical
  have hE : (dropIncident G P).edgeFinset = G.edgeFinset \ incidentEdges G P := by
    ext e
    rw [mem_edgeFinset, mem_sdiff, mem_edgeFinset, dropIncident, edgeSet_deleteEdges]
    rfl
  rw [hE]
  exact card_sdiff_add_card_eq_card (incidentEdges_subset G P)

/-- Host monotonicity for recomputed common-neighborhood sizes. -/
theorem codeg_mono {H : SimpleGraph V} (h : H ≤ G) (x y : V) : codeg H x y ≤ codeg G x y :=
  card_le_card (inter_subset_inter (neighborFinset_mono_of_le G h x) (neighborFinset_mono_of_le G h y))

/-- Recompute partners after *any* spanning-edge deletion; diagonal entries
need no special hypothesis. The order of the arguments is `partners G M y x`. -/
theorem partners_mono {H : SimpleGraph V} (h : H ≤ G) (M : ℕ) (y x : V) :
    partners H M y x ⊆ partners G M y x := by
  intro w hw
  obtain ⟨hxw, hr⟩ := (mem_partners H).mp hw
  exact (mem_partners G).mpr ⟨h hxw, hr.imp_right (fun hl ↦ hl.trans_le (codeg_mono G h y w))⟩

/-- Number of edges lost in a spanning deletion. -/
theorem edgeFinset_diff_card {H : SimpleGraph V} (h : H ≤ G) :
    (G.edgeFinset \ H.edgeFinset).card = G.edgeFinset.card - H.edgeFinset.card :=
  card_sdiff_of_subset (edgeFinset_mono h)

/-- One can sum ordinary finite deletion losses before taking a natural-number
difference: nesting in every component rules out truncated-subtraction errors. -/
theorem sum_edgeFinset_diff_card {ι : Type*} (I : Finset ι) (B H : ι → SimpleGraph V)
    (h : ∀ i ∈ I, H i ≤ B i) :
    ∑ i ∈ I, ((B i).edgeFinset \ (H i).edgeFinset).card =
      (∑ i ∈ I, (B i).edgeFinset.card) - (∑ i ∈ I, (H i).edgeFinset.card) := by
  calc
    _ = ∑ i ∈ I, ((B i).edgeFinset.card - (H i).edgeFinset.card) :=
      sum_congr rfl fun i hi ↦ edgeFinset_diff_card (B i) (h i hi)
    _ = _ := sum_tsub_distrib I fun i hi ↦ card_le_card (edgeFinset_mono (h i hi))

/-- Charge a deleted unordered edge to a list at *either* endpoint. There is
no need to choose a consistent orientation: double charges only improve the bound. -/
theorem edge_loss_le_sum {H : SimpleGraph V} (h : H ≤ G) (out : V → Finset V)
    (hpay : ∀ x y, G.Adj x y → ¬ H.Adj x y → y ∈ out x ∨ x ∈ out y) :
    G.edgeFinset.card - H.edgeFinset.card ≤ ∑ x, (out x).card := by
  classical
  let edges := fun x : V ↦ (out x).image fun y ↦ s(x, y)
  have hd : G.edgeFinset \ H.edgeFinset ⊆ univ.biUnion edges := by
    rintro ⟨⟨x, y⟩⟩ he
    obtain ⟨hG, hH⟩ := mem_sdiff.mp he
    have hg : G.Adj x y := (G.mem_edgeSet).mp (mem_edgeFinset.mp hG)
    have hn : ¬ H.Adj x y := fun hh ↦ hH (mem_edgeFinset.mpr ((H.mem_edgeSet).mpr hh))
    rcases hpay x y hg hn with hx | hy
    · exact mem_biUnion.mpr ⟨x, mem_univ _, mem_image.mpr ⟨y, hx, rfl⟩⟩
    · exact mem_biUnion.mpr ⟨y, mem_univ _, mem_image.mpr ⟨x, hy, Sym2.eq_swap⟩⟩
  calc
    _ = (G.edgeFinset \ H.edgeFinset).card := (edgeFinset_diff_card G h).symm
    _ ≤ (univ.biUnion edges).card := card_le_card hd
    _ ≤ ∑ x, (edges x).card := card_biUnion_le
    _ ≤ _ := sum_le_sum fun _ _ ↦ card_image_le

/-- The prospective central neighbors violating the old directed partner cap
out of `x`. This is definitionally the filter counted by `productive G M t K x`. -/
def badChoices (M t : ℕ) (x : V) : Finset V :=
  (G.neighborFinset x).filter fun y ↦ t < (partners G M y x).card

@[simp] theorem mem_badChoices {M t : ℕ} {x y : V} :
    y ∈ badChoices G M t x ↔ G.Adj x y ∧ t < (partners G M y x).card := by
  simp [badChoices]

/-- Keep an edge iff both ends survive and *both* directed partner counts in
the input graph obey the cap. In particular no changes in richness caused by
isolating `P` can increase the claimed cost or invalidate the final cap. -/
def eraseBad (P : Finset V) (M t : ℕ) : SimpleGraph V where
  Adj x y := (dropIncident G P).Adj x y ∧
    (partners G M y x).card ≤ t ∧ (partners G M x y).card ≤ t
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

@[simp] theorem eraseBad_adj {P : Finset V} {M t : ℕ} {x y : V} :
    (eraseBad G P M t).Adj x y ↔ G.Adj x y ∧ x ∉ P ∧ y ∉ P ∧
      (partners G M y x).card ≤ t ∧ (partners G M x y).card ≤ t := by
  change ((dropIncident G P).Adj x y ∧ _) ↔ _
  rw [dropIncident_adj]
  tauto

theorem eraseBad_le_dropIncident (P : Finset V) (M t : ℕ) :
    eraseBad G P M t ≤ dropIncident G P := fun _ _ h ↦ h.1

theorem eraseBad_le (P : Finset V) (M t : ℕ) : eraseBad G P M t ≤ G :=
  (eraseBad_le_dropIncident G P M t).trans (dropIncident_le G P)

/-- Both directions of every surviving edge satisfy the cap even when the
partner sets are recomputed in the output graph. -/
theorem eraseBad_partner_cap {P : Finset V} {M t : ℕ} {x y : V}
    (hxy : (eraseBad G P M t).Adj x y) : (partners (eraseBad G P M t) M x y).card ≤ t :=
  (card_le_card (partners_mono G (eraseBad_le G P M t) M x y)).trans hxy.2.2

/-- The second-stage cost: a violating direction has a non-`P` tail. Every
such tail can be charged fewer than `K` choices, including choices going into `P`
(which need not actually be charged). -/
theorem eraseBad_remaining_cost (P : Finset V) (M t K : ℕ)
    (hK : ∀ x ∉ P, (badChoices G M t x).card < K) :
    (dropIncident G P).edgeFinset.card ≤ (eraseBad G P M t).edgeFinset.card + K * Fintype.card V := by
  classical
  let out := fun x ↦ if x ∈ P then ∅ else badChoices G M t x
  have hcost := edge_loss_le_sum (dropIncident G P) (eraseBad_le_dropIncident G P M t) out (by
    intro x y hd hn
    obtain ⟨hxy, hx, hy⟩ := (dropIncident_adj G).mp hd
    have hor : t < (partners G M y x).card ∨ t < (partners G M x y).card := by
      by_contra! h
      exact hn ⟨hd, h⟩
    rcases hor with h₁ | h₂
    · exact Or.inl (by simpa [out, hx] using And.intro hxy h₁)
    · exact Or.inr (by simpa [out, hy] using And.intro hxy.symm h₂))
  have hcap : ∑ x, (out x).card ≤ K * Fintype.card V := by
    rw [Nat.mul_comm]
    simpa only [sum_const, smul_eq_mul, card_univ] using
      (sum_le_sum (s := univ) (g := fun _ ↦ K) fun x _ ↦ show (out x).card ≤ K by
        by_cases hx : x ∈ P
        · simp [out, hx]
        · simpa [out, hx] using (hK x hx).le)
  omega

/-- Combined natural-number deletion inequality with an arbitrary chosen productive shore. -/
theorem eraseBad_cost (P : Finset V) (M t K : ℕ)
    (hK : ∀ x ∉ P, (badChoices G M t x).card < K) :
    G.edgeFinset.card ≤ (eraseBad G P M t).edgeFinset.card + (incidentEdges G P).card + K * Fintype.card V := by
  have h₁ := dropIncident_add_incident G P
  have h₂ := eraseBad_remaining_cost G P M t K hK
  omega

/-- Real loss bound directly in the units of the oriented skeleton estimate.
The subgraph and its recomputed cap are `eraseBad_le` and `eraseBad_partner_cap`.
For the usual choice of `P`, the final hypothesis is just nonproductivity. -/
theorem eraseBad_cost_of_no_ready (P : Finset V) (M t K : ℕ) {r b : ℕ} {L : ℝ}
    (hforce : ∀ A₀ B₀ : Finset V, Disjoint A₀ B₀ → L < (cutCount G A₀ B₀ : ℝ) →
      ∃ A ⊆ A₀, ∃ B ⊆ B₀, Ready G A B r b)
    (hexcl : ∀ A ⊆ P, ∀ B, Disjoint A B → ¬ Ready G A B r b)
    (hK : ∀ x ∉ P, (badChoices G M t x).card < K) :
    (G.edgeFinset.card : ℝ) ≤ (eraseBad G P M t).edgeFinset.card + 4 * L + (K : ℝ) * Fintype.card V := by
  have h := incidentEdges_le_of_no_ready G P hforce hexcl
  calc
    _ ≤ ((eraseBad G P M t).edgeFinset.card : ℝ) + (incidentEdges G P).card + (K : ℝ) * Fintype.card V := by
      exact_mod_cast eraseBad_cost G P M t K hK
    _ ≤ _ := by linarith

end Wire713.Clean
