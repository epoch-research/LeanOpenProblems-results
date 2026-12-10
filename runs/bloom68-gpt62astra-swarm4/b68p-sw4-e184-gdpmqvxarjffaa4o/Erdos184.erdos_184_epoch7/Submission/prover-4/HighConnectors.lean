import Submission.HighBase

/-!
# Balanced representatives of cross-label transitions

For each unordered label pair, select as many distinct reservoir edges as there are
primary paths demanding that pair. A degree cap on each selection bounds the number
of rows using a given vertex. All type-indexed counts range over explicit finsets;
there is no finiteness assumption on the label space.
-/

namespace EG.High

open Finset SimpleGraph
open scoped BigOperators

universe u v w
variable {V : Type u} {K : Type v} {I : Type w}

open scoped Classical in
/-- Number of distinct edges incident to `v`, counting a diagonal just once. -/
noncomputable def incidentCount (E : Finset (Sym2 V)) (v : V) : ℕ :=
  (E.filter fun e => v ∈ e).card

theorem incidentCount_mono {E F : Finset (Sym2 V)} (h : E ⊆ F) (v : V) :
    incidentCount E v ≤ incidentCount F v := by
  classical exact card_le_card (filter_subset_filter _ h)

/-- Unfold the count using any caller-supplied test for incidence. -/
theorem incidentCount_eq_card_filter (E : Finset (Sym2 V)) (v : V)
    [DecidablePred (fun e : Sym2 V => v ∈ e)] :
    incidentCount E v = (E.filter fun e => v ∈ e).card := by
  unfold incidentCount
  congr 1
  ext e
  simp

/-- Restricted handshaking: each unordered edge is counted at most twice. -/
theorem sum_incidentCount_le (E : Finset (Sym2 V)) (S : Finset V) :
    (∑ v ∈ S, incidentCount E v) ≤ 2 * E.card := by
  classical
  calc
    _ = ∑ e ∈ E, (S.filter fun v => v ∈ e).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun v e => v ∈ e)
    _ ≤ ∑ _e ∈ E, 2 := by
      refine sum_le_sum fun e _ => (card_le_card (t := e.toFinset) ?_).trans ?_
      · exact fun v hv => Sym2.mem_toFinset.mpr (mem_filter.mp hv).2
      · rw [Sym2.card_toFinset]; split <;> decide
    _ = _ := by simp [Nat.mul_comm]

/-- If the used edges and all the stars of saturated vertices cannot cover `H`,
there is a fresh edge that can be added without violating the cap. -/
private theorem exists_unsaturated_edge {H T : Finset (Sym2 V)} {μ b k : ℕ}
    (hdeg : ∀ v, incidentCount H v * k ≤ μ)
    (hroom : T.card * (b * k + 2 * μ) < H.card * (b * k)) :
    ∃ e ∈ H, e ∉ T ∧ ∀ v ∈ e, incidentCount T v < b := by
  classical
  let S := (feet H).filter fun v => b ≤ incidentCount T v
  let U := S.biUnion fun v => H.filter fun e => v ∈ e
  have hS : S.card * b ≤ 2 * T.card := calc
    _ = ∑ _v ∈ S, b := by simp
    _ ≤ ∑ v ∈ S, incidentCount T v := sum_le_sum fun _ hv => (mem_filter.mp hv).2
    _ ≤ _ := sum_incidentCount_le T S
  have hU : U.card * k ≤ S.card * μ := calc
    _ ≤ (∑ v ∈ S, incidentCount H v) * k := Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ v ∈ S, incidentCount H v * k := sum_mul ..
    _ ≤ ∑ _v ∈ S, μ := sum_le_sum fun v _ => hdeg v
    _ = _ := by simp
  have hblock : U.card * (b * k) ≤ 2 * T.card * μ := calc
    _ = (U.card * k) * b := by ring
    _ ≤ (S.card * μ) * b := Nat.mul_le_mul_right _ hU
    _ = (S.card * b) * μ := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hS
  have hlt : (T ∪ U).card < H.card := by
    by_contra! hl
    exact hroom.not_ge <| calc
      _ ≤ (T.card + U.card) * (b * k) := Nat.mul_le_mul_right _ (hl.trans (card_union_le ..))
      _ = T.card * (b * k) + U.card * (b * k) := Nat.add_mul ..
      _ ≤ T.card * (b * k) + 2 * T.card * μ := Nat.add_le_add_left hblock _
      _ = _ := by ring
  obtain ⟨e, he, hout⟩ := exists_mem_notMem_of_card_lt_card hlt
  rw [mem_union, not_or] at hout
  refine ⟨e, he, hout.1, fun v hve => ?_⟩
  by_contra! hv
  have hfoot : v ∈ feet H := mem_biUnion.mpr ⟨e, he, Sym2.mem_toFinset.mpr hve⟩
  exact hout.2 (mem_biUnion.mpr ⟨v, mem_filter.mpr ⟨hfoot, hv⟩, mem_filter.mpr ⟨he, hve⟩⟩)

private theorem exists_subset_of_capacity (H : Finset (Sym2 V)) {μ b k d : ℕ}
    (hk : 0 < k) (hb : 0 < b) (hdeg : ∀ v, incidentCount H v * k ≤ μ)
    (hroom : d * (b * k + 2 * μ) ≤ H.card * (b * k)) :
    ∃ T ⊆ H, T.card = d ∧ ∀ v, incidentCount T v ≤ b := by
  classical
  induction d with
  | zero => exact ⟨∅, empty_subset _, rfl, by simp [incidentCount]⟩
  | succ d ih =>
    have hd : d * (b * k + 2 * μ) < H.card * (b * k) :=
      (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity)).trans_le hroom
    obtain ⟨T, hTH, hT, hTb⟩ := ih hd.le
    obtain ⟨e, he, hfresh, havoid⟩ := exists_unsaturated_edge hdeg (T := T) (by rwa [hT])
    refine ⟨insert e T, insert_subset he hTH, by simp [hfresh, hT], fun v => ?_⟩
    by_cases hv : v ∈ e
    · have hn : e ∉ T.filter (fun f => v ∈ f) := fun h => hfresh (mem_filter.mp h).1
      simpa only [incidentCount, filter_insert, if_pos hv, card_insert_of_notMem hn] using
        Nat.succ_le_of_lt (havoid v hv)
    · simpa only [incidentCount, filter_insert, if_neg hv] using hTb v

/-- Choose exactly `d` edges of `H`, with degree at most `b` everywhere. The degree
bound on the reference family `F` pays for avoiding saturated stars. When `d` is
more than half the candidates, the whole family already obeys the cap. -/
theorem exists_balanced_subset {F H : Finset (Sym2 V)} {c k b d : ℕ} (hk : 0 < k)
    (hHF : H ⊆ F) (hfrac : F.card ≤ c * H.card) (hstar : ∀ v, incidentCount F v * k ≤ F.card)
    (hd : d ≤ H.card) (hbudget : 4 * c * d ≤ b * k) :
    ∃ T ⊆ H, T.card = d ∧ ∀ v, incidentCount T v ≤ b := by
  classical
  rcases d.eq_zero_or_pos with rfl | hdpos
  · exact ⟨∅, empty_subset _, rfl, by simp [incidentCount]⟩
  have hdeg : ∀ v, incidentCount H v * k ≤ F.card := fun v =>
    (Nat.mul_le_mul_right _ (incidentCount_mono hHF v)).trans (hstar v)
  by_cases hs : 2 * d ≤ H.card
  · have hc : 0 < c := Nat.pos_of_mul_pos_right
      (hdpos.trans_le (hd.trans ((card_le_card hHF).trans hfrac)))
    have hb : 0 < b := Nat.pos_of_mul_pos_right ((by positivity : 0 < 4 * c * d).trans_le hbudget)
    apply exists_subset_of_capacity H hk hb hdeg
    have h₁ := Nat.mul_le_mul_right (b * k) hs
    have h₂ : 4 * d * F.card ≤ H.card * (b * k) := calc
      _ ≤ (4 * d) * (c * H.card) := Nat.mul_le_mul_left _ hfrac
      _ = H.card * (4 * c * d) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hbudget
    nlinarith only [h₁, h₂]
  · obtain ⟨T, hTH, hT⟩ := exists_subset_card_eq hd
    refine ⟨T, hTH, hT, fun v => Nat.le_of_mul_le_mul_right ?_ hk⟩
    calc
      incidentCount T v * k ≤ incidentCount H v * k := Nat.mul_le_mul_right _ (incidentCount_mono hTH v)
      _ ≤ F.card := hdeg v
      _ ≤ c * H.card := hfrac
      _ ≤ c * (2 * d) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ 4 * c * d := by nlinarith
      _ ≤ b * k := hbudget

open scoped Classical in
/-- The path indices demanding a representative of type `t`. A repeated transition
on a single path contributes only one row. -/
noncomputable def demandRows [Fintype I] (lab : V → K) (p : I → OpPath V) (t : Sym2 K) : Finset I :=
  univ.filter fun i => t ∈ crossTypes lab (p i)

@[simp] theorem mem_demandRows [Fintype I] {lab : V → K} {p : I → OpPath V} {i : I} {t : Sym2 K} :
    i ∈ demandRows lab p t ↔ t ∈ crossTypes lab (p i) := by simp [demandRows]

theorem demandRows_eq_filter [Fintype I] (lab : V → K) (p : I → OpPath V) (t : Sym2 K)
    [DecidablePred (fun i => t ∈ crossTypes lab (p i))] :
    demandRows lab p t = univ.filter fun i => t ∈ crossTypes lab (p i) := by ext; simp

theorem card_demandRows_le [Fintype I] (lab : V → K) (p : I → OpPath V) (t : Sym2 K) :
    (demandRows lab p t).card ≤ Fintype.card I := card_le_univ _

/-- Choose one witness from each counted row. When the rows are disjoint these
choices give an injection, even if a row contains several possible witnesses. -/
private theorem card_le_of_disjoint_witnesses {α β : Type*} {D : Finset α} {E : Finset β}
    (row : α → Finset β) (hdis : ∀ {i j}, i ≠ j → Disjoint (row i) (row j))
    (hw : ∀ i ∈ D, ∃ e ∈ row i, e ∈ E) : D.card ≤ E.card := by
  choose edge hrow hE using fun i : D => hw i i.property
  let f (i : D) : E := ⟨edge i, hE i⟩
  apply card_le_card_of_injective (f := f)
  intro i j h
  apply Subtype.ext
  by_contra hij
  have he : edge i = edge j := congrArg Subtype.val h
  exact disjoint_left.mp (hdis hij) (hrow i) (he.symm ▸ hrow j)

/-- Bound the demand by any pool containing the primary edges of type `t`.
`E` need not contain primary edges of other types. -/
theorem card_demandRows_le_of_primary [Fintype I] (lab : V → K) (p : I → OpPath V)
    (t : Sym2 K) (E : Finset (Sym2 V))
    (hdis : ∀ {i j}, i ≠ j → Disjoint (pe (p i)) (pe (p j)))
    (hE : ∀ i e, e ∈ pe (p i) → Sym2.map lab e = t → e ∈ E) :
    (demandRows lab p t).card ≤ E.card := by
  classical
  apply card_le_of_disjoint_witnesses (fun i => pe (p i)) hdis
  intro i hi
  obtain ⟨e, he, ht⟩ := mem_image.mp (mem_filter.mp (mem_demandRows.mp hi)).1
  exact ⟨e, he, hE i e he ht⟩

/-- Exact primary-edge pool version for any pairwise edge-disjoint family. -/
theorem card_demandRows_le_typeEdges [Fintype I] [DecidableEq V] (lab : V → K) (p : I → OpPath V)
    (t : Sym2 K) [DecidablePred (fun e : Sym2 V => Sym2.map lab e = t)]
    (hdis : ∀ {i j}, i ≠ j → Disjoint (pe (p i)) (pe (p j))) :
    (demandRows lab p t).card ≤ ((univ.biUnion fun i => pe (p i)).filter fun e => Sym2.map lab e = t).card :=
  card_demandRows_le_of_primary lab p t _ hdis fun i _ he ht =>
    mem_filter.mpr ⟨mem_biUnion.mpr ⟨i, mem_univ _, he⟩, ht⟩

/-- In particular the number of demanding rows of a path partition is bounded by
the number of graph edges of that label type. -/
theorem card_demandRows_le_of_pathPartition [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (lab : V → K) (P : PathPartition G) (t : Sym2 K)
    [DecidablePred (fun e : Sym2 V => Sym2.map lab e = t)] :
    (demandRows lab P.path t).card ≤ (G.edgeFinset.filter fun e => Sym2.map lab e = t).card := by
  apply card_demandRows_le_of_primary
  · intro i j hij
    exact disjoint_left.mpr fun e he he' => hij (P.edge_unique (by simpa [pe] using he)
      (by simpa [pe] using he'))
  · intro i e he ht
    exact mem_filter.mpr ⟨mem_edgeFinset.mpr ((P.edge_mem e).mpr ⟨i, by simpa [pe] using he⟩), ht⟩

/-- Assemble row links from an injection for each type in `Z`. Distinct rows
cannot share an edge: its label pair first determines its type, then the injection
at that type determines its unique demanding row. -/
theorem exists_linkPlan_of_slots [Fintype I] (lab : V → K) (p : I → OpPath V) (Z : Finset (Sym2 K))
    (S : Z → Finset (Sym2 V)) (hZ : ∀ i, crossTypes lab (p i) ⊆ Z)
    (htype : ∀ (t : Z) e, e ∈ S t → Sym2.map lab e = t.val)
    (assign : ∀ t : Z, demandRows lab p t.val ↪ S t) :
    ∃ A : LinkPlan lab p, ∀ i e, e ∈ A.link i → ∃ t : Z, e ∈ S t := by
  classical
  let pick (i : I) (t : Sym2 K) (ht : t ∈ crossTypes lab (p i)) : S ⟨t, hZ i ht⟩ :=
    assign ⟨t, hZ i ht⟩ ⟨i, mem_demandRows.mpr ht⟩
  have label (i t ht) : Sym2.map lab (pick i t ht).val = t := htype _ _ (pick i t ht).property
  let L (i : I) := (crossTypes lab (p i)).attach.image fun t => (pick i t.val t.property).val
  have memL {i e} : e ∈ L i ↔ ∃ t, ∃ ht : t ∈ crossTypes lab (p i), (pick i t ht).val = e := by
    simp [L, mem_image]
  refine ⟨⟨L, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    ext t
    constructor
    · intro ht
      obtain ⟨e, he, rfl⟩ := mem_image.mp ht
      obtain ⟨s, hs, rfl⟩ := memL.mp he
      rwa [label i s hs]
    · intro ht
      exact mem_image.mpr ⟨_, memL.mpr ⟨t, ht, rfl⟩, label i t ht⟩
  · intro i
    exact card_image_le.trans card_attach.le
  · intro i j hij
    refine disjoint_left.mpr fun e hi hj => ?_
    obtain ⟨t, ht, rfl⟩ := memL.mp hi
    obtain ⟨s, hs, he⟩ := memL.mp hj
    have hst : s = t := (label j s hs).symm.trans ((congrArg (Sym2.map lab) he).trans (label i t ht))
    subst s
    have h : (⟨j, mem_demandRows.mpr hs⟩ : demandRows lab p t) = ⟨i, mem_demandRows.mpr ht⟩ :=
      (assign ⟨t, hZ i ht⟩).injective (Subtype.ext he)
    exact hij (congrArg Subtype.val h.symm)
  · intro i e he
    obtain ⟨t, ht, rfl⟩ := memL.mp he
    exact ⟨⟨t, hZ i ht⟩, (pick i t ht).property⟩

/-- Count rows using `v` against any pool covering their incident edges. -/
theorem LinkPlan.card_rows_using_le [Fintype I] [DecidableEq V] {lab : V → K} {p : I → OpPath V}
    (A : LinkPlan lab p) (v : V) (E : Finset (Sym2 V))
    (hE : ∀ i e, e ∈ A.link i → v ∈ e → e ∈ E) :
    (univ.filter fun i => v ∈ feet (A.link i)).card ≤ E.card := by
  apply card_le_of_disjoint_witnesses A.link A.disj
  intro i hi
  have hx := (mem_filter.mp hi).2
  simp only [feet, mem_biUnion, Sym2.mem_toFinset] at hx
  obtain ⟨e, he, hv⟩ := hx
  exact ⟨e, he, hE i e he hv⟩

/-- Allocate one distinct candidate for every `(row, demanded type)`. Only types
in `Z` require hypotheses; no vertex can be used by more than `Z.card * b` rows. -/
theorem exists_linkPlan [Fintype I] [DecidableEq V] (lab : V → K) (p : I → OpPath V)
    (Z : Finset (Sym2 K)) (F H : Sym2 K → Finset (Sym2 V)) {c k b : ℕ} (hk : 0 < k)
    (hZ : ∀ i, crossTypes lab (p i) ⊆ Z) (hHF : ∀ t ∈ Z, H t ⊆ F t)
    (htype : ∀ t ∈ Z, ∀ e ∈ H t, Sym2.map lab e = t) (hfrac : ∀ t ∈ Z, (F t).card ≤ c * (H t).card)
    (hstar : ∀ t ∈ Z, ∀ v, incidentCount (F t) v * k ≤ (F t).card)
    (hd : ∀ t ∈ Z, (demandRows lab p t).card ≤ (H t).card)
    (hbudget : 4 * c * Fintype.card I ≤ b * k) :
    ∃ A : LinkPlan lab p, (∀ i e, e ∈ A.link i → e ∈ H (Sym2.map lab e)) ∧
      ∀ v, (univ.filter fun i => v ∈ feet (A.link i)).card ≤ Z.card * b := by
  classical
  have sel (t : Z) : ∃ S ⊆ H t, S.card = (demandRows lab p t).card ∧ ∀ v, incidentCount S v ≤ b :=
    exists_balanced_subset hk (hHF t t.property) (hfrac t t.property) (hstar t t.property)
      (hd t t.property) ((Nat.mul_le_mul_left _ (card_demandRows_le lab p t)).trans hbudget)
  choose S hSH hcard hload using sel
  let assign (t : Z) : demandRows lab p t.val ↪ S t := (Finset.equivOfCardEq (hcard t).symm).toEmbedding
  have label (t : Z) (e) (he : e ∈ S t) : Sym2.map lab e = t.val :=
    htype t t.property e (hSH t he)
  obtain ⟨A, hA⟩ := exists_linkPlan_of_slots lab p Z S hZ label assign
  refine ⟨A, ?_, fun v => ?_⟩
  · intro i e he
    obtain ⟨t, ht⟩ := hA i e he
    rw [label t e ht]
    exact hSH t ht
  · let star (t : Z) := (S t).filter fun e => v ∈ e
    calc
      _ ≤ (Z.attach.biUnion star).card := by
        apply A.card_rows_using_le
        intro i e he hv
        obtain ⟨t, ht⟩ := hA i e he
        exact mem_biUnion.mpr ⟨t, mem_attach .., mem_filter.mpr ⟨ht, hv⟩⟩
      _ ≤ Z.attach.card * b := card_biUnion_le_card_mul _ _ _ fun t _ =>
        (incidentCount_eq_card_filter (S t) v) ▸ hload t v
      _ = _ := by rw [card_attach]

end EG.High
