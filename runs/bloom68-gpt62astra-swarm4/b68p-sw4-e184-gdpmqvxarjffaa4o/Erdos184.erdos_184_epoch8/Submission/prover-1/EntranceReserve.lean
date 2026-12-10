import Submission.CutDefs

/-!
# Reserving bounded-load entrance edges

For each request choose `r` distinct targets from its own candidate list. The
number of requests choosing any given target is at most `L`. Different requests
reserve disjoint *unordered* edges, including requests in opposite directions.
Neither the candidates nor their pools need be disjoint.
-/

namespace EG

open Finset

variable {ι V : Type*} [DecidableEq V]

/-- Total incoming load at `y`, counting all requests. -/
def entranceLoad (I : Finset ι) (E : ι → Finset V) (y : V) : ℕ :=
  (I.filter fun i ↦ y ∈ E i).card

/-- The unordered edges from one source to its reserved targets. -/
def entranceStar (x : V) (Q : Finset V) : Finset (Sym2 V) := Q.image fun y ↦ s(x, y)

@[simp] theorem card_entranceStar (x : V) (Q : Finset V) : (entranceStar x Q).card = Q.card :=
  card_image_of_injective _ fun _ _ h ↦ Sym2.congr_right.mp h

/-- A certificate for reserving `r` edges per request, with incoming load cap `L`. -/
structure EntranceReserve (I : Finset ι) (src : ι → V) (N : ι → Finset V) (r L : ℕ) where
  ends : ι → Finset V
  sub : ∀ i ∈ I, ends i ⊆ N i
  card_eq : ∀ i ∈ I, (ends i).card = r
  load_le : ∀ y, entranceLoad I ends y ≤ L
  disjoint : (I : Set ι).PairwiseDisjoint fun i ↦ entranceStar (src i) (ends i)

namespace EntranceReserve

variable {I : Finset ι} {src : ι → V} {N : ι → Finset V} {r L : ℕ}
    (R : EntranceReserve I src N r L)

/-- All reserved edges as a simple finite edge set. -/
def edges : Finset (Sym2 V) := I.biUnion fun i ↦ entranceStar (src i) (R.ends i)

theorem mem_edges {e : Sym2 V} : e ∈ R.edges ↔ ∃ i ∈ I, ∃ y ∈ R.ends i, s(src i, y) = e := by
  simp only [edges, mem_biUnion, entranceStar, mem_image]

@[simp] theorem card_edges : R.edges.card = I.card * r := by
  rw [edges, card_biUnion R.disjoint]
  exact sum_const_nat fun i hi ↦ (card_entranceStar _ _).trans (R.card_eq i hi)

theorem edges_subset_edgeSet (G : SimpleGraph V) (hN : ∀ i ∈ I, ∀ y ∈ N i, G.Adj (src i) y) :
    (R.edges : Set (Sym2 V)) ⊆ G.edgeSet := by
  intro e he
  obtain ⟨i, hi, y, hy, rfl⟩ := R.mem_edges.mp he
  exact G.mem_edgeSet.mpr (hN i hi y (R.sub i hi hy))

/-- Can still pick an entrance after forbidding fewer than `r` targets. -/
theorem exists_avoiding {i : ι} (hi : i ∈ I) (Z : Finset V) (hZ : Z.card < r) :
    ∃ y ∈ R.ends i, y ∉ Z :=
  exists_mem_notMem_of_card_lt_card (hZ.trans_eq (R.card_eq i hi).symm)

/-- Counting incident reserve edges at `x` also accounts for its own outgoing requests. -/
theorem incidence_le (x : V) : (R.edges.filter fun e ↦ x ∈ e).card ≤
    (I.filter fun i ↦ src i = x).card * r + entranceLoad I R.ends x := by
  let A := I.filter fun i ↦ src i = x
  let outgoing := A.biUnion fun i ↦ entranceStar (src i) (R.ends i)
  let incoming := (I.filter fun i ↦ x ∈ R.ends i).image fun i ↦ s(src i, x)
  have ho : outgoing.card ≤ A.card * r := card_biUnion_le.trans_eq <| sum_const_nat fun i hi ↦
    (card_entranceStar _ _).trans (R.card_eq i (mem_filter.mp hi).1)
  have hi : incoming.card ≤ entranceLoad I R.ends x := card_image_le
  have hsub : R.edges.filter (fun e ↦ x ∈ e) ⊆ outgoing ∪ incoming := by
    intro e he
    obtain ⟨he, hx⟩ := mem_filter.mp he
    obtain ⟨i, hI, y, hy, rfl⟩ := R.mem_edges.mp he
    rcases Sym2.mem_iff.mp hx with heq | rfl
    · exact mem_union_left _ <| mem_biUnion.mpr
        ⟨i, mem_filter.mpr ⟨hI, heq.symm⟩, mem_image_of_mem _ hy⟩
    · exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨hI, hy⟩))
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (add_le_add ho hi))

end EntranceReserve

/-- Double counting: there are at most `|I| * r / L` saturated targets in any list. -/
theorem card_fullEntrances_le (I : Finset ι) (E : ι → Finset V) (N : Finset V) {r L : ℕ}
    (hL : 0 < L) (hr : ∀ i ∈ I, (E i).card ≤ r) :
    (N.filter fun y ↦ L ≤ entranceLoad I E y).card ≤ I.card * r / L := by
  apply (Nat.le_div_iff_mul_le hL).2
  apply card_mul_le_card_mul' (fun i y ↦ y ∈ E i)
  · exact fun y hy ↦ (mem_filter.mp hy).2
  · intro i hi
    exact (card_le_card (fun y hy ↦ (mem_filter.mp hy).2 :
      (N.filter fun y ↦ L ≤ entranceLoad I E y).bipartiteAbove (fun i y ↦ y ∈ E i) i ⊆ E i)).trans
        (hr i hi)

/-- Reserve from arbitrary lists, with repeated sources allowed. The three losses
in the room hypothesis exclude full targets, previously used reverse edges,
and targets already used from the same source, respectively. -/
theorem chooseEntranceReserve (I : Finset ι) (src : ι → V) (N : ι → Finset V) {r L m : ℕ}
    (hL : 0 < L) (hm : ∀ x, (I.filter fun i ↦ src i = x).card ≤ m)
    (hroom : ∀ i ∈ I, r + I.card * r / L + L + m * r ≤ (N i).card) :
    Nonempty (EntranceReserve I src N r L) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    exact ⟨{ ends := fun _ ↦ ∅, sub := by simp, card_eq := by simp,
             load_le := by simp [entranceLoad], disjoint := by simp }⟩
  | @insert a I ha ih =>
    have hI : I ⊆ insert a I := subset_insert a I
    have hm' (x : V) : (I.filter fun i ↦ src i = x).card ≤ m :=
      (card_le_card (filter_subset_filter _ hI)).trans (hm x)
    have hcount : I.card * r / L ≤ (insert a I).card * r / L :=
      Nat.div_le_div_right (Nat.mul_le_mul_right r (card_le_card hI))
    obtain ⟨R⟩ := ih hm' (fun i hi ↦ (by gcongr :
      r + I.card * r / L + L + m * r ≤ r + (insert a I).card * r / L + L + m * r).trans
        (hroom i (hI hi)))
    let full := (N a).filter fun y ↦ L ≤ entranceLoad I R.ends y
    let rev := (I.filter fun i ↦ src a ∈ R.ends i).image src
    let reps := I.filter fun i ↦ src i = src a
    let same := reps.biUnion R.ends
    let bad := full ∪ rev ∪ same
    have hfull : full.card ≤ I.card * r / L :=
      card_fullEntrances_le I R.ends (N a) hL (fun i hi ↦ (R.card_eq i hi).le)
    have hrev : rev.card ≤ L := card_image_le.trans (R.load_le (src a))
    have hsame : same.card ≤ m * r := calc
      _ ≤ ∑ i ∈ reps, (R.ends i).card := card_biUnion_le
      _ = reps.card * r := sum_const_nat fun i hi ↦ R.card_eq i (mem_filter.mp hi).1
      _ ≤ _ := Nat.mul_le_mul_right r (hm' (src a))
    have hbad : bad.card ≤ I.card * r / L + L + m * r :=
      (card_union_le _ _).trans <| add_le_add ((card_union_le _ _).trans (add_le_add hfull hrev)) hsame
    have havail : r ≤ ((N a) \ bad).card := by
      have := hroom a (mem_insert_self ..)
      have : (N a).card ≤ ((N a) \ bad).card + bad.card := card_le_card_sdiff_add_card
      omega
    obtain ⟨Q, hQ, hQc⟩ := exists_subset_card_eq havail
    let E (i : ι) := if i = a then Q else R.ends i
    have hnew : E a = Q := if_pos rfl
    have hold (i : ι) (hi : i ∈ I) : E i = R.ends i := if_neg (ne_of_mem_of_not_mem hi ha)
    refine ⟨⟨E, ?_, ?_, ?_, ?_⟩⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · rw [hnew]; exact hQ.trans sdiff_subset
      · rw [hold i hi]; exact R.sub i hi
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · rwa [hnew]
      · rw [hold i hi]; exact R.card_eq i hi
    · intro y
      have hf : I.filter (fun i ↦ y ∈ E i) = I.filter (fun i ↦ y ∈ R.ends i) :=
        filter_congr fun i hi ↦ by rw [hold i hi]
      by_cases hy : y ∈ Q
      · have hy' := mem_sdiff.mp (hQ hy)
        have hlt : entranceLoad I R.ends y < L := lt_of_not_ge fun hsat ↦
          hy'.2 (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hy'.1, hsat⟩)))
        have hnf : a ∉ I.filter (fun i ↦ y ∈ R.ends i) := fun h ↦ ha (mem_filter.mp h).1
        simpa only [entranceLoad, filter_insert, hnew, if_pos hy, hf, card_insert_of_notMem hnf]
          using Nat.succ_le_of_lt hlt
      · simpa only [entranceLoad, filter_insert, hnew, if_neg hy, hf] using R.load_le y
    · rw [coe_insert, Set.pairwiseDisjoint_insert_of_notMem (show a ∉ (I : Set ι) from ha)]
      constructor
      · intro i hi j hj hij
        change Disjoint (entranceStar (src i) (E i)) (entranceStar (src j) (E j))
        rw [hold i hi, hold j hj]; exact R.disjoint hi hj hij
      · intro j hj
        rw [hnew, hold j hj]
        refine disjoint_left.mpr fun e he₁ he₂ ↦ ?_
        obtain ⟨u, hu, e₁⟩ := mem_image.mp he₁
        obtain ⟨v, hv, e₂⟩ := mem_image.mp he₂
        apply (mem_sdiff.mp (hQ hu)).2
        rcases Sym2.eq_iff.mp (e₁.trans e₂.symm) with ⟨hs, huv⟩ | ⟨hs, huj⟩
        · exact mem_union_right _ <| mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨hj, hs.symm⟩, huv ▸ hv⟩
        · rw [huj]
          exact mem_union_left _ <| mem_union_right _ <|
            mem_image_of_mem _ (mem_filter.mpr ⟨hj, hs ▸ hv⟩)

/-- One request from `x` into each indexed pool not containing `x`. -/
def poolRequests (S : Finset V) (J : Finset ι) (B : ι → Finset V) : Finset (V × ι) :=
  (S ×ˢ J).filter fun p ↦ p.1 ∉ B p.2

@[simp] theorem mem_poolRequests {S : Finset V} {J : Finset ι} {B : ι → Finset V} {x : V} {j : ι} :
    (x, j) ∈ poolRequests S J B ↔ x ∈ S ∧ j ∈ J ∧ x ∉ B j := by
  simp [poolRequests, and_assoc]

theorem poolRequests_card_le (S : Finset V) (J : Finset ι) (B : ι → Finset V) :
    (poolRequests S J B).card ≤ S.card * J.card :=
  (card_filter_le _ _).trans_eq (card_product _ _)

theorem poolRequests_fiber_le (S : Finset V) (J : Finset ι) (B : ι → Finset V) (x : V) :
    ((poolRequests S J B).filter fun p ↦ p.1 = x).card ≤ J.card := by
  have hsub : (poolRequests S J B).filter (fun p ↦ p.1 = x) ⊆ ({x} : Finset V) ×ˢ J := by
    rintro ⟨v, j⟩ h
    obtain ⟨hp, hv⟩ := mem_filter.mp h
    exact mk_mem_product (mem_singleton.mpr hv) (mem_poolRequests.mp hp).2.1
  simpa using card_le_card hsub

/-- Choose `r` distinct neighbors in `C x ∩ B j` for every `x ∈ S` outside `B j`.
The *global* incoming load is bounded by `L`, and all reserved edges are distinct,
even if two pools request edges from each other's vertices. -/
theorem choosePoolEntrances (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (J : Finset ι) (B : ι → Finset V) (C : V → Finset V) {r L : ℕ}
    (hL : 0 < L) (hroom : ∀ x ∈ S, ∀ j ∈ J, x ∉ B j →
      r + S.card * J.card * r / L + L + J.card * r ≤ degreeOn G (C x ∩ B j) x) :
    Nonempty (EntranceReserve (poolRequests S J B) Prod.fst
      (fun p ↦ (C p.1 ∩ B p.2).filter (G.Adj p.1)) r L) := by
  apply chooseEntranceReserve _ _ _ hL (poolRequests_fiber_le S J B)
  rintro ⟨x, j⟩ hp
  obtain ⟨hx, hj, hn⟩ := mem_poolRequests.mp hp
  refine le_trans ?_ (hroom x hx j hj hn)
  gcongr
  exact poolRequests_card_le S J B

end EG
