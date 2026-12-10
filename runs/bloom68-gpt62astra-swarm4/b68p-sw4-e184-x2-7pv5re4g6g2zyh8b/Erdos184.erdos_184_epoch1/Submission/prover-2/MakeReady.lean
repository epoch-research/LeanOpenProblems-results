import Submission.PeelDefs
import Submission.ClusterPartition
import Submission.Connector
import Submission.Links
import Submission.ThinSample
import Submission.CoarseCaps

/-! # Preparing a layer for peeling

Use the crossing-edge budget to discard high-degree vertices in small parts, and
sample the remaining candidates against the coarse and local connector tests at once.
-/

namespace Erdos184Aux

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem log_bound {q m : ℕ} (hq : 201 ≤ q) (hm : m ≤ q ^ 101) :
    Nat.log 2 m ≤ q ^ 2 := calc
  Nat.log 2 m ≤ Nat.log 2 ((2 ^ q) ^ 101) :=
    Nat.log_mono_right (hm.trans (Nat.pow_le_pow_left q.lt_two_pow_self.le _))
  _ = q * 101 := by rw [← pow_mul, Nat.log_pow Nat.one_lt_two]
  _ ≤ q ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_left _ (by omega)

/-- Each neighbor not in the vertex's own part supplies a distinct crossing edge. -/
private theorem degree_le_cross_add_part (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} (P : Finpartition U) {x : V} (hx : x ∈ U)
    (hN : ∀ y, G.Adj x y → y ∈ U) :
    G.degree x ≤ reservoirDegree (clusterCrossEdges G P) x + (P.part x).card := by
  have h : (G.neighborFinset x \ P.part x).card ≤ reservoirDegree (clusterCrossEdges G P) x := by
    unfold reservoirDegree
    apply card_le_card_of_injOn (fun y ↦ s(x, y))
    · intro y hy
      obtain ⟨hyN, hyout⟩ := mem_sdiff.mp hy
      have hxy := (G.mem_neighborFinset x y).mp hyN
      have hyU := hN y hxy
      exact mem_filter.mpr ⟨(mk_mem_clusterCrossEdges_iff_part_ne G).mpr
        ⟨hxy, hx, hyU, fun he ↦ hyout (he ▸ P.mem_part hyU)⟩, Sym2.mem_mk_left ..⟩
    · exact fun _ _ _ _ he ↦ Sym2.congr_right.mp he
  exact (card_le_card_sdiff_add_card (s := G.neighborFinset x) (t := P.part x)).trans
    (Nat.add_le_add_right h _)

/-- Charge high-degree vertices in small parts to the cut incidences. -/
private theorem large_part_candidates (G : SimpleGraph V) [DecidableRel G.Adj]
    {q : ℕ} (hq : 201 ≤ q) {S U : Finset V} (hSU : S ⊆ U)
    (hN : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ U) (hm : U.card ≤ q ^ 101)
    (hhigh : U.card ≤ 6 * (S.filter (fun x ↦ q ^ 99 ≤ G.degree x)).card)
    (P : Finpartition U) (hcut : (clusterCrossEdges G P).card ≤ q ^ 90 * U.card * Nat.log 2 U.card) :
    ∃ H ⊆ S, U.card ≤ 7 * H.card ∧ ∀ x ∈ H, q ^ 98 ≤ (P.part x).card := by
  let E := clusterCrossEdges G P
  let D := S.filter (fun x ↦ q ^ 99 ≤ G.degree x)
  let X := D.filter (fun x ↦ (P.part x).card < q ^ 98)
  have hcut' : E.card ≤ U.card * q ^ 92 := calc
    _ ≤ q ^ 90 * U.card * Nat.log 2 U.card := hcut
    _ ≤ q ^ 90 * U.card * q ^ 2 := Nat.mul_le_mul_left _ (log_bound hq hm)
    _ = _ := by rw [mul_comm (q ^ 90) U.card, mul_assoc, ← pow_add]
  have hgap : q ^ 98 + 200 * q ^ 92 ≤ q ^ 99 := calc
    _ ≤ q ^ 98 + 200 * q ^ 98 := Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega : 0 < q) (by decide : 92 ≤ 98))) _
    _ = 201 * q ^ 98 := by omega
    _ ≤ q * q ^ 98 := Nat.mul_le_mul_right _ hq
    _ = _ := (pow_succ' q 98).symm
  have hdeg (x : V) (hx : x ∈ X) : 200 * q ^ 92 ≤ reservoirDegree E x := by
    obtain ⟨hxD, hs⟩ := mem_filter.mp hx
    obtain ⟨hxS, hd⟩ := mem_filter.mp hxD
    have h := degree_le_cross_add_part G P (hSU hxS) (hN x hxS)
    change G.degree x ≤ reservoirDegree E x + (P.part x).card at h
    omega
  have hsmall : 100 * X.card ≤ U.card := by
    have hq0 : 0 < q := by omega
    refine Nat.le_of_mul_le_mul_right ?_ (show 0 < 2 * q ^ 92 by positivity)
    calc
      _ = ∑ _x ∈ X, 200 * q ^ 92 := by simp; ring
      _ ≤ ∑ x ∈ X, reservoirDegree E x := sum_le_sum hdeg
      _ ≤ ∑ x, reservoirDegree E x := sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ ≤ 2 * E.card := sum_reservoirDegree_le E
      _ ≤ 2 * (U.card * q ^ 92) := Nat.mul_le_mul_left _ hcut'
      _ = _ := by ac_rfl
  have hD : U.card ≤ 6 * D.card := hhigh
  have hsum : (D \ X).card + X.card = D.card := card_sdiff_add_card_eq_card (filter_subset ..)
  refine ⟨D \ X, sdiff_subset.trans (filter_subset ..), by omega, ?_⟩
  intro x hx
  obtain ⟨hxD, hxX⟩ := mem_sdiff.mp hx
  exact le_of_not_gt fun hs ↦ hxX (mem_filter.mpr ⟨hxD, hs⟩)

omit [Fintype V] in
private theorem large_parts_count {q : ℕ} (hq : 0 < q) {U : Finset V} (hm : U.card ≤ q ^ 101)
    (P : Finpartition U) : (P.parts.filter (fun C ↦ q ^ 98 ≤ C.card)).card ≤ q ^ 4 := by
  let B := P.parts.filter (fun C ↦ q ^ 98 ≤ C.card)
  have h : B.card * q ^ 98 ≤ q ^ 3 * q ^ 98 := calc
    _ = ∑ _C ∈ B, q ^ 98 := by simp
    _ ≤ ∑ C ∈ B, C.card := sum_le_sum fun _ hC ↦ (mem_filter.mp hC).2
    _ ≤ ∑ C ∈ P.parts, C.card := sum_le_sum_of_subset_of_nonneg (filter_subset ..)
      (fun _ _ _ ↦ Nat.zero_le _)
    _ = U.card := P.sum_card_parts
    _ ≤ q ^ 101 := hm
    _ = _ := pow_add q 3 98
  exact (Nat.le_of_mul_le_mul_right h (pow_pos hq _)).trans (Nat.pow_le_pow_right hq (by decide))

omit [Fintype V] in
private theorem joint_deck_bound {q t d n : ℕ} (hq : 2 ≤ q) (ht : t ≤ q ^ 4) (hn : 5 + d ≤ n)
    (K : Finset (Finset V)) (D : Fin t → Finset (Finset V))
    (hK : K.card ≤ q ^ d) (hD : ∀ i, (D i).card ≤ q ^ d) :
    (K ∪ univ.biUnion D).card ≤ q ^ n := by
  have hq0 : 0 < q := by omega
  have hbi : (univ.biUnion D).card ≤ t * q ^ d := by
    simpa only [card_univ, Fintype.card_fin] using
      card_biUnion_le_card_mul univ D (q ^ d) (fun i _ ↦ hD i)
  have ht' : 1 + t ≤ q ^ 5 := calc
    _ ≤ q ^ 4 * 2 := by have := pow_pos hq0 4; omega
    _ ≤ q ^ 4 * q := Nat.mul_le_mul_left _ hq
    _ = _ := (pow_succ q 4).symm
  calc
    _ ≤ K.card + (univ.biUnion D).card := card_union_le ..
    _ ≤ q ^ d + t * q ^ d := Nat.add_le_add hK hbi
    _ = (1 + t) * q ^ d := by rw [add_mul, one_mul]
    _ ≤ q ^ 5 * q ^ d := Nat.mul_le_mul_right _ ht'
    _ = q ^ (5 + d) := (pow_add q 5 d).symm
    _ ≤ q ^ n := Nat.pow_le_pow_right hq0 hn

/-- A closed neighborhood around sufficiently many high-degree vertices contains a
large sample, with coarse reservoirs and simultaneous local routing for that sample.
Here `m` is `U.card`; the threshold on `q` is absolute. -/
theorem exists_ready (G : SimpleGraph V) [DecidableRel G.Adj] (S U : Finset V)
    {q : ℕ} (hq : 201 ≤ q) (hSU : S ⊆ U) (hN : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ U)
    (hm₀ : q ^ 100 ≤ U.card) (hm₁ : U.card ≤ q ^ 101)
    (hhigh : U.card ≤ 6 * (S.filter (fun x ↦ q ^ 99 ≤ G.degree x)).card) :
    Nonempty (Ready G S U q) := by
  obtain ⟨P, hexp, hcut⟩ := exists_clusterPartition_on G (q ^ 90) U
  obtain ⟨H, hHS, hHcard, hHbig⟩ := large_part_candidates G hq hSU hN hm₁ hhigh P hcut
  let big := P.parts.filter (fun C ↦ q ^ 98 ≤ C.card)
  let C (i : Fin big.card) : Finset V := (big.equivFin.symm i).val
  have ht : big.card ≤ q ^ 4 := large_parts_count (by omega) hm₁ P
  have hC (i : Fin big.card) : C i ∈ P.parts ∧ q ^ 98 ≤ (C i).card :=
    mem_filter.mp (big.equivFin.symm i).property
  have hCU (i : Fin big.card) : C i ⊆ U := P.le (hC i).1
  have hinj : Function.Injective C := fun _ _ he ↦ big.equivFin.symm.injective (Subtype.ext he)
  have hcover (x : V) (hx : x ∈ H) : ∃ i, x ∈ C i := by
    have hxU := hSU (hHS hx)
    have hxP : P.part x ∈ big := mem_filter.mpr ⟨P.part_mem.mpr hxU, hHbig x hx⟩
    refine ⟨big.equivFin ⟨P.part x, hxP⟩, ?_⟩
    simpa only [C, Equiv.symm_apply_apply] using P.mem_part hxU
  obtain ⟨F, B, K, caps⟩ := exists_coarseCaps G (by omega : 2 ≤ q) hm₀ ht C
  choose D hD hconnect using fun i : Fin big.card ↦
    exists_connectorDeck_of_32_le (by omega : 32 ≤ q) G (C i) (hC i).2
      ((card_le_card (hCU i)).trans hm₁) (hexp _ (hC i).1)
  let L := K ∪ univ.biUnion D
  have hL : L.card ≤ q ^ 2000 :=
    joint_deck_bound (by omega) ht (by decide : 5 + 1000 ≤ 2000) K D caps.deck_le hD
  obtain ⟨A, hA, hsize, hthin⟩ := exists_thinSample_of_three_le (by omega : 3 ≤ q) (H \ B) L hL
  have hthinD (i : Fin big.card) : ThinOn q A (D i) := fun T hT ↦
    hthin T (mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, hT⟩))
  exact ⟨{
    t := big.card
    t_le := ht
    C := C
    part_sub := hCU
    part_disj := fun i j hij ↦ P.disjoint (hC i).1 (hC j).1 (fun he ↦ hij (hinj he))
    F := F
    badV := B
    deck := K
    caps := caps
    A := A
    subset_S := hA.trans (sdiff_subset.trans hHS)
    part_cover := fun x hx ↦ hcover x (mem_sdiff.mp (hA hx)).1
    many := by
      have hb := caps.bad_fraction
      have hd : H.card ≤ (H \ B).card + B.card := card_le_card_sdiff_add_card
      omega
    avoid := disjoint_of_subset_left hA sdiff_disjoint
    thin := fun T hT ↦ hthin T (mem_union_left _ hT)
    router := fun i ↦ connector_implies_links_of_two_le (by omega) G A (C i)
      (hconnect i A (hthinD i)) }⟩

end Erdos184Aux
