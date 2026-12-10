import Submission.LegPairing
import Submission.LegClasses
import Submission.LegRing

/-!
# A bounded low-edge plan

Pair the selected neighbors at each low vertex, then group the legs by an
ordered pair of labels and a footprint color. Bin the resulting matchings,
discard at most one leg per bin, and alternate each nonempty even remainder
into a cyclic batch. Discarded *edges*, rather than discarded legs, are billed
as singletons. Filtering the original partition also controls every endpoint's
load after the flips.
-/

open Finset SimpleGraph

namespace EG.Low

universe u v w

open scoped Classical in
private theorem assemble {V : Type u} {K : Type v} {ι : Type w}
    {G : SimpleGraph V} {S L : Finset V} (tag : V → K) {P : Finset (Leg V)}
    (p : LegPacking G S L P) (hmiss : (lowEdges G S L \ P.biUnion Leg.edges).card ≤ L.card)
    (k : Leg V → ι) (labels : ι → K × K) (hkey : ∀ j, labels (k j) = (tag j.a, tag j.c))
    (hfoot : (P : Set (Leg V)).Pairwise (fun i j ↦ k i = k j → Disjoint i.foot j.foot))
    {cap : ℕ} (hcap : ∀ q, (P.filter fun j ↦ k j = q).card ≤ cap) :
    ∃ (sing : Finset (Sym2 V)) (n : ℕ) (bs : Fin n → Batch V),
      (∀ i, (bs i).Valid G S L tag) ∧ (∀ i, (bs i).count ≤ cap) ∧
      Pairwise (fun i j ↦ Disjoint (bs i).edges (bs j).edges) ∧
      (∀ i, Disjoint (bs i).edges sing) ∧
      lowEdges G S L = sing ∪ univ.biUnion (fun i ↦ (bs i).edges) ∧
      sing.card + n ≤ L.card + 3 * (P.image k).card ∧ (∑ i, (bs i).count) ≤ P.card ∧
      ∀ x, (∑ i, (univ.filter fun j : Fin (bs i).count ↦
        ((bs i).leg j).a = x ∨ ((bs i).leg j).c = x).card) ≤
        (P.filter fun j ↦ j.a = x ∨ j.c = x).card := by
  classical
  let F (q : ι) := P.filter fun j ↦ k j = q
  -- Keep the largest even size in each bin, whether the bin was empty, odd, or even.
  have trim (q : ι) : ∃ U ⊆ F q, U.card = 2 * ((F q).card / 2) :=
    exists_subset_card_eq (by omega)
  choose U hUF hUc using trim
  have info {q j} (hj : j ∈ U q) : j ∈ P ∧ k j = q := mem_filter.mp (hUF q hj)
  have hf (q : ι) : Set.PairwiseDisjoint (U q : Set (Leg V)) Leg.foot := by
    intro i hi j hj hij
    exact hfoot (info hi).1 (info hj).1 hij ((info hi).2.trans (info hj).2.symm)
  have ht (q : ι) (j : Leg V) (hj : j ∈ U q) : tag j.a = (labels q).1 ∧ tag j.c = (labels q).2 := by
    have h := hkey j
    rw [(info hj).2] at h
    exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
  let Q := P.image k
  let A := Q.filter (fun t ↦ (U t).Nonempty)
  let q (i : Fin A.card) : ι := (A.equivFin.symm i).val
  have qinj : Function.Injective q := Subtype.val_injective.comp A.equivFin.symm.injective
  have qsurj {t} (ht : t ∈ A) : ∃ i, q i = t := ⟨A.equivFin ⟨t,ht⟩, by simp [q]⟩
  have hpos (i) : (U (q i)).Nonempty := (mem_filter.mp (A.equivFin.symm i).property).2
  have heven (t : ι) : (U t).card % 2 = 0 := by rw [hUc]; omega
  choose bs hv hc he hl using fun i ↦ exists_batch_of_even (U (q i)) tag (hpos i) (heven _)
    (fun j hj ↦ p.valid j (info hj).1) (hf _) (ht _)
  let E := univ.biUnion (fun i ↦ (bs i).edges)
  let sing := lowEdges G S L \ E
  have hE : E ⊆ lowEdges G S L := by
    refine biUnion_subset.mpr fun i _ ↦ ?_
    rw [he i]
    exact biUnion_subset.mpr fun j hj ↦ (p.valid j (info hj).1).edges_subset
  have hcost : sing.card ≤ L.card + Q.card * 2 := by
    let R (t : ι) := (F t \ U t).biUnion Leg.edges
    have hR (t : ι) : (R t).card ≤ 2 := by
      have hdiff : (F t \ U t).card ≤ 1 := by rw [card_sdiff_of_subset (hUF t), hUc]; omega
      have h2 (j : Leg V) : j.edges.card ≤ 2 := by
        simpa only [Leg.edges, card_singleton] using (card_insert_le s(j.a,j.b) ({s(j.b,j.c)} : Finset (Sym2 V)))
      exact (card_biUnion_le_card_mul _ Leg.edges 2 (fun j _ ↦ h2 j)).trans (by omega)
    have hsub : sing ⊆ (lowEdges G S L \ P.biUnion Leg.edges) ∪ Q.biUnion R := by
      intro e hes
      obtain ⟨hel, heE⟩ := mem_sdiff.mp hes
      by_cases hp : e ∈ P.biUnion Leg.edges
      · obtain ⟨j, hjP, hej⟩ := mem_biUnion.mp hp
        have hq : k j ∈ Q := mem_image_of_mem _ hjP
        by_cases hjU : j ∈ U (k j)
        · obtain ⟨i, hi⟩ := qsurj (show k j ∈ A from mem_filter.mpr ⟨hq, j, hjU⟩)
          exfalso
          apply heE (mem_biUnion.mpr ⟨i, mem_univ _, ?_⟩)
          rw [he i, hi]
          exact mem_biUnion.mpr ⟨j, hjU, hej⟩
        · exact mem_union_right _ (mem_biUnion.mpr ⟨k j, hq, mem_biUnion.mpr
            ⟨j, mem_sdiff.mpr ⟨mem_filter.mpr ⟨hjP, rfl⟩, hjU⟩, hej⟩⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hel, hp⟩)
    exact (card_le_card hsub).trans ((card_union_le ..).trans
      (Nat.add_le_add hmiss (card_biUnion_le_card_mul Q R 2 fun t _ ↦ hR t)))
  have mass (pred : Leg V → Prop) [DecidablePred pred] :
      (∑ i, ((U (q i)).filter pred).card) ≤ (P.filter pred).card := calc
    _ = ∑ z : A, ((U z.val).filter pred).card := A.equivFin.symm.sum_comp _
    _ = ∑ t ∈ A, ((U t).filter pred).card := by
      simpa only [attach_eq_univ] using A.sum_attach (fun t ↦ ((U t).filter pred).card)
    _ ≤ ∑ t ∈ A, ((P.filter pred).filter (fun j ↦ k j = t)).card := by
      refine sum_le_sum fun t _ ↦ card_le_card fun j hj ↦ ?_
      obtain ⟨hjU, hjp⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨(info hjU).1, hjp⟩, (info hjU).2⟩
    _ = ((P.filter pred).filter (fun j ↦ k j ∈ A)).card := sum_card_fiberwise_eq_card_filter _ A k
    _ ≤ _ := card_filter_le ..
  refine ⟨sing, A.card, bs, hv, fun i ↦ (hc i).le.trans ((card_le_card (hUF _)).trans (hcap _)),
    ?_, ?_, (sdiff_union_of_subset hE).symm, ?_, ?_, ?_⟩
  · intro i t hit
    rw [he i, he t]
    refine (disjoint_biUnion_left ..).mpr fun j hj ↦ (disjoint_biUnion_right ..).mpr fun l hℓ ↦ ?_
    apply p.disj (info hj).1 (info hℓ).1
    rintro rfl
    exact hit (qinj ((info hj).2.symm.trans (info hℓ).2))
  · intro i
    exact Finset.disjoint_left.mpr fun e heB heS ↦ (mem_sdiff.mp heS).2
      (mem_biUnion.mpr ⟨i, mem_univ _, heB⟩)
  · have hA : A.card ≤ Q.card := card_filter_le ..
    change sing.card + A.card ≤ L.card + 3 * Q.card
    omega
  · simp only [hc]
    simpa using mass (fun _ ↦ True)
  · intro x
    simp only [hl]
    exact mass (fun j ↦ j.a = x ∨ j.c = x)

set_option exponentiation.threshold 1024 in
open scoped Classical in
/-- A complete low-edge plan with bounded piece count, batch size, total leg
count and endpoint load. `K` is an arbitrary finite label type; a bin can have
the same label at both ends. -/
theorem exists_legPlan {V : Type u} {K : Type v} [Fintype V] [Fintype K]
    (G : SimpleGraph V) (S L : Finset V) (tag : V → K) {r : ℕ}
    (hSL : Disjoint S L) (hr : 64 ≤ r) (hmin : r^1000 ≤ Fintype.card V)
    (hmax : Fintype.card V ≤ r^1001) (hK : Fintype.card K ≤ r^7)
    (hL : ∀ y ∈ L, (S.filter (G.Adj y)).card ≤ r^846)
    (hS : ∀ x ∈ S, (L.filter (G.Adj x)).card ≤ r^904) :
    ∃ (sing : Finset (Sym2 V)) (n : ℕ) (bs : Fin n → Batch V),
      (∀ i, (bs i).Valid G S L tag) ∧ (∀ i, (bs i).count ≤ r^886) ∧
      Pairwise (fun i j ↦ Disjoint (bs i).edges (bs j).edges) ∧
      (∀ i, Disjoint (bs i).edges sing) ∧
      lowEdges G S L = sing ∪ univ.biUnion (fun i ↦ (bs i).edges) ∧
      sing.card + n ≤ 15 * Fintype.card V ∧
      (∑ i, (bs i).count) ≤ Fintype.card V * r^846 ∧
      ∀ x ∈ S, (∑ i, (univ.filter fun j : Fin (bs i).count ↦
        ((bs i).leg j).a = x ∨ ((bs i).leg j).c = x).card) ≤ r^904 := by
  classical
  have volume := And.intro hmin hmax
  have hr0 : 0 < r := by omega
  obtain ⟨P, p, hmiss⟩ := exists_legPacking G S L
  have htotal : P.card ≤ Fintype.card V * r^846 :=
    (p.card_le hL).trans (Nat.mul_le_mul_right _ (card_le_univ L))
  obtain ⟨color, hcolor⟩ := exists_legColor P (p.foot_card_le hSL
    (fun y hy ↦ (hL y hy).trans (Nat.pow_le_pow_right hr0 (by decide : 846 ≤ 904))) hS)
  let C := (K × K) × Fin (3 * r^904 + 1)
  let c (j : Leg V) : C := ((tag j.a, tag j.c), color j)
  have htotal' : P.card ≤ Fintype.card V * r^886 := htotal.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hr0 (by decide : 846 ≤ 886)))
  obtain ⟨k, hk, hknum, hkcap⟩ := exists_bins P c (pow_pos hr0 _) htotal'
  have hkey (j) : (k j).1.1 = (tag j.a, tag j.c) := congrArg Prod.fst (hk j)
  have hfoot : (P : Set (Leg V)).Pairwise (fun i j ↦ k i = k j → Disjoint i.foot j.foot) := by
    intro i hi j hj hij he
    apply hcolor hi hj hij
    exact congrArg Prod.snd ((hk i).symm.trans ((congrArg Prod.fst he).trans (hk j)))
  obtain ⟨sing, n, bs, hv, hc, hd, hs, he, hnum, hcount, hend⟩ :=
    assemble (cap := r^886) tag p hmiss k (fun q ↦ q.1.1) hkey hfoot (fun t ↦ by
      convert! hkcap t using 1
      congr)
  refine ⟨sing, n, bs, hv, hc, hd, hs, he, ?_, hcount.trans htotal,
    fun x hx ↦ (hend x).trans ((p.end_card_le x).trans (hS x hx))⟩
  -- The number of ordered-pair/color classes is already less than the vertex budget.
  have hp : 1 ≤ r^904 := Nat.one_le_pow _ _ hr0
  have hcolors : 3 * r^904 + 1 ≤ r^905 := calc
    _ ≤ r^904 * 4 := by omega
    _ ≤ r^904 * r := Nat.mul_le_mul_left _ (by omega)
    _ = _ := (pow_succ ..).symm
  have hC : Fintype.card C ≤ Fintype.card V := calc
    Fintype.card C = (Fintype.card K * Fintype.card K) * (3 * r^904 + 1) := by simp [C]
    _ ≤ (r^7 * r^7) * r^905 := Nat.mul_le_mul (Nat.mul_le_mul hK hK) hcolors
    _ = r^919 := by rw [← pow_add, ← pow_add]
    _ ≤ r^1000 := Nat.pow_le_pow_right hr0 (by decide)
    _ ≤ _ := volume.1
  have hQ : (P.image k).card ≤ Fintype.card V + Fintype.card V := by
    convert! hknum.trans (Nat.add_le_add_right hC (Fintype.card V)) using 1
    congr
    exact Subsingleton.elim _ _
  have hnum' : sing.card + n ≤ L.card + 3 * (P.image k).card := by
    convert! hnum using 1
    congr
    exact Subsingleton.elim _ _
  have hLc := card_le_univ L
  omega

set_option exponentiation.threshold 1024 in
/-- `exists_legPlan` using the caller's equality and adjacency decisions for
filters, unions and endpoint loads. -/
theorem exists_legPlan_of_decidable {V : Type u} {K : Type v} [Fintype V] [Fintype K] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S L : Finset V) (tag : V → K) {r : ℕ}
    (hSL : Disjoint S L) (hr : 64 ≤ r) (hmin : r^1000 ≤ Fintype.card V)
    (hmax : Fintype.card V ≤ r^1001) (hK : Fintype.card K ≤ r^7)
    (hL : ∀ y ∈ L, (S.filter (G.Adj y)).card ≤ r^846)
    (hS : ∀ x ∈ S, (L.filter (G.Adj x)).card ≤ r^904) :
    ∃ (sing : Finset (Sym2 V)) (n : ℕ) (bs : Fin n → Batch V),
      (∀ i, (bs i).Valid G S L tag) ∧ (∀ i, (bs i).count ≤ r^886) ∧
      Pairwise (fun i j ↦ Disjoint (bs i).edges (bs j).edges) ∧
      (∀ i, Disjoint (bs i).edges sing) ∧
      lowEdges G S L = sing ∪ univ.biUnion (fun i ↦ (bs i).edges) ∧
      sing.card + n ≤ 15 * Fintype.card V ∧
      (∑ i, (bs i).count) ≤ Fintype.card V * r^846 ∧
      ∀ x ∈ S, (∑ i, (univ.filter fun j : Fin (bs i).count ↦
        ((bs i).leg j).a = x ∨ ((bs i).leg j).c = x).card) ≤ r^904 := by
  obtain ⟨sing, n, bs, hv, hc, hd, hs, he, hnum, hcount, hend⟩ :=
    exists_legPlan G S L tag hSL hr hmin hmax hK (fun y hy ↦ by
      convert! hL y hy using 1
      congr) (fun x hx ↦ by
      convert! hS x hx using 1
      congr)
  refine ⟨sing, n, bs, hv, hc, hd, hs, ?_, hnum, hcount, ?_⟩
  · convert! he using 1
    ext e
    simp
  · intro x hx
    convert! hend x hx using 1
    apply sum_congr rfl
    intro i _
    congr

end EG.Low
