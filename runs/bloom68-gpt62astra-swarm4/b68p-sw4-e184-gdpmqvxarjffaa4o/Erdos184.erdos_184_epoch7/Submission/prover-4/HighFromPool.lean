import Submission.HighConnectors
import Submission.HighRequests
import Submission.HighPhaseDefs
import Submission.PoolBridge

/-!
# Ordinary links from the sampled pools

Each demanding row is charged to one *primary* edge of its type touching `S`.
The representative itself is taken from the fixed ordinary pool with both ends
in `R`. No sampling or balance hypothesis is needed on the primary graph.
-/

namespace EG

open Finset SimpleGraph

universe u v
variable {V : Type u} [Fintype V] {H : SimpleGraph V}

namespace PathPartition

/-- Every vertex of a partition path is incident to a primary edge: the paths
are nontrivial, including at their first and last vertices. -/
theorem forall_support_of_edges (D : PathPartition H) {P : V → Prop}
    (hP : ∀ e ∈ H.edgeSet, ∀ x ∈ e, P x) : ∀ i x, x ∈ (D.path i).walk.support → P x := by
  intro i x hx
  obtain ⟨e, he, hxe⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil
    (Walk.not_nil_of_ne (D.nontrivial i))).mp hx
  exact hP e (D.edgeSubset i he) x hxe

/-- The pointwise no-active-vertex condition used by the high main phase. -/
theorem no_active_of_edges (D : PathPartition H) {R : Finset V}
    (hR : ∀ e ∈ H.edgeSet, ∀ x ∈ e, x ∉ R) : ∀ i x, x ∈ (D.path i).walk.support → x ∉ R :=
  D.forall_support_of_edges hR

/-- Finset form of `no_active_of_edges`, for the caller's vertex equality. -/
theorem disjoint_support_of_edges [DecidableEq V] (D : PathPartition H) {R : Finset V}
    (hR : ∀ e ∈ H.edgeSet, ∀ x ∈ e, x ∉ R) : ∀ i, Disjoint (D.path i).walk.support.toFinset R :=
  fun i => disjoint_left.mpr fun x hx => D.no_active_of_edges hR i x (List.mem_toFinset.mp hx)

end PathPartition

namespace High
open Pools

variable {K : Type v} {G : SimpleGraph V} {lab : V → K} {L : Finset K} {S R : Finset V} {r Z : ℕ}

/-- Even with repeated transitions on one path, distinct demanding rows charge
*different* edges in the selected-touching part of the ordinary pool. -/
theorem card_demandRows_le_touch {k : ℕ} (d : Data G lab L k Z) (D : PathPartition H)
    (hOrd : ∀ e ∈ H.edgeSet, ¬(Sym2.map lab e).IsDiag → e ∈ undir (d.ord (Sym2.map lab e)))
    (hTouch : ∀ e ∈ H.edgeSet, ∃ z ∈ S, z ∈ e) {t : Sym2 K} (ht : ¬t.IsDiag) :
    (demandRows lab D.path t).card ≤ (touch S (undir (d.ord t))).card := by
  apply card_demandRows_le_of_primary
  · intro i j hij
    exact disjoint_left.mpr fun e hi hj => hij (D.edge_unique (by simpa [pe] using hi)
      (by simpa [pe] using hj))
  · rintro i e he rfl
    have heH : e ∈ H.edgeSet :=
      D.edgeSubset i (by simpa only [Walk.mem_edgeSet, pe, List.mem_toFinset] using he)
    exact mem_touch.mpr ⟨hOrd e heH ht, hTouch e heH⟩

set_option exponentiation.threshold 1004 in
private theorem ordinary_budget {m n : ℕ} (hr : 64 ≤ r) (hm : m ≤ r^1001) (hn : n ≤ 2*m) :
    4 * 10 * n ≤ r^604 * r^400 := calc
  _ ≤ (4*10) * (2 * r^1001) := Nat.mul_le_mul_left _ (hn.trans (Nat.mul_le_mul_left _ hm))
  _ ≤ r * (r * r^1001) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
  _ = r^1003 := by rw [pow_succ' r 1002, pow_succ' r 1001]
  _ ≤ r^(604+400) := Nat.pow_le_pow_right (by omega) (by decide)
  _ = _ := Nat.pow_add ..

section Construction
set_option exponentiation.threshold 1004

variable [DecidableEq V] (d : Data G lab L (r^400) Z) (D : PathPartition H)
  (hr : 64 ≤ r) (hm : Fintype.card V ≤ r^1001) (hL : L.card ≤ r^7)
  (hlabel : ∀ i x, x ∈ (D.path i).walk.support → lab x ∈ L)
  (hOrd : ∀ e ∈ H.edgeSet, ¬(Sym2.map lab e).IsDiag → e ∈ undir (d.ord (Sym2.map lab e)))
  (hTouch : ∀ e ∈ H.edgeSet, ∃ z ∈ S, z ∈ e)
  (hPrimary : ∀ t ∈ pairTypes L, 20 * (touch S (undir (d.ord t))).card ≤ (undir (d.ord t)).card)
  (hReserve : ∀ t ∈ pairTypes L, (undir (d.ord t)).card ≤ 10 * (both R (undir (d.ord t))).card)

include hr hm hL hlabel hOrd hTouch hPrimary hReserve

/-- Strong pool-valued form: every link belongs to the canonical ordinary pool
at its *own* label type, with both endpoints active. -/
theorem exists_linkPlan_mem_both : ∃ plan : LinkPlan lab D.path,
    (∀ i e, e ∈ plan.link i → e ∈ both R (undir (d.ord (Sym2.map lab e)))) ∧
    ∀ x, (univ.filter fun i => x ∈ feet (plan.link i)).card ≤ r^618 := by
  let F (t : Sym2 K) := undir (d.ord t)
  let A (t : Sym2 K) := both R (F t)
  have htypes (i) : crossTypes lab (D.path i) ⊆ pairTypes L := by
    classical
    exact fun _ ht => mem_filter.mpr
      ⟨crossTypes_subset_sym2 lab _ L (hlabel i) ht, (mem_crossTypes.mp ht).2⟩
  have hdeg (t : Sym2 K) (x : V) : incidentCount (F t) x * r^400 ≤ (F t).card := by
    rw [incidentCount_eq_card_filter]
    exact d.bal_undir t x
  have hd (t) (ht : t ∈ pairTypes L) : (demandRows lab D.path t).card ≤ (A t).card := by
    classical
    apply (card_demandRows_le_touch d D hOrd hTouch (mem_filter.mp ht).2).trans
    have h := (hPrimary t ht).trans (hReserve t ht)
    change (touch S (undir (d.ord t))).card ≤ (both R (undir (d.ord t))).card
    omega
  have hb : 4 * 10 * Fintype.card (Fin D.n) ≤ r^604 * r^400 := by
    simpa only [Fintype.card_fin] using ordinary_budget hr hm D.count_le
  obtain ⟨plan, hmem, hload⟩ := exists_linkPlan lab D.path (pairTypes L) F A
    (Nat.pow_pos (by omega)) htypes (fun t _ => both_subset R (F t))
    (fun _ _ _ he => d.type_of_mem_undir (mem_both.mp he).1) hReserve (fun t _ => hdeg t) hd hb
  refine ⟨plan, hmem, fun x => (hload x).trans ?_⟩
  have hcard : (pairTypes L).card ≤ r^14 := calc
    _ ≤ (r^7)^2 := (card_pairTypes_le L).trans (Nat.pow_le_pow_left hL 2)
    _ = _ := (pow_mul r 7 2).symm
  exact (Nat.mul_le_mul_right _ hcard).trans_eq (pow_add r 14 604).symm

/-- Ordinary link plan with the high-phase geometry and the public row-load budget. -/
theorem exists_linkPlan_fromPool : ∃ plan : LinkPlan lab D.path,
    (∀ i e, e ∈ plan.link i → e ∈ G.edgeSet ∧ CrossEdge lab R e) ∧
    ∀ x, (univ.filter fun i => x ∈ feet (plan.link i)).card ≤ r^630 := by
  obtain ⟨plan, hmem, hload⟩ :=
    exists_linkPlan_mem_both d D hr hm hL hlabel hOrd hTouch hPrimary hReserve
  refine ⟨plan, ?_, fun x => (hload x).trans (Nat.pow_le_pow_right (by omega) (by decide))⟩
  classical
  intro i e he
  obtain ⟨ho, hR⟩ := mem_both.mp (hmem i e he)
  exact ⟨d.undir_subset_edgeSet _ ho, (mem_filter.mp (d.pairType_of_mem_undir ho)).2, hR⟩

end Construction
end High
end EG
