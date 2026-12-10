import Submission.AliasDecode
import Submission.AliasLoad
import Submission.AliasRealize
import Submission.AliasParam
import Submission.GroupRoutes
import Submission.CoreClean
import Submission.CompressionLaw

/-! # Compressing a prepared core by routing the transitions of its quotient

The quotient partition determines one request for each visit of a cycle to a port. Port names
separate the terminal sets within each cycle, and sparsity of the frontier bounds the loads.
After lifting the cycles we need only decompose the still cut-dense remainder of the core.
-/

namespace EG184
open SimpleGraph
open scoped Classical
universe u

/-- The cost of the prepared kernel is at most the quotient cost plus seven pieces per
vertex in the original core budget. -/
theorem compression_proved : CompressionLaw.{u} 7 100 0 := by
  intro V _ _ P K k t q col ht hk _ h
  classical
  obtain ⟨T⟩ := exists_alias_template P K col h.inj
  have hM := (Nat.mul_le_mul_left (t^80) T.card_visit_le_cross).trans h.front
  have hh : k ≤ 2 * Fintype.card (K : Set V) := by
    simpa only [Finset.coe_sort_coe, Fintype.card_coe] using h.half
  have hk100 : (100*t)^100 ≤ k := by simpa using hk
  have hsep (i j : T.Visit) (hne : i ≠ j) (hg : T.group i = T.group j) :
      Disjoint ({T.start i, T.stop i} : Finset _) {T.start j, T.stop j} := by
    apply Finset.disjoint_coe.mp
    simpa only [Finset.coe_insert, Finset.coe_singleton] using T.endpoints_disjoint i j hg hne
  obtain ⟨p, hp, he, hs, hr⟩ := h.core.exists_group_routes T.start T.stop T.group ht hk100 hh hM h.palette
    (fun i => by simpa only [Finset.card_filter_le_iff] using T.group_card_le (T.group i))
    (fun x => (Nat.mul_le_mul_left _ (T.endpoint_load_le x)).trans (h.low x x.property)) hsep
  have lift := T.cost_le_aliased_add_residual p hp (fun i _ j _ hij => he i j hij) hs
  have ht80 : t^80 ≤ k := calc
    t^80 ≤ (100*t)^80 := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by decide)) _
    _ ≤ (100*t)^100 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ k := hk100
  obtain ⟨hb, hd⟩ := alias_cleaner_thresholds ht ht80 hh
  have hc := cost_cutDense hr (by omega) hb hd
  have hcard : Fintype.card (K : Set V) ≤ k := by
    simpa only [Finset.coe_sort_coe, Fintype.card_coe] using h.le_budget
  exact ⟨Aliased P K col, lift.trans (Nat.add_le_add_left (hc.trans (Nat.mul_le_mul_left 7 hcard)) _)⟩

end EG184
