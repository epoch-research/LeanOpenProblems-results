import Submission.ResidualPack
import Submission.DenseSeed
import Submission.CFSFinal
import Submission.BipartiteBound

/-! # Residual packing after both types of routes have been drawn inside the core -/
namespace Erdos184.ResidualCore
open SimpleGraph Finset Erdos184.DenseAssembly

universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem residualPack {M : ℕ} (w : DenseSeed.Witness G M 100 2002 64)
    (E : Finset (Sym2 V))
    (hcap : ∀ v ∈ w.core, (E.filter (fun e ↦ v ∈ e)).card ≤
        2 * ((Fintype.card V / w.A^10) + (Fintype.card V / w.A^20 + Fintype.card V / w.A^20))) :
    Pack G ((G.between w.core w.core).edgeSet \ (E : Set (Sym2 V))) (7*w.core.card) := by
  let n := Fintype.card V
  have hAl := w.log_bound
  change 64 + (Nat.log 2 n + 1) ≤ w.A at hAl
  have ha : 64 ≤ w.A := by omega
  have halog : Nat.log 2 n + 1 ≤ w.A := by omega
  have hroom (k : ℕ) (hk : k ≤ 2002) : w.A ^ k ≤ n :=
    (Nat.pow_le_pow_right (lt_of_lt_of_le (by decide : 0 < 64) ha) hk).trans w.room
  have hhalf := cap_half (n := n) w.strength ha (hroom 10 (by decide))
    (b := 2 * ((n / w.A^10) + (n / w.A^20 + n / w.A^20))) (by omega)
  apply pack_of_expander_cost G E (A:=w.A) (R:=1000) w.expand hcap w.strength w.size_bound
    (hroom _ (by decide)) ha halog hhalf
  intro hexp ha4 hlog4 hs4 hp4
  let H := resid G w.core E
  have hset : CFSNum.Setup (Fintype.card w.core) (4*w.A)
      (w.s - 2 * ((n/w.A^10) + (n/w.A^20 + n/w.A^20))) := by
    simpa only [Fintype.card_coe, Nat.log2_eq_log_two] using
      (show CFSNum.Setup w.core.card (4*w.A)
        (w.s - 2 * ((n/w.A^10) + (n/w.A^20 + n/w.A^20))) from
          ⟨ha4, Nat.log2_eq_log_two ▸ hlog4, hs4, hp4⟩)
  have hc := CFSFinal.expander_cost H hset (fun A ↦ hexp A (Finset.subset_univ _)) 2
    (fun B hB ↦ Partition.costLE_of_isBipartite B hB)
  simpa only [Fintype.card_coe] using hc

/-- Router-friendly presentation, changing the finite used-edges bound back into two unions
of walk edge sets. The incidence bound is in bulk-first order; `combineCoreParts` expects
spoke-first order. -/
theorem residualPack_routes {M : ℕ} (w : DenseSeed.Witness G M 100 2002 64)
    {I J : Type*} [Fintype I] [Fintype J] {x y : I → V} {u v : J → V}
    (bulk : ∀ i, G.Walk (x i) (y i)) (spoke : ∀ j, G.Walk (u j) (v j))
    (hcap : ∀ v, (((univ.biUnion fun i ↦ (bulk i).edges.toFinset) ∪
      (univ.biUnion fun j ↦ (spoke j).edges.toFinset)).filter (fun e ↦ v ∈ e)).card ≤
        2 * ((Fintype.card V / w.A^10) + (Fintype.card V / w.A^20 + Fintype.card V / w.A^20))) :
    Pack G ((G.between w.core w.core).edgeSet \ ((⋃ j, (spoke j).edgeSet) ∪
      (⋃ i, (bulk i).edgeSet))) (7*w.core.card) := by
  rw [Set.union_comm, ← coe_used G bulk spoke]
  exact residualPack w _ (fun v _ ↦ hcap v)

end Erdos184.ResidualCore
