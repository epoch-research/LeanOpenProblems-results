import Submission.JobRouter
import Submission.ScaledRouter

/-! # Giving the simultaneous scheduler its supply of paths in a dense block -/

open scoped Classical
open Finset SimpleGraph EGScale EGScale.Scale EGShell EGJobs
universe u v w
variable {V : Type u} [Fintype V]

/-- Interface conversion: a used-edge degree bound valid everywhere is in
particular valid on the routing block. -/
lemma EGShell.LocalOracle.supply {G : SimpleGraph V} {B Z U : Finset V}
    {hits len maxUsed maxX : ℕ} (o : LocalOracle G B Z U hits len)
    (room : maxX + Z.card + 3*maxUsed < hits) :
    Supply (reserveGraph G (B\Z) U) (↑(B\Z)) (↑U) len maxUsed maxX := by
  intro a b ha hb used X hused hX haX hbX
  exact o used X maxUsed (fun v _ ↦ hused v) (by omega) a ha b hb haX hbX

namespace EGHost.Data
variable {G : SimpleGraph V} {S U : Finset V} {A : ℕ} (t : EGHost.Data G S A)

/-- The number of busy exceptions is much smaller than the block. -/
lemma busy_le_D : t.Z.card ≤ D S.card t.L := by
  have hs : Scale S.card t.L := ⟨t.large,t.room⟩
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos hs.pos)).mpr
  exact (Nat.mul_le_mul_left _ (hs.lpowsucc 32 224 (by decide))).trans t.Z_bound

/-- Choose the reservoir first (`t.router`); then give this procedure any job
family whose total traffic, endpoint multiplicities and batch sizes satisfy
the numeric budgets. The returned schedule lives in the reserve graph, not
just in the original graph with unrestricted single-edge paths. -/
lemma schedule {I : Type v} [Fintype I] {β : Type w}
    (o : LocalOracle G t.B t.Z U (hits S.card t.L) (t.L^2)) (f : Family V I β)
    {m num ep batch : ℕ} (hm : m ≤ S.card * tier S.card t.L 256)
    (hnum : num ≤ 32*(S.card+m)) (hep : ep ≤ 32*(D S.card t.L+1))
    (hbatch : batch ≤ 32*(D S.card t.L+1)) (hlim : Limits f num ep batch 0)
    (hc : f.Compatible) (hi : f.Inside ↑(t.B\t.Z)) :
    Nonempty (Schedule (reserveGraph G (t.B\t.Z) U) f ↑U) := by
  let hs : Scale S.card t.L := ⟨t.large,t.room⟩
  obtain ⟨hR,hN,room⟩ := hs.sched hm t.busy_le_D hnum (le_refl (t.L^2)) hep hbatch
  exact schedule_family f hlim hc hi hR hN (o.supply (by simpa only [Nat.add_zero] using room))

end EGHost.Data
