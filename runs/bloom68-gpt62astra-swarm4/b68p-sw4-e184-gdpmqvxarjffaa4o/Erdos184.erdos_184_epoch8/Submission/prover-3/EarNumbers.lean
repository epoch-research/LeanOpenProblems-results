import Submission.NearNums
import Submission.OuterNumbers

/-!
# Numeric inputs for the poor and boundary ear plans

The cost bounds have the same expressions as `poorPlan` and `boundaryPlan`. The
`*_cap_plus` bounds count whole path supports; the `*_execute_room` bounds use
`jobs * L` as in `EarPlan.execute`, and the strict threshold of the cut oracle.
All divisions of counts, including the transit capacities themselves, are in `ℕ`.
-/

namespace EG.EarNumbers

/-- When a whole batch of paths of length `l-1` fits in the transit capacity,
its saturation charge is at most one vertex per `r` jobs. This compares floors,
not just the corresponding real-valued estimates. -/
private theorem saturation_le {jobs l r cap : ℕ} (hr : 0 < r) (hc : 0 < cap)
    (h : r * l ≤ cap) : jobs * l / cap ≤ jobs / r := by
  apply (Nat.le_div_iff_mul_le hr).2
  apply Nat.le_of_mul_le_mul_right (c := cap) _ hc
  calc
    _ = (jobs * l / cap * cap) * r := by ac_rfl
    _ ≤ (jobs * l) * r := Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)
    _ = jobs * (r * l) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ h

/-- Spend the unused static allowance `H`, leaving the old saturation term untouched. -/
private theorem use_allowance {sat H : ℕ} (hsat : sat ≤ H) (P old batch : ℕ) :
    P + sat + batch ≤ H + P + old + batch :=
  Nat.add_le_add_right (((Nat.add_le_add_left hsat P).trans_eq (Nat.add_comm P H)).trans
    (Nat.le_add_right ..)) _

private theorem sharp_le_whole (r jobs l cap : ℕ) :
    3*r + jobs*l/cap + r*(l+1) ≤ 3*r + jobs*(l+1)/cap + r*(l+1) :=
  Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.div_le_div_right (Nat.mul_le_mul_left jobs (Nat.le_succ l))) _) _

/-- The cut oracle with vertex cap `Zcap` accepts equality at the cap. -/
theorem strict_room {used Zcap D : ℕ} (h : used ≤ Zcap) :
    used + 2*D < Zcap + 2*D + 1 := Nat.lt_succ_of_le (Nat.add_le_add_right h _)

section Poor
open NearNums
variable {n z k M H t jobs : ℕ}

/-- The high vertices and all scheduled batches together cost at most `9*n`.
`M` is the actual number of poor edges, not the upper bound `NearNums.M n z`. -/
theorem poor_cost (B : Bounds n z k) (ht : t ≤ 2*z) (hM : M ≤ NearNums.M n z)
    (hH : H*(R n z+1) ≤ 2*M) :
    H^2 + H*t + 4*((t^2+t)*(2*R n z+1) + n + (2*M)/R n z) ≤ 9*n := by
  have hm := Nat.mul_le_mul_left 2 hM
  have hhigh := B.high_cost (B.high_bound (hH.trans hm))
  have hht : H*t ≤ 2*z*H := (Nat.mul_le_mul_left H ht).trans_eq (Nat.mul_comm ..)
  have hbatch := B.batch_cost ht
  have hcls := Nat.mul_le_mul_left (t^2+t) (show 2*R n z+1 ≤ 3*R n z+1 by omega)
  have hdiv : (2*M)/R n z ≤ (2*NearNums.M n z)/R n z := Nat.div_le_div_right hm
  omega

/-- Use the existing `Z0` at its largest certified high count. With no extra
banned vertices in `execute`, this allowance can pay for saturation even
when a poor edge is charged **two** jobs. At this cap `B.poor_room hu le_rfl`
is still the literal strict real room test for the cut oracle. -/
noncomputable abbrev poorZcap (n z : ℕ) : ℕ := Z0 n z (16*z^62)

private theorem poor_batch_fits (B : Bounds n z k) : R n z * (L z+1) ≤ Λ0 n z := by
  have hz : 1 < z := by
    by_contra! hz
    have hmax : z^2 ≤ 1 := (Nat.pow_le_pow_left hz 2).trans_eq (one_pow _)
    have hmin : 2 ≤ z^2 := (show 2 ≤ L z by unfold L; omega).trans B.local_length
    omega
  have hlen : L z + 1 ≤ z^8 := (B.local_length.trans_lt
    (Nat.pow_lt_pow_right hz (by decide : 2 < 8)))
  exact (Nat.mul_le_mul_left _ hlen).trans
    (slice_mul_pow B.z_pos (by decide : 8+12 ≤ 20))

/-- The non-sharp `RouteMany` budget, charging `jobs*(L+1)` **before** division. -/
theorem poor_cap_plus (B : Bounds n z k) (hM : M ≤ NearNums.M n z) (hj : jobs ≤ 2*M) :
    3*R n z + jobs*(L z+1)/Λ0 n z + R n z*(L z+1) ≤ poorZcap n z := by
  have hm := hj.trans (Nat.mul_le_mul_left 2 hM)
  have hsat : jobs*(L z+1)/Λ0 n z ≤ 16*z^62 :=
    (saturation_le B.R_pos B.cap0_pos (poor_batch_fits B)).trans
      ((Nat.div_le_div_right hm).trans B.high_quot)
  exact use_allowance hsat ..

/-- The sharp vertex budget (the `L+1` on the earlier paths in the batch remains). -/
theorem poor_cap (B : Bounds n z k) (hM : M ≤ NearNums.M n z) (hj : jobs ≤ 2*M) :
    3*R n z + jobs*L z/Λ0 n z + R n z*(L z+1) ≤ poorZcap n z :=
  (sharp_le_whole ..).trans (poor_cap_plus B hM hj)

/-- The literal `hroom` for `EarPlan.execute` at the one-phase degree cap `T0`. -/
theorem poor_execute_room (B : Bounds n z k) (hM : M ≤ NearNums.M n z) (hj : jobs ≤ 2*M) :
    3*R n z + jobs*L z/Λ0 n z + R n z*(L z+1) + 2*T0 n z <
      poorZcap n z + 2*T0 n z + 1 := strict_room (poor_cap B hM hj)

end Poor

section Boundary
open OuterNumbers
variable {n z m M s t jobs : ℕ}

/-- Apply with `M` the number of boundary spokes and `m` the outer edge bound. -/
theorem boundary_cost (A : Hyp n z m) (hs : n ≤ z*s) (ht : t ≤ 2*z) (hM : M ≤ m) :
    4*(t^2*(3*R n z+1) + M/R n z) ≤ 4*s :=
  Nat.mul_le_mul_left _ ((Nat.add_le_add_left (Nat.div_le_div_right hM) _).trans
    (A.class_cost hs ht))

private theorem boundary_batch_fits (A : Hyp n z m) : R n z * (L z+1) ≤ Λ n z := by
  have hz := (by decide : 1 < 10000).trans_le A.large
  have hlen : L z + 1 ≤ z^10 := Nat.pow_lt_pow_right hz (by decide : 4 < 10)
  exact (Nat.mul_le_mul_left _ hlen).trans
    (NearNums.slice_mul_pow A.z_pos (by decide : 10+15 ≤ 25))

/-- The full-support charge fits the original `OuterNumbers.Zcap`. Saturation
is at most `m/R`, an allowance already certified by `Hyp.forbidden`. -/
theorem boundary_cap_plus (A : Hyp n z m) (hj : jobs ≤ m) :
    3*R n z + jobs*(L z+1)/Λ n z + R n z*(L z+1) ≤ Zcap n z := by
  have hsat : jobs*(L z+1)/Λ n z ≤ m/R n z :=
    (saturation_le A.R_pos A.Λ_pos (boundary_batch_fits A)).trans (Nat.div_le_div_right hj)
  exact (use_allowance hsat ..).trans (A.forbidden (H := m/R n z) le_rfl)

/-- The sharp `EarPlan.execute` vertex budget. -/
theorem boundary_cap (A : Hyp n z m) (hj : jobs ≤ m) :
    3*R n z + jobs*L z/Λ n z + R n z*(L z+1) ≤ Zcap n z :=
  (sharp_le_whole ..).trans (boundary_cap_plus A hj)

/-- Works with either the single-phase degree or `Dcap`; the oracle takes the
same `D` on both sides. Use `A.oracle_room hu hd` at `D := Dcap n z`. -/
theorem boundary_execute_room (A : Hyp n z m) {D : ℕ} (hj : jobs ≤ m) :
    3*R n z + jobs*L z/Λ n z + R n z*(L z+1) + 2*D <
      Zcap n z + 2*D + 1 := strict_room (boundary_cap A hj)

end Boundary
end EG.EarNumbers
