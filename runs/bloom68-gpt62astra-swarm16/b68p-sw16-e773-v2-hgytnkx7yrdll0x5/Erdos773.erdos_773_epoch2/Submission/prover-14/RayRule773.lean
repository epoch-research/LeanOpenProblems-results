import Submission.RayFamily773
import Submission.RayOverlap773
import Submission.RayCRTAdapter773
import Submission.ReciprocalRule773
import Submission.OneRayRule773

/-! # Two aligned square minors force an ordinary frequency tube

The loss budget is uniform over the original dyadic triples and graph hosts.
No small doubling for a joint host, and no phase shared across different rows,
is assumed. Only actual integer-coordinate lags in the original plus host are
counted in the conclusion, at width exactly `1/N` in the frequency circle.
-/

namespace Erdos773.RayPacket
open Finset Filter RowRays
open PacketSlow

/-- Geometric inverse restricted to a finite box. `Yp.Nonempty` is available
in the peak selection, and no horizontal bounds on either host are needed. -/
def Geom (M H N K B : ℕ) : Prop :=
  ∀ (Yp Ym : Host) (S : Finset (ℤ × ℤ × ℤ)), Yp.Nonempty →
    SmallHost Yp K → SmallHost Ym K →
    (∀ x ∈ S, (M:ℤ) ≤ x.1 ∧ x.1 ≤ 2*(M:ℤ) ∧ M ≤ x.2.1 ∧
        x.2.1 ≤ 2*(M:ℤ) ∧ |x.2.2| ≤ (H:ℤ)) →
    N ≤ K*S.card → AlignedHits Yp Ym S (1/(N:ℝ)) → Thin Yp N B

/-- All three synthesis stages, with their costs separated. -/
theorem geom_of_budgets {M H N K J B F C : ℕ}
    (hM : 0 < M) (hH : 0 < H) (hN : 0 < N) (hV : M*H*M ≤ N)
    (hK : 0 < K) (hJ : 0 < J) (hKF : K ≤ F) (hF : familyBudget K J B ≤ F)
    (hC : overlapCost F ≤ C)
    (recip : ReciprocalAt M ((2*RayLag.rowBudget K)^10) J (320*(M:ℝ)^4*(1/(N:ℝ))))
    (ray : OneRayAt M H N (familyRayBudget K J) B) (separate : PairCRTAt M N C) :
    Geom M H N K (thinCost C K) := by
  intro Yp Ym S hY hp hm hbox hd hits
  have bx : ∀ x ∈ S, x.1 ∈ Icc (M:ℤ) (2*M) ∧ x.2.1 ∈ Icc (M:ℤ) (2*M) ∧ |x.2.2| ≤ H := by
    intro x hx
    obtain ⟨a,b,c,d,e⟩ := hbox x hx
    exact ⟨mem_Icc.mpr ⟨a,b⟩,mem_Icc.mpr ⟨c,d⟩,e⟩
  have fam := (family_of_alignedHits S hN hH hM hp hm bx (hV.trans hd) hits hJ recip ray).mono hF
  have tw := twin_of_family_le hN hM (hK.trans_le hKF) (smallHost_mono hp hKF) fam hC
  exact thin_of_twin hN hY hp tw separate

set_option exponentiation.threshold 2048 in
/-- The full two-host aligned-minor inverse for every diverging sequence of
short scales. No reciprocal, small-gcd, ordinary-line, or density-selection
premise remains. The one slow budget is fixed before the eventual universal
quantification over ALL possible finite hosts and matched triples. -/
theorem geom_rule {M K : ℕ → ℕ} (hM : Tendsto M atTop atTop)
    (hK : NatSlow (fun k => M k^1000) K) :
    ∃ V : ℕ → ℕ, NatSlow (fun k => M k^1000) V ∧ ∀ᶠ k in atTop,
      Geom (M k) (M k^998) (M k^1000) (K k) (V k) := by
  let N k := M k^1000
  let R k := RayLag.rowBudget (K k)
  have hN : Tendsto N atTop atTop := cutoff_tendsto hM
  have hc (a : ℕ) (ha : 0<a) : NatSlow N (fun _ => a) := PacketSlow.const hN a ha
  have hR : NatSlow N R := PacketSlow.mul (hc 2 (by decide)) (PacketSlow.pow (PacketSlow.mul (hc 12 (by decide)) hK) 2)
  obtain ⟨J,hJ,recip⟩ := Reciprocal.family_reciprocal_rule hM hK
  let P k := familyRayBudget (K k) (J k)
  have hP : NatSlow N P := add hN
    (add hN (mul (mul (hc 2 (by decide)) hR) hJ) (mul (hc 832 (by decide)) hJ))
    (mul (hc 8 (by decide)) hR)
  obtain ⟨B,hB,rays⟩ := OneRay.oneRay_rule hM hP
  let F k := max (K k) (familyBudget (K k) (J k) (B k))
  have hF : NatSlow N F := PacketSlow.max hK (add hN
    (add hN (add hN (pow (mul (hc 8 (by decide)) hR) 2) (mul (hc 32 (by decide)) hR))
      (mul (mul (hc 8 (by decide)) hB) hJ)) hB)
  let C k := (2*F k)^66
  have hC : NatSlow N C := pow (mul (hc 2 (by decide)) hF) 66
  let V k := thinCost (C k) (K k)
  have hV : NatSlow N V := mul (mul (mul (hc 16 (by decide)) (pow hC 3)) (pow hK 3))
    (add hN (mul (hc 2 (by decide)) (pow hC 2)) (hc 1 (by decide)))
  refine ⟨V,hV,?_⟩
  filter_upwards [hM.eventually_gt_atTop 0,PacketSlow.pos hK,PacketSlow.pos hC,recip,rays,
    eventually_const_mul_lt hM hC 256, eventually_const_mul_lt hM (pow hC 8) (10^6)] with k hm hk cpos rc oray h256 hfit
  have hn : 0 < M k^1000 := pow_pos hm _
  have hroom : 10^6 * C k^8 * M k^4 ≤ M k^1000 := calc
    _ ≤ M k * M k^4 := Nat.mul_le_mul_right _ hfit.le
    _ = M k^5 := by ring
    _ ≤ _ := Nat.pow_le_pow_right hm (by decide)
  apply geom_of_budgets hm (pow_pos hm 998) hn (by ring_nf; rfl) hk rc.1
    (F:=F k) (le_max_left _ _) (le_max_right _ _) (overlapCost_le_pow _)
    rc.2 oray (pairCRTAt cpos hm (h256.le.trans (Nat.le_self_pow (by decide : 1000 ≠ 0) _)) hroom)

end Erdos773.RayPacket
