import Submission.RayLagJoint773

/-! # Plus packets on the counted nonzero signed square-ray lags -/

namespace Erdos773.PacketFinish

open Finset RayHost RowRays RayLag

variable {Yp Ym : Host} {T : Finset ℤ} {V : ℤ → Finset ℕ} {φ : ℤ → Phase}
  {H M K J S : ℕ} {l : ℤ} {v : Phase} {e η : ℝ}

/-- Project the joint witness at its original signed lag. Only the box bound uses `|h|`. -/
theorem plus_packet_at_squareRayLag
    (hT : ∀ a ∈ T, |a| ≤ (H : ℤ)) (hV : ∀ a ∈ T, V a ⊆ Icc M (2 * M))
    (hits : ∀ a ∈ T, ∀ r ∈ squareDiffs (V a), RayHit Yp Ym l a (φ a) r e)
    (hbase : ∀ a ∈ T, ‖S • φ a - a • v‖ ≤ η) (hη : 0 ≤ η)
    {h : ℤ} (hh : h ∈ squareRayLags T V) :
    h ≠ 0 ∧ |h| ≤ 4 * ((H * M^2 : ℕ) : ℤ) ∧
      ∃ z : Phase, (h, z) ∈ W Yp 1 ∧
        ‖((S : ℤ) * l) • z - h • v‖ ≤ S * e + 4 * (M : ℝ)^2 * η := by
  obtain ⟨h0, a, ha, _, n, hn, m, hm, _, heq, z, _, hz, herr, _⟩ :=
    joint_square_packets hη hV hbase hits hh
  refine ⟨h0, ?_, z, (mem_jointSupport.mp hz).1, herr⟩
  have hr : sqZ n - sqZ m ∈ squareDiffs (V a) := mem_squareDiffs.mpr ⟨n, hn, m, hm, rfl⟩
  calc
    |h| = |sqZ n - sqZ m| * |a| := by rw [← heq, abs_mul]
    _ ≤ (4 * (M : ℤ)^2) * H :=
      mul_le_mul (abs_of_mem_squareDiffs (hV a ha) hr) (hT a ha) (abs_nonneg a) (by positivity)
    _ = 4 * ((H * M^2 : ℕ) : ℤ) := by push_cast; ring

/-- The finite set is `squareRayLags T V` itself: the count and the plus packets
use the same nonzero signed products, with no extra selection or multiplicity loss. -/
theorem rich_square_packets
    (hH : 2 * K ≤ H) (hM : 2 * J ≤ M) (hdT : H ≤ K * T.card)
    (hT : ∀ a ∈ T, |a| ≤ (H : ℤ)) (hdV : ∀ a ∈ T, M ≤ J * (V a).card)
    (hV : ∀ a ∈ T, V a ⊆ Icc M (2 * M))
    (hits : ∀ a ∈ T, ∀ r ∈ squareDiffs (V a), RayHit Yp Ym l a (φ a) r e)
    (hbase : ∀ a ∈ T, ‖S • φ a - a • v‖ ≤ η) (hη : 0 ≤ η) :
    ∃ L : Finset ℤ,
      H * M^2 ≤ 16 * K * J^2 * dBound (4 * M^2) * dBound (H * (4 * M^2)) * L.card ∧
      ∀ h ∈ L, |h| ≤ 4 * ((H * M^2 : ℕ) : ℤ) ∧
        ∃ z : Phase, (h, z) ∈ W Yp 1 ∧
          ‖((S : ℤ) * l) • z - h • v‖ ≤ S * e + 4 * (M : ℝ)^2 * η :=
  ⟨squareRayLags T V, rich_squareRayLags hH hM hdT hdV hT hV,
    fun _ hh => (plus_packet_at_squareRayLag hT hV hits hbase hη hh).2⟩

end Erdos773.PacketFinish
