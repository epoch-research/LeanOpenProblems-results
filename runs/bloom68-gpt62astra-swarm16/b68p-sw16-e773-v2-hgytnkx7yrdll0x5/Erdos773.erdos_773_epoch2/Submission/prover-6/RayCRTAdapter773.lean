import Submission.RayThin773
import Submission.PacketCRT773

namespace Erdos773.RayPacket

/-- Apply the two-packet theorem to the same nodes required by `PairCRTAt`.
The upstream theorem needs the modulus bounds, not separate positivity proofs. -/
theorem pairCRTAt {M N K : ℕ} (hK : 0 < K) (hM : 0 < M) (hN : 256*K ≤ N)
    (hroom : 10^6*K^8*M^4 ≤ N) : PairCRTAt M N K := by
  intro d e v v' A z _hd _he hg ld le' ud ue hbox hcard ha hb
  exact PacketCRT.two_packet (d := d) (e := e) (v₁ := v) (v₂ := v') (S := A) (z := z)
    hK hM hN hroom ld le' ud ue hg hbox hcard ha hb

end Erdos773.RayPacket
