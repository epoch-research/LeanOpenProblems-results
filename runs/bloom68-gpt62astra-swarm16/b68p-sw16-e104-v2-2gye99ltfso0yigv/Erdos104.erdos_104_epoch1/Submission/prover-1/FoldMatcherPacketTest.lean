import Submission.FoldMatcher
import Submission.PacketProlong
open Erdos104 Erdos104.FoldMatcher Polynomial
open scoped PowerSeries IntermediateField
namespace Erdos104.FoldMatcherPacketTest
variable {k K R ι : Type*} [Field k] [CharZero k] [Field K] [Field R]
  [Algebra k K] [Algebra k R] [IsAlgClosed R] [Fintype ι]
theorem packet_bound {H : k[X][X][X]} (hir : Irreducible H) (d : ℕ) (hp : 0 < H.natDegree)
    (hdC : H.natDegree ≤ d) (hdB : ∀ l, (H.coeff l).natDegree ≤ d)
    (sB sC : Set K) (b : ι → IntermediateField.adjoin k sB) (c : ι → IntermediateField.adjoin k sC)
    (j : ι) (a : K) (hon : ∀ i, PacketProlong.eval3 (algebraMap k K) a (b i) (c i) H = 0)
    (hind : PairIndependent k (b j : K) (c j : K))
    (hV : ∀ v : IntermediateField.adjoin k sB, IsAlgebraic k⟮b j⟯ v)
    (hW : ∀ w : IntermediateField.adjoin k sC, IsAlgebraic k⟮c j⟯ w)
    (hbInj : Function.Injective b) (hcRev : ∀ i, IsAlgebraic k⟮c i⟯ (c j))
    (A B C : R⟦X⟧) (hfold : PacketProlong.eval3 (algebraMap k R⟦X⟧) A B C H = 0)
    (htA : Transcendental k (PowerSeries.constantCoeff A)) (htB : Transcendental k (PowerSeries.constantCoeff B))
    (htC : Transcendental k (PowerSeries.constantCoeff C))
    (dA : PowerSeries.coeff 1 A = 0) (dB : PowerSeries.coeff 1 B = 0) (dC : PowerSeries.coeff 1 C ≠ 0) :
    Fintype.card ι ≤ 2 * d * d := by
  let incl := seriesIncl k R
  have hi := seriesIncl_injective k R
  have hs := algebraic_union_of_unary (b j) (c j) hV hW
  obtain ⟨f, g, hb, hc, hon'⟩ := exists_packet_maps incl hi hir sB sC b c j a hon hind hs A B C hfold htB dB dC
  exact PacketProlong.card_le_of_series incl hi f g b c j hV hW hbInj hcRev A B C hb hc
    htA htB htC dA dB dC H hir hp.ne' d hdC hdB hon'
end Erdos104.FoldMatcherPacketTest
