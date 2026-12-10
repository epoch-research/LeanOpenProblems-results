import Submission.Proof.F160Decoder
import Submission.Proof.BoundaryCriterionDepFanoWeakPairDepExtractionDepBinaryPolarityGraph
import Mathlib.FieldTheory.Finite.GaloisField

/-! Ordinary characteristic-two conclusion via F160's private-lock decoder. -/
set_option autoImplicit false
namespace F160
open Finite713

theorem free_binary_polarity (K : Type*) [Field K] [CharP K 2] :
    graph.Free (blowup (BinaryPolarity.polarity K) 3) :=
  free_blowup (BinaryPolarity.polarity_C4_free K) (BinaryPolarity.polarity_H2_free K)

theorem free_GF2k (k : ℕ) :
    graph.Free (blowup (BinaryPolarity.polarity (GaloisField 2 k)) 3) :=
  free_binary_polarity (GaloisField 2 k)

theorem no_binary_capacity3_projection (K : Type*) [Field K] [CharP K 2]
    (f : graph →g BinaryPolarity.polarity K) (hc : Capacity3 f) : False :=
  BinaryPolarity.polarity_H2_free K
    (H2_copy_of_capacity3 (BinaryPolarity.polarity_C4_free K) f hc)
end F160
