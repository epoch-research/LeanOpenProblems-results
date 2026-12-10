import Submission.PDAsym
import Submission.PDRegularize
import Submission.PDRichBridge
import Submission.PDTaggedBound

/-! # The tagged subdivision transfer for single forbidden graphs -/

namespace Erdos571
open SimpleGraph Filter
open scoped Asymptotics

/-- An `L`-subdivision of the old edges, with a tag adjacent to each old color
class, transfers an upper degree exponent `t` to `1/(L+1-t)`. -/
theorem pathDens_upper {V : Type*} [Fintype V] (F : SimpleGraph V) (χ : V → Bool) (L : ℕ)
    (hL : 0 < L) (hF : F.Connected) (hχ : ∀ ⦃v w⦄, F.Adj v w → χ v ≠ χ w)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    (hb : (fun n : ℕ ↦ (extremalNumber n F : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1+t))) :
    (fun n : ℕ ↦ (extremalNumber n (pathDens F χ L) : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (1+1/((L:ℝ)+1-t))) := by
  have hu : 0 < 1 / ((L:ℝ)+1-t) := one_div_pos.mpr (by linarith [Nat.cast_nonneg (α := ℝ) L])
  apply upper_of_almost_regular _ hu
  intro K _
  obtain ⟨B, d0, C, _, _, _, nice⟩ := pd_nice_of_heavy hL (pd_heavy_bound F χ K L)
  let Q := C * (3^(L-1+2)*(2+B*((L-1)+1)^2))
  obtain ⟨A, hA, bound⟩ := degree_control_of_shadow F L K hL ht ht' hb Q
  refine ⟨d0, A, hA, ?_⟩
  intro n hn G _ d hd hfree hmin hmax
  obtain ⟨x, y, S, hs⟩ := nice n hn G d hd hfree hmin hmax
  obtain ⟨m, hm, hcount⟩ := pd_extremal_of_tagged hL hF hχ hfree hs
  apply bound n d m
  · calc m ≤ G.degree x + G.degree y := hm
         _ ≤ K*d + K*d := Nat.add_le_add (hmax x) (hmax y)
         _ = 2*K*d := by ring
  · simpa only [Q,Nat.mul_assoc] using hcount

end Erdos571
