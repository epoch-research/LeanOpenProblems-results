import Submission.OrbitTemplates
import Submission.QDefs

/-! # Coarse quantized words on the radix orbit -/

namespace Erdos138.Q

/-- A single short menu covers all starts and steps, uniformly in the radix. -/
theorem quantized_templates (k m : ℕ) (hk : 2 ≤ k) (hs : 0 < 4*k) :
    ∃ W : Finset (Fin k → Row m (4*k)), W.card ≤ k^(20*m) ∧
      ∀ B a d : ℕ, wfun k (fun n => lab B m (4*k) n hs) a d ∈ W := by
  obtain ⟨W, hw, hW⟩ := OrbitTemplates.finite_quotient_templates k (4*k) m (by omega) hs
  refine ⟨W, hw.trans ?_, fun B a d => ?_⟩
  · have hp : 36 ≤ k^15 := (by norm_num : 36 ≤ 2^15).trans (Nat.pow_le_pow_left hk 15)
    have h1 : 1 ≤ k^3 := one_le_pow₀ (by omega : 1 ≤ k)
    have hc : k*(4*k)*(2*k*k*(4*k)+1) ≤ k^20 := calc
      _ ≤ k*(4*k)*(2*k*k*(4*k)+k^3) := by gcongr
      _ = k^5 * 36 := by ring
      _ ≤ k^5 * k^15 := Nat.mul_le_mul_left _ hp
      _ = k^20 := by ring
    rw [pow_mul]
    exact Nat.pow_le_pow_left hc m
  · have hm := hW (4*k*a) (4*k*d) (fun i => B^(i.val+1))
    convert hm using 1
    funext t i
    apply Fin.ext
    change (4*k*(a+t.val*d)/B^(i.val+1))%(4*k)=(4*k*a+t.val*(4*k*d))/B^(i.val+1)%(4*k)
    rw [mul_add]; ring_nf

end Erdos138.Q
