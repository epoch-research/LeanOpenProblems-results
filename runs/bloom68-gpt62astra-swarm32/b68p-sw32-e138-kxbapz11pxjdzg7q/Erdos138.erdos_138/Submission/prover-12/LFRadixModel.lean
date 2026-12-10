import Submission.LFDigits
import Submission.LFQuadratic

/-! # Concrete curvature certificates on an ordinary progression -/
namespace Erdos138.LF

theorem radix_model {b h M k a d : ℕ} (hb : 0<b) (hh : 0<h) (hk : 0<k)
    (hd : 0<d) (hc : b.Coprime M) (hM : 2*k^2 < M)
    (box : ∀ t : Fin k, a+t.val*d < b^h) :
    ∃ g : ℕ, ∃ V : Fin h → ℤ, 0<g ∧ g ≤ k ∧ 0 < slopeNorm V ∧
        slopeNorm V ≤ h*b^2 ∧
        ParallelDigits (fun t : Fin k => digitLabel b h M (a+t.val*d))
          (fun t => digitVec b h (a+t.val*d)) g V := by
  obtain ⟨g,hg,hgk,V,Vnz,Vbd,par⟩ := exists_parallel_digit_slope b h M k a d hb hh hk hd hc hM box
  exact ⟨g,V,hg,hgk,slopeNorm_pos Vnz,slopeNorm_le (fun i => by exact_mod_cast (show ((V i).natAbs:ℤ) ≤ (b:ℤ) by simpa using Vbd i)),par⟩

theorem radix_norm_bound {b : ℕ} (hb : 0<b) (h n : ℕ) :
    normRead (digitVec b h n) ≤ h*b^2 :=
  normRead_le (fun i => (Nat.mod_lt (n/b^i.val) hb).le)

end Erdos138.LF
