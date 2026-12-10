import Submission.NativePrefix
import Submission.ResidueTight

/-! The native clipping certificate, obtained directly from the residue atlas. -/

namespace Erdos104.NativePrefix

theorem clip_certificate.{f,g,a,b,c,e} {Q : ℕ → ℕ} (d h : ℕ)
    (hQ : ∀ j : ℕ, ∃ N : ℕ, ∀ k : ℕ, N < k → j * Q k ≤ k^2) :
    ClipKernel.{f,g,a,b,c,e} d h Q := PrefixGeometry.Data.Atlas.tight_positions d h Q hQ

end Erdos104.NativePrefix
