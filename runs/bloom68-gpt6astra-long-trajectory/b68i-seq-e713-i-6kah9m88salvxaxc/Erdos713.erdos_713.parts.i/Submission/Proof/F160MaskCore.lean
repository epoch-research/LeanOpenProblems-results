import Submission.Proof.MaskCertificateTools
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Finset Cleanup MaskCleanup Finite713 Density160
namespace F160.Masks
abbrev Core := Fin 8 ⊕ Subdivision.ProperPair 8
def corePairs : List (Subdivision.ProperPair 8) := [⟨{0, 1}, by decide⟩, ⟨{0, 2}, by decide⟩, ⟨{0, 3}, by decide⟩, ⟨{0, 4}, by decide⟩, ⟨{0, 5}, by decide⟩, ⟨{0, 6}, by decide⟩, ⟨{0, 7}, by decide⟩, ⟨{1, 2}, by decide⟩, ⟨{1, 3}, by decide⟩, ⟨{1, 4}, by decide⟩, ⟨{1, 5}, by decide⟩, ⟨{1, 6}, by decide⟩, ⟨{1, 7}, by decide⟩, ⟨{2, 3}, by decide⟩, ⟨{2, 4}, by decide⟩, ⟨{2, 5}, by decide⟩, ⟨{2, 6}, by decide⟩, ⟨{2, 7}, by decide⟩, ⟨{3, 4}, by decide⟩, ⟨{3, 5}, by decide⟩, ⟨{3, 6}, by decide⟩, ⟨{3, 7}, by decide⟩, ⟨{4, 5}, by decide⟩, ⟨{4, 6}, by decide⟩, ⟨{4, 7}, by decide⟩, ⟨{5, 6}, by decide⟩, ⟨{5, 7}, by decide⟩, ⟨{6, 7}, by decide⟩]
def coreCode : Core → ℕ
  | .inl a => a.val
  | .inr p => 8 + corePairs.idxOf p
end F160.Masks
