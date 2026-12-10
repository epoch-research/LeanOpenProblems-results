import Submission.CayleyProjectedRank
import Submission.PositiveFrameBounds

/-! # The canonical positive-frame bounds from signed Cayley projection -/
namespace Erdos1083.CayleyRank

theorem positiveBounds (ι : Type*) {m : ℕ} (hm : 1 ≤ m) (q : ℕ) :
    PositiveFrameBounds.Bounds ι m q (cost (m+1) q) := by
  have hd : 2 ≤ m+1 := by omega
  constructor
  · intro E a b s D hD hs hmass hreg hclip
    have H := point hd (0 : Fin (m+1)) 1 (Or.inl rfl) E a b (b₀:=1) hD hs
      (by simpa only [one_mul] using hmass) hreg hclip
    rw [max_self,mul_one] at H
    exact H
  · intro E u s c D hD hs hreg hclip f hf hdeg hz
    exact rays hd (0 : Fin (m+1)) 1 (Or.inl rfl) E u (fun i => PositiveFrameBounds.ray (u i)) hD hs
      hreg hclip (fun _ _ => ⟨1, (one_smul _ _).symm⟩) f hf hdeg hz

end Erdos1083.CayleyRank
