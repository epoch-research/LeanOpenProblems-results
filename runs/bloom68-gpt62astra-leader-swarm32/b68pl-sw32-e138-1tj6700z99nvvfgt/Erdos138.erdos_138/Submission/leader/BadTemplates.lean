import Submission.Defs
import Submission.FloorMenus
/-! # Covering the sequence of energy residues by a polynomial-size family of templates -/
namespace E138

theorem bad_templates {B m K R k j q : ℕ} (hk : 0 < k) (hq : 0 < q) :
    ∃ T : Finset (Fin k → ℤ), T.card ≤ ((k+1)^8)^(B+1) * q^(2*(B+1)) ∧
      ∀ a d, (fun t : Fin k => energy B m K R (a+t.val*d) j % (q : ℤ)) ∈ T := by
  classical
  let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨U,hc,hm⟩ := vector_floor_templates k q (B+1) hk hq
  let decode (w : Fin k → Fin (B+1) → ℤ) := fun t : Fin k =>
    (∑ i : Fin B, (w t i.castSucc - (R : ℤ) * w t i.succ)^2) % (q : ℤ)
  refine ⟨U.image decode, Finset.card_image_le.trans (hc.trans ?_), ?_⟩
  · rw [pow_mul, ← mul_pow]
    apply Nat.pow_le_pow_left
    calc k*q*(2*k*k*q+1) ≤ k*q*(2*k*k*q+q) := Nat.mul_le_mul_left _ (by omega)
         _ = (2*k^3+k)*q^2 := by ring
         _ ≤ (k+1)^8*q^2 := by gcongr; nlinarith only [Nat.zero_le (k^8), Nat.zero_le (k^7), Nat.zero_le (k^6), Nat.zero_le (k^5), Nat.zero_le (k^4), Nat.zero_le (k^3), Nat.zero_le (k^2), Nat.zero_le k]
  · intro a d
    let A (i : Fin (B+1)) : ℝ := (K:ℝ) * a / (R:ℝ)^i.val + (j:ℝ)/m
    let Z (i : Fin (B+1)) : ℝ := (K:ℝ) * d / (R:ℝ)^i.val
    have heq (t : Fin k) (i : Fin (B+1)) :
        ⌊A i + t.val*Z i⌋ = chart m K R (a+t.val*d) i.val j := by
      unfold A Z chart; congr 1; push_cast; ring
    refine Finset.mem_image.mpr ⟨_, hm A Z, ?_⟩
    funext t
    change (∑ i : Fin B, ((⌊A i.castSucc + t.val * Z i.castSucc⌋ % (q : ℤ)) -
          (R : ℤ) * (⌊A i.succ + t.val * Z i.succ⌋ % (q : ℤ)))^2) % (q : ℤ) = _
    simp_rw [heq]
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    simp [energy, dig]
end E138
