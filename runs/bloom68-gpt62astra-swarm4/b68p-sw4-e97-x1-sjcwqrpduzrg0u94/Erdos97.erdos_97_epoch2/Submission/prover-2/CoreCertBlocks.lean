import Submission.CorePoly

/-! # Finite verification in blocks

Reduce universal checks to small, separately kernel-checked goals, so that
intermediate normal forms for different blocks of the input arrays need not
be held in memory at once. The last block wraps around modulo 337; duplicate
checks are harmless, and `byBlocks` proves that every row was visited.
-/

namespace E97Core.Cert

theorem byBlocks (p : Row → Prop)
    (w : ∀ q : Fin 22, ∀ k : Fin 16, p (Fin.ofNat 337 (16*q.val+k.val))) : ∀ i, p i := by
  intro i
  let q : Fin 22 := ⟨i.val / 16, by have := i.isLt; omega⟩
  let k : Fin 16 := ⟨i.val % 16, Nat.mod_lt _ (by decide)⟩
  have h : Fin.ofNat 337 (16*q.val+k.val) = i := by
    apply Fin.ext
    change (16*(i.val / 16) + i.val % 16) % 337 = i.val
    have := i.isLt
    omega
  simpa only [h] using w q k

end E97Core.Cert
