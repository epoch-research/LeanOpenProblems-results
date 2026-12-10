import Submission.Core

/-! The lexicographic equivalence between four base-eight digits and a position label. -/

namespace E97

/-- Lexicographic base-eight index of a state. -/
def idx (s : State) : Fin 4096 := ⟨(s 0).val*512+(s 1).val*64+(s 2).val*8+(s 3).val, by
  have := (s 0).isLt
  have := (s 1).isLt
  have := (s 2).isLt
  have := (s 3).isLt
  omega⟩

/-- Recover the four base-eight digits. -/
def unidx (i : Fin 4096) : State :=
  ![Fin.ofNat 8 (i.val / 512), Fin.ofNat 8 (i.val / 64),
    Fin.ofNat 8 (i.val / 8), Fin.ofNat 8 i.val]

@[simp] theorem idx_unidx (i : Fin 4096) : idx (unidx i) = i := by
  apply Fin.ext
  change i.val / 512 % 8 * 512 + i.val / 64 % 8 * 64 + i.val / 8 % 8 * 8 + i.val % 8 = i.val
  omega

@[simp] theorem unidx_idx (s : State) : unidx (idx s) = s := by
  have := (s 0).isLt
  have := (s 1).isLt
  have := (s 2).isLt
  have := (s 3).isLt
  funext k
  fin_cases k <;> apply Fin.ext <;> dsimp [unidx, idx, Fin.ofNat] <;> omega

theorem idx_injective : Function.Injective idx := Function.LeftInverse.injective unidx_idx

theorem idx_bijective : Function.Bijective idx := ⟨idx_injective, Function.RightInverse.surjective idx_unidx⟩

end E97
