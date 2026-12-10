import Submission.CorePoly

/-! # Finite row tests used in the integer certificate

The tests below are transparent Boolean loops. `blocks_sound` justifies checking small blocks
separately; in particular, all arithmetic tests may be discharged by ordinary kernel reduction.
-/
namespace E97Core.Cert

/-- Conjunction of `p k` for `k < n`. -/
def chk (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i+1 => p i && chk p i

theorem chk_ok (p : ℕ → Bool) {n : ℕ} (h : chk p n = true) {i : ℕ} (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h' : p n = true ∧ chk p n = true := by simpa only [chk, Bool.and_eq_true] using h
    by_cases e : i=n
    · simpa [e] using h'.1
    · exact ih h'.2 (by omega)

/-- Test sixteen successive rows; at the very last block the test wraps harmlessly. -/
def block (p : Row → Bool) (b : Fin 22) : Bool :=
  chk (fun k => p (Fin.ofNat 337 (16 * b.val + k))) 16

theorem blocks_sound (p : Row → Bool) (h : ∀ b : Fin 22, block p b = true) (r : Row) : p r = true := by
  let b : Fin 22 := ⟨r.val / 16, by have hr := r.isLt; change r.val < 337 at hr; omega⟩
  have hb := chk_ok _ (h b) (Nat.mod_lt r.val (by decide : 0 < 16))
  have he : Fin.ofNat 337 (16 * b.val + r.val % 16) = r := by
    apply Fin.ext
    dsimp [Fin.ofNat, b]
    rw [Nat.div_add_mod, Nat.mod_eq_of_lt r.isLt]
  simpa only [he] using hb

end E97Core.Cert
