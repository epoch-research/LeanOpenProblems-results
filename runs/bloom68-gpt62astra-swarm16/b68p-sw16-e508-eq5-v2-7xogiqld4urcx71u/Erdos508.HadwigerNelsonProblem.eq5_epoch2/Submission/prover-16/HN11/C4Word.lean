import Mathlib
import Submission.HN11.SupportGap

/-! # An invariant for six-slot ternary words

The two parity classes of slots give the two distinguished invariant values. Other
words receive distinct values via their base-three codes. The finite checks use the
predicates on words themselves; decoding their codes gives an exhaustive enumeration.
-/

namespace HN11.C4

abbrev Word := Fin 6 → Fin 3

def Admissible (w : Word) : Prop :=
  (∀ k, w k ≠ w (k + 1)) ∧ (∀ k, w k = 0 → w (k + 3) ≠ 1)

def Has (w v : Word) (k : Fin 6) (a : Fin 3) : Prop := w k = a ∨ v k = a

def Compatible (w v : Word) : Prop :=
  (∀ k, Has w v k 0 → ¬ Has w v (k + 1) 0) ∧
  (∀ k, Has w v k 1 → ¬ Has w v (k + 1) 1) ∧
  (∀ k, Has w v k 0 → ¬ Has w v (k + 3) 1)

def rot (w : Word) : Word := fun k => w (k + 1)

private def cons (a : Fin 3) (n : Nat) : Nat := a.val + 3 * n

private def encode (w : Word) : Nat :=
  cons (w 0) (cons (w 1) (cons (w 2) (cons (w 3) (cons (w 4) (cons (w 5) 0)))))

/-- Which parity of slots avoids the letter `2`, or a unique code if neither does. -/
def invariant : Word → Nat := fun w =>
  if ([1, 3, 5] : List (Fin 6)).all (fun k => w k != 2) then 0
  else if ([0, 2, 4] : List (Fin 6)).all (fun k => w k != 2) then 1
  else 2 + encode w

private def digit (n : Nat) : Nat → Fin 3
  | 0 => ⟨n % 3, Nat.mod_lt _ (by decide)⟩
  | k + 1 => digit (n / 3) k

private def decode (n : Nat) : Word := fun k => digit n k.val

private theorem cons_div (a : Fin 3) (n : Nat) : cons a n / 3 = n := by
  unfold cons
  omega

private theorem cons_mod (a : Fin 3) (n : Nat) : cons a n % 3 = a.val := by
  unfold cons
  omega

private theorem encode_lt (w : Word) : encode w < 729 := by
  unfold encode cons
  omega

private theorem decode_encode (w : Word) : decode (encode w) = w := by
  funext k
  apply Fin.ext
  fin_cases k <;> simp [encode, decode, digit, cons_mod, cons_div]

private instance (w : Word) : Decidable (Admissible w) := by
  unfold Admissible
  infer_instance

private instance (w v : Word) : Decidable (Compatible w v) := by
  unfold Compatible Has
  infer_instance

private def words : List Nat := (List.range 729).filter fun n => decide (Admissible (decode n))

private theorem mem_words {w : Word} (hw : Admissible w) : encode w ∈ words := by
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (encode_lt w), by simpa [decode_encode] using hw⟩

-- Restrict the pair check to the 34 admissible words, rather than all 729 codes.
private def rotationCheck := words.all fun n => invariant (decode n) != invariant (rot (decode n))
private def pairCheck := words.all fun n => words.all fun m =>
  !decide (Compatible (decode n) (decode m)) || invariant (decode n) == invariant (decode m)

set_option maxRecDepth 4096 in
private theorem rotationCheck_true : rotationCheck = true := by decide

set_option maxRecDepth 4096 in
private theorem pairCheck_true : pairCheck = true := by decide

theorem invariant_rot {w : Word} (hw : Admissible w) : invariant w ≠ invariant (rot w) := by
  have h := List.all_eq_true.mp rotationCheck_true (encode w) (mem_words hw)
  simpa [decode_encode] using h

theorem invariant_compatible {w v : Word} (hw : Admissible w) (hv : Admissible v)
    (hc : Compatible w v) : invariant w = invariant v := by
  have h₁ := List.all_eq_true.mp pairCheck_true (encode w) (mem_words hw)
  have h₂ := List.all_eq_true.mp h₁ (encode v) (mem_words hv)
  simpa [decode_encode, hc] using h₂

end HN11.C4
