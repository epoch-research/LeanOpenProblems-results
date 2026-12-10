import Std


namespace DenseOpenHex
set_option maxRecDepth 100000
set_option maxHeartbeats 0
abbrev Word := Fin 729
def slot (w : Word) (j : Nat) : Nat := w.val / (3 ^ (j % 6)) % 3
def valid (w : Word) : Bool := (List.range 6).all fun j =>
  slot w j != slot w (j+1) && !(slot w j == 1 && slot w (j+3) == 2)
def has (v w : Word) (j t : Nat) : Bool := slot v j == t || slot w j == t
def switchOK (v w : Word) : Bool := (List.range 6).all fun j =>
  !(has v w j 1 && has v w (j+1) 1) && !(has v w j 2 && has v w (j+1) 2) &&
  !(has v w j 1 && has v w (j+3) 2)
def turn (w : Word) : Word := ⟨(w.val*3 + w.val/243) % 729, Nat.mod_lt _ (by decide)⟩
def key (w : Word) : Nat :=
  if !([0,2,4].any fun j => slot w j == 0) then 0 else
  if !([1,3,5].any fun j => slot w j == 0) then 1 else w.val+2
private def good : List Word := [91, 92, 100, 101, 104, 140, 146, 172, 173, 178, 181, 182, 196, 208, 273, 276, 300, 302, 303, 308, 312, 416, 420, 438, 516, 519, 520, 532, 534, 543, 546, 586, 588, 624]
private theorem allGood : ∀ w : Word, valid w = true → w ∈ good := by decide +kernel
private theorem cert : good.all (fun v => good.all (fun w =>
    !(switchOK v w) || key v == key w)) = true := by decide +kernel
private theorem rotCert : good.all (fun w => key w != key (turn w)) = true := by decide +kernel

theorem switch_key_eq (v w : Word) (a : valid v = true) (b : valid w = true)
    (h : switchOK v w = true) : key v = key w := by
  have f := List.all_eq_true.mp (List.all_eq_true.mp cert v (allGood v a)) w (allGood w b)
  simpa [h] using f

theorem turn_key_ne (w : Word) (ok : valid w = true) : key w ≠ key (turn w) := by
  simpa using List.all_eq_true.mp rotCert w (allGood w ok)

inductive Chain : Word → Word → Prop where
  | refl (v) : Chain v v
  | snoc {u v w} : Chain u v → valid v = true → valid w = true → switchOK v w = true → Chain u w

theorem chain_key {v w : Word} (h : Chain v w) : key v = key w := by
  induction h with
  | refl => rfl
  | snoc _ a b h ih => exact ih.trans (switch_key_eq _ _ a b h)

theorem no_chain_to_turn (w : Word) (ok : valid w = true) : ¬Chain w (turn w) :=
  fun h => turn_key_ne w ok (chain_key h)

theorem slot_turn_next : ∀ (w : Word) (j : Fin 6), slot (turn w) (j.val+1) = slot w j := by
  decide +kernel
end DenseOpenHex
