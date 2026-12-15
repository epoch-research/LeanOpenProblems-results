import Mathlib

/-!
Registers for a backwards scan through a word of heights.  The two virtual
boundary registers have values zero and one.  Indices are shifted so that
level `s` has height zero.
-/

namespace ErdosRotor
namespace Heights

abbrev Level (s : ℕ) := Fin (2*s+1)
abbrev State (s : ℕ) (R : Type*) := Level s → R

def top (s : ℕ) : Level s := ⟨2*s, by omega⟩
def mid (s : ℕ) : Level s := ⟨s, by omega⟩

def below {s : ℕ} {R : Type*} [Zero R] (u : State s R) (i : Level s) : R :=
  if hi : 0 < i.val then u ⟨i.val-1, by omega⟩ else 0

def above {s : ℕ} {R : Type*} [One R] (u : State s R) (i : Level s) : R :=
  if hi : i.val+1 < 2*s+1 then u ⟨i.val+1, hi⟩ else 1

def update {s : ℕ} {R : Type*} [Zero R] [One R] [Add R] [Mul R]
    (half : R) (i : Level s) (u : State s R) : State s R :=
  fun j => if j = i then half * (below u i + above u i) else u j

def scan {s : ℕ} {R : Type*} [Zero R] [One R] [Add R] [Mul R]
    (half : R) (w : List (Level s)) (u : State s R) : State s R :=
  w.foldl (fun v i => update half i v) u

def down (s : ℕ) : List (Level s) := (List.finRange (2*s)).map fun i =>
  ⟨2*s - (i.val+1), by omega⟩

def up (s : ℕ) : List (Level s) := (List.finRange (2*s)).map fun i =>
  ⟨i.val+1, by omega⟩

def excursion (s : ℕ) : List (Level s) := down s ++ up s

def tail (s : ℕ) : List (Level s) := (List.finRange s).map fun i =>
  ⟨2*s - (i.val+1), by omega⟩

/-- The levels in order of the backwards scan (opposite to the graph order). -/
def reverseWord (s t : ℕ) : List (Level s) :=
  top s :: (List.replicate t (excursion s)).flatten ++ tail s

def word (s t : ℕ) : List (Level s) := (reverseWord s t).reverse

def rootValue {R : Type*} [Zero R] [One R] [Add R] [Mul R]
    (half : R) (s t : ℕ) : R := scan half (reverseWord s t) (fun _ => 0) (mid s)

lemma scan_append {s : ℕ} {R : Type*} [Zero R] [One R] [Add R] [Mul R]
    (half : R) (v w : List (Level s)) (u : State s R) :
    scan half (v ++ w) u = scan half w (scan half v u) := by
  simp [scan, List.foldl_append]

lemma scan_replicate {s : ℕ} {R : Type*} [Zero R] [One R] [Add R] [Mul R]
    (half : R) (w : List (Level s)) (t : ℕ) (u : State s R) :
    scan half (List.replicate t w).flatten u = (scan half w)^[t] u := by
  induction t generalizing u with
  | zero => rfl
  | succ t ih =>
    simp [List.replicate_succ, scan_append, ih, Function.iterate_succ_apply]

lemma rootValue_iterate {R : Type*} [Zero R] [One R] [Add R] [Mul R]
    (half : R) (s t : ℕ) : rootValue half s t =
    scan half (tail s) ((scan half (excursion s))^[t] (update half (top s) (fun _ => 0)))
      (mid s) := by
  change scan half ((List.replicate t (excursion s)).flatten ++ tail s)
    (update half (top s) (fun _ => 0)) (mid s) = _
  rw [scan_append, scan_replicate]

lemma length_excursion (s : ℕ) : (excursion s).length = 4*s := by
  simp [excursion, down, up]
  omega

lemma length_reverseWord (s t : ℕ) : (reverseWord s t).length = s+1+t*(4*s) := by
  have hr : (List.replicate t (excursion s)).flatten.length = t*(4*s) := by
    induction t with
    | zero => simp
    | succ n ih => simp [List.replicate_succ, length_excursion, ih, Nat.succ_mul]; omega
  simp [reverseWord, tail, hr]
  omega

lemma length_word (s t : ℕ) : (word s t).length = s+1+t*(4*s) := by
  simpa [word] using length_reverseWord s t

end Heights
end ErdosRotor
