import FormalConjecturesUtil

/-! # Finite path maps and restrictions to consecutive subpaths -/

open SimpleGraph Finset Fintype

namespace Erdos571.ApexPaths

abbrev Seq (V : Type*) (h : ℕ) := Fin (h+1) → V

/-- An injective sequence joined successively by graph edges. -/
def MapPath {V : Type*} (G : SimpleGraph V) (h : ℕ) (p : Seq V h) : Prop :=
  Function.Injective p ∧ ∀ i : Fin h, G.Adj (p i.castSucc) (p i.succ)

/-- A path segment with length `l` beginning at position `i`. -/
def seg {V : Type*} {h : ℕ} (p : Seq V h) (i l : ℕ) (hil : i+l ≤ h) : Seq V l :=
  fun k ↦ p ⟨i+k.val, by omega⟩

lemma MapPath.seg {V : Type*} {G : SimpleGraph V} {h : ℕ} {p : Seq V h} (hp : MapPath G h p)
    (i l : ℕ) (hil : i+l ≤ h) : MapPath G l (seg p i l hil) := by
  refine ⟨fun a b hab ↦ ?_, fun k ↦ ?_⟩
  · simpa [seg, Fin.ext_iff] using hp.1 hab
  · exact hp.2 ⟨i+k.val, by omega⟩

/-- Rich endpoints allow a path avoiding any small forbidden interior set. -/
def Rich {V : Type*} (G : SimpleGraph V) (h R : ℕ) (x y : V) : Prop :=
  ∀ S : Finset V, S.card ≤ R → ∃ p : Seq V h, MapPath G h p ∧ p 0 = x ∧ p (Fin.last h) = y ∧
    ∀ i : Fin (h+1), 0 < i.val → i.val < h → p i ∉ S

/-- A common bound on the fiber fixing the head, second vertex and tail. -/
noncomputable def tripleCount {V : Type*} {h : ℕ} (P : Finset (Seq V h)) (hh : 0 < h)
    (x v y : V) : ℕ := open Classical in
  (P.filter (fun p ↦ p 0 = x ∧ p ⟨1, by omega⟩ = v ∧ p (Fin.last h) = y)).card

/-- Endpoint fiber size. -/
noncomputable def endsCount {V : Type*} {h : ℕ} (P : Finset (Seq V h)) (x y : V) : ℕ :=
  open Classical in (P.filter (fun p ↦ p 0 = x ∧ p (Fin.last h) = y)).card

end Erdos571.ApexPaths

namespace Erdos571.ApexPaths

/-- Every endpoint pair supports few distinct segments of these lengths, separately
at every starting position. Length zero is harmless but not required. -/
def GoodSegs {V : Type*} [DecidableEq V] {H : ℕ} (P : Finset (Seq V H)) (h F : ℕ) : Prop :=
  ∀ l, 1 ≤ l → l ≤ h → ∀ i (hpos : i+l ≤ H) x y,
    endsCount (P.image (fun p ↦ seg p i l hpos)) x y ≤ F

/-- Paths of a fixed length `j+2` in one role-separated link, one per middle
endpoint pair, such that each middle internal vertex is private to its path. -/
structure Packed {V : Type*} (G : SimpleGraph V) (j : ℕ) (p q : V) (Q : Finset (Seq V (j+2))) : Prop where
  valid : ∀ s ∈ Q, MapPath G (j+2) s
  head : ∀ s ∈ Q, s 0 = p
  tail : ∀ s ∈ Q, s (Fin.last (j+2)) = q
  roles : ∀ s ∈ Q, ∀ t ∈ Q, ∀ i k, s i = t k → i = k
  pair : ∀ s ∈ Q, ∀ t ∈ Q, s 1 = t 1 → s ⟨j+1, by omega⟩ = t ⟨j+1, by omega⟩ → s = t
  privateMid : ∀ s ∈ Q, ∀ t ∈ Q, ∀ i : Fin (j+2+1), 2 ≤ i.val → i.val ≤ j → s i = t i → s = t

end Erdos571.ApexPaths
