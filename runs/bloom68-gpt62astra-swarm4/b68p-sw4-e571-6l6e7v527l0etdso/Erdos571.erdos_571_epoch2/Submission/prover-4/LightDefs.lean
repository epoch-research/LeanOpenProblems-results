import Submission.RouteDefs
namespace Erdos571.Anchor
universe u
variable {V : Type u}
def cutSeq {m : ℕ} (p : Seq V m) (s l : ℕ) (hs : s + l ≤ m) : Seq V l := fun i => p ⟨s + i.val, by have := i.isLt; omega⟩
noncomputable def windows {m : ℕ} (P : Finset (Seq V m)) (s l : ℕ) (hs : s + l ≤ m) (x y : V) : Finset (Seq V l) := by classical exact (P.image (fun p => cutSeq p s l hs)).filter (fun q => q 0 = x ∧ q (Fin.last l) = y)
def LightWindows {m : ℕ} (P : Finset (Seq V m)) (k L : ℕ) : Prop := ∀ (s l : ℕ) (hs : s + l ≤ m), 0 < l → l ≤ k → ∀ (x y : V), (windows P s l hs x y).card ≤ L
structure LightBatch (G : SimpleGraph V) (k L : ℕ) (P : Finset (Seq V (k+2))) : Prop where
  walking : ∀ p ∈ P, Walking G p
  injective : ∀ p ∈ P, Function.Injective p
  light : LightWindows P k L
abbrev leftIx (k : ℕ) : Fin (k+2+1) := ⟨1, by omega⟩
abbrev rightIx (k : ℕ) : Fin (k+2+1) := ⟨k+1, by omega⟩
def RoleSeparated {n : ℕ} (P : Finset (Fin n → V)) : Prop := ∀ p ∈ P, ∀ q ∈ P, ∀ i j, p i = q j → i = j
structure PackedRoutes (G : SimpleGraph V) (k : ℕ) (z w : V) (P : Finset (Seq V (k+2))) : Prop where
  walking : ∀ p ∈ P, Walking G p
  ends : ∀ p ∈ P, p 0 = z ∧ p (Fin.last (k+2)) = w
  roles : RoleSeparated P
  inner : ∀ (i : Fin (k+2+1)), 2 ≤ i.val → i.val ≤ k → Set.InjOn (fun p : Seq V (k+2) => p i) P
  pair : Set.InjOn (fun p : Seq V (k+2) => (p (leftIx k),p (rightIx k))) P
end Erdos571.Anchor
