import Submission.CleanFiber
import Submission.RoutePacking

/-! # Extracting a common anchored shadow from a clean family of paths -/

namespace Erdos571.Clean6

open Finset

def loss (k C : ℕ) := 3^((k+3)+2) * (C + (k+3) * ((k+3)*(C*C)))

/-- A family of clean simple paths supplies a large common anchored collection, with
unique ordered endpoint pairs, disjoint interiors, and a consistent separation of all
left and right endpoints from each other and from all interiors. -/
theorem pack_clean {V : Type*} [Fintype V] [Nonempty V] {k C : ℕ} (hk : 1 ≤ k)
    {S : Finset (Tup V (k+2))} (hcap : Capped S k C) (hs : ∀p∈S, Function.Injective p) :
    ∃ a b : V, ∃ Q ⊆ fibers S a b, ∃ c : V → Fin 3,
      S.card ≤ Fintype.card V ^ 2 * loss k C * Q.card ∧
      (∀ p ∈ Q, c (Left p) = 0 ∧ c (Right p) = 1 ∧ ∀ v ∈ Mid p, c v = 2) ∧
      (Q : Set (Tup V (k+2))).InjOn (fun p => (Left p,Right p)) ∧
      (Q : Set (Tup V (k+2))).Pairwise (fun p q => Disjoint (Mid p) (Mid q)) := by
  classical
  obtain ⟨a,b,hab⟩ := exists_anchor S
  have hinj {p} (hp : p ∈ fibers S a b) := hs _ (mem_fibers.mp hp).1
  obtain ⟨Q,hQ,c,hcnt,hcol,hpair,hd⟩ := Packing.pack (fibers S a b) Left Right Mid
    (k+3) C ((k+3)*(C*C)) (fun p _ => card_Mid_le p)
    (fun _ hp => ⟨Left_ne_Right hk (hinj hp), Left_notMem_Mid (hinj hp), Right_notMem_Mid (hinj hp)⟩)
    (pair_fiber_le hk hcap a b) (mid_fiber_le hcap a b)
  exact ⟨a,b,Q,hQ,c,hab.trans (by simpa [loss, Nat.mul_assoc] using Nat.mul_le_mul_left (Fintype.card V ^ 2) hcnt),hcol,hpair,hd⟩

end Erdos571.Clean6
