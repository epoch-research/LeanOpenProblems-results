import Mathlib
/-! Paired circumcircles. -/
namespace Erdos104.TwinNames
open Finset
attribute [local instance low] Classical.propDecidable
def Port (J : ℕ) : Prop := ∀ (Q : Finset ℂ) (a b c r : Q → ℂ) (x : ℂ → ℂ)
    (T : Finset Q) (n K : ℕ), 0 < K → K ≤ n → (T.image a).card ≤ n → (T.image b).card ≤ n →
    (∀ q, x (c q) ≠ c q ∧ r q = a q+b q-q.val ∧ r q ≠ q.val ∧
      ((a q ≠ b q ∧ a q ≠ c q ∧ b q ≠ c q) ∧
        dist q.val (a q)=1 ∧ dist q.val (b q)=1 ∧ dist q.val (c q)=1) ∧
      ((a q ≠ b q ∧ a q ≠ x (c q) ∧ b q ≠ x (c q)) ∧
        dist (r q) (a q)=1 ∧ dist (r q) (b q)=1 ∧ dist (r q) (x (c q))=1)) →
    ∃ l s : ℂ → ℕ, (∀ u, ((T.image a).filter (fun z => l z=u)).card ≤ K) ∧
    (∀ u, ((T.image b).filter (fun z => s z=u)).card ≤ K) ∧
    ((T.image a).image l).card*K ≤ J*n ∧ ((T.image b).image s).card*K ≤ J*n ∧
    ∀ v, ((T.filter (fun e => c e=v)).image (fun e => (l (a e),s (b e)))).card*K ≤ J*n
end Erdos104.TwinNames
