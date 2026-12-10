import Submission.Interfaces

/-! Indexed interface for the paired links at the low ports. Empty batch slots are allowed. -/
namespace EG.Ct
open Finset
open scoped Classical
noncomputable section

structure Batching {A O : Type} [Fintype A] [Fintype O] (E : Finset (A × O)) (b : ℕ)
    (M : ℝ) where
  n : Fin (3*b) → ℕ
  cap : ∀ k, (n k : ℝ) ≤ 2 + M / b
  tip : ∀ k, Fin (n k) → Bool → A
  mid : ∀ k, Fin (n k) → O
  tip_inj : ∀ k, Function.Injective (fun it : Fin (n k) × Bool => tip k it.1 it.2)
  mid_inj : ∀ k, Function.Injective (mid k)
  rem : Finset (A × O)
  rem_inj : (rem : Set (A × O)).InjOn Prod.snd
  rem_sub : rem ⊆ E
  link_inj : Function.Injective (fun w : (Σ k, Fin (n k)) × Bool =>
    (tip w.1.1 w.1.2 w.2, mid w.1.1 w.1.2))
  link_iff : ∀ e, e ∈ E \ rem ↔ ∃ k i t, (tip k i t, mid k i) = e

namespace Batching
variable {A O : Type} [Fintype A] [Fintype O] {E : Finset (A × O)} {b : ℕ} {M : ℝ}

theorem spec (T : Batching E b M) (e : A × O) :
    (e ∈ E ∧ e ∉ T.rem) ↔ ∃ k i t, (T.tip k i t,T.mid k i) = e := by
  simpa only [mem_sdiff] using T.link_iff e
end Batching
end
end EG.Ct
