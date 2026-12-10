import Submission.Scene184
import Submission.SmoothAccount184

/-! Uniform existence of a smooth set of exceptions and special right hubs. -/
namespace EG184

universe u

/-- Deterministic smoothing with a scale threshold independent of the vertex type. -/
theorem smooth_exists : ∃ t₀ : ℕ, ∀ {V : Type u} [Fintype V] {t : ℕ}, t₀ ≤ t →
    ∀ J : Scene V t, Nonempty (Smooth J) := by
  refine ⟨10000, ?_⟩
  intro V _ t ht J
  obtain ⟨Z, H, n, A, calm⟩ := Smoothing.calm_account J ht
  have ht₂ : 2 ≤ t := by omega
  exact ⟨{
    Z := Z
    H := H
    zsub := A.zsub
    hsub := A.hsub
    small := A.small ht₂
    count := A.key_count ht₂
    left := fun k hk v => calm k hk .left trivial v
    middle := fun k hk v => calm k hk .middle trivial v
    last := fun k hk ho v => calm k hk .last ho v }⟩

end EG184
