import Submission.Local.Packing

/-! # Fractional retirement from the local construction claims

This module depends on the interfaces of the constructions, not on their
implementations. The two scale cutoffs can be chosen independently.
-/

noncomputable section
open SimpleGraph

namespace EG
universe u

open Classical in
/-- Uniform construction of port classes at every sufficiently large scale. -/
abbrev ClassesClaim : Prop :=
  ∃ M : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (A : Finset V) (m : ℕ),
    M ≤ m → m^1000000 ≤ Fintype.card V → Fintype.card V ≤ m^1000001 →
    (∀ a ∈ A, m^999990 ≤ G.degree a) → Nonempty (Classes G A m)

/-- Uniform construction of a deferred routing layout for the supplied classes. -/
abbrev LayoutClaim : Prop :=
  ∃ M : ℕ, ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {A : Finset V} {m : ℕ}
    (T : Classes G A m), M ≤ m → m^1000000 ≤ Fintype.card V →
    Fintype.card V ≤ m^1000001 → Nonempty (Layout T)

/-- The five local constructions imply fractional retirement with `C = 551`. -/
theorem local_from_claims (classes : ClassesClaim.{u}) (layout : LayoutClaim.{u})
    (cap : CapClaim.{u}) (twin : TwinClaim.{u}) (pay : PayClaim.{u}) :
    ∃ N C : ℕ, FR.{u} N C := by
  obtain ⟨M₁, makeClasses⟩ := classes
  obtain ⟨M₂, makeLayout⟩ := layout
  obtain ⟨N, hN⟩ := Local.exists_scale 1000000 (max 1024 (max M₁ M₂)) (by decide)
  refine ⟨N, 551, ?_⟩
  intro V _ G A hn hdense hdeg
  obtain ⟨m, hm, hlo, hhi⟩ := hN (Fintype.card V) hn
  rw [show 1000000 + 1 = 1000001 by decide] at hhi
  obtain ⟨hm₀, hM⟩ := max_le_iff.mp hm
  obtain ⟨hm₁, hm₂⟩ := max_le_iff.mp hM
  obtain ⟨T⟩ := makeClasses G A m hm₁ hlo hhi fun a ha ↦ Local.degree_bound hlo (hdeg a ha)
  obtain ⟨J⟩ := makeLayout T hm₂ hlo hhi
  exact Local.retire_at_scale cap twin pay J hm₀ hlo hhi hdense

end EG
