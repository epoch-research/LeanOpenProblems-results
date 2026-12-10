import Mathlib

/-! # Ordinary terminal-packet interface

`a,c` are free labels in either order; `b` is the anchor. `read` changes real
Cartesian coordinates (or other names) into the ordinary complex coordinate.
It need not be injective. The dictionary bound is on the actual input addresses.
-/
namespace Erdos104.F96OrdinaryLeaf
open Finset
noncomputable section
open Classical in
attribute [local instance] propDecidable

/-- A fixed cache at each scale and dictionary, on the actual retained marks. -/
def PacketTest {E : Type*} (es : Finset E) (a b c : E → ℂ) (L d T k₀ : ℕ) : Prop :=
  ∀ {A : Type} (read : A → ℂ) (anchor : E → A) (init : Finset A),
    (∀ e ∈ es, read (anchor e) = b e ∧ anchor e ∈ init) →
    ∀ k ≥ k₀, ∀ X : A → Finset A, (∀ i ∈ init, (X i).card ≤ L*k) →
    ∃ hit : Finset E, hit ⊆ es ∧ hit.card ≤ T*init.card*(L*k)^d ∧
      ∀ S ⊆ es, ∀ W : Finset A, W.card ≤ L*k → (S.image a).card ≤ L*k → (S.image c).card ≤ L*k →
        (∀ e ∈ S, anchor e ∈ W) → k^2 ≤ L*S.card → (∀ e ∈ S, W ⊆ X (anchor e)) → (S ∩ hit).Nonempty

/-- Absolute arity `d`, global sparse coefficient `T` and local width threshold `k₀`
are all chosen before the sites and their redraws. Only the actual dense subfamily
`H` depends on the ordinary drawing. On all its local packets the cache works. -/
def LeafGate : Prop := ∃ d : ℕ, ∀ j : ℕ, ∃ N T : ℕ, ∃ k₀ : ℕ → ℕ,
  ∀ {E : Type} (es : Finset E) (a b c q : E → ℂ) (n : ℕ), N ≤ n →
    (es.image a).card ≤ n → (es.image b).card ≤ n → (es.image c).card ≤ n →
    Set.InjOn q es → (∀ e ∈ es, (a e ≠ b e ∧ a e ≠ c e ∧ b e ≠ c e) ∧
      dist (q e) (a e)=1 ∧ dist (q e) (b e)=1 ∧ dist (q e) (c e)=1) → n^2 ≤ j*es.card →
    ∃ H ⊆ es, n^2 ≤ 4*j*H.card ∧ ∀ L, PacketTest H a b c L d T (k₀ L)

/-- The anchor and both the source and target packet widths are unchanged. -/
theorem PacketTest.swapFree {E : Type*} {es : Finset E} {a b c : E → ℂ} {L d T k₀ : ℕ}
    (h : PacketTest es a b c L d T k₀) : PacketTest es c b a L d T k₀ := by
  intro A read anchor init hinit k hk X hX
  obtain ⟨hit,sub,lim,meet⟩ := h read anchor init hinit k hk X hX
  exact ⟨hit,sub,lim,fun S hS W hW hc ha => meet S hS W hW ha hc⟩

end
end Erdos104.F96OrdinaryLeaf
