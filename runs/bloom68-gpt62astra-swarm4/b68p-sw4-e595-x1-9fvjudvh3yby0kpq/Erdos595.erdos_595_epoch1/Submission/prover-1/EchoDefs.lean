import Submission.MasterDefs

/-! # Abstract ordered echo data used by the history graph -/
namespace E595
open Set
abbrev Hist {X : Type} (lt : X → X → Prop) (x : X) := {A : Set X // ∀ t ∈ A, lt t x}

structure EchoComb (I : Type) [LinearOrder I] where
  X : Type
  lt : X → X → Prop
  tr : ∀ ⦃x y z : X⦄, lt x y → lt y z → lt x z
  irr : ∀ x : X, ¬lt x x
  d : X → X → I
  reflect : ∀ color : (Σ x, Hist lt x) → (Σ x, Hist lt x) → ℕ,
    ∃ (z : X) (e : I → X) (hz : ∀ i, lt (e i) z),
      (∀ i j, i < j → lt (e i) (e j)) ∧
      (∀ i, d (e i) z = i) ∧
      (∀ i j, i < j → d (e i) (e j) = i) ∧
      ∃ A : (i : I) → Set I → Hist lt (e i),
        (∀ i M k, k < i → (e k ∈ (A i M).val ↔ k ∈ M)) ∧
        (∀ k i, k < i → ∀ N M : Set I,
          color ⟨e k,A k N⟩ ⟨e i,A i M⟩ = color ⟨e k,A k N⟩
            ⟨z, ⟨e '' M, fun _ ⟨j,_,h⟩ => h ▸ hz j⟩⟩)

end E595
