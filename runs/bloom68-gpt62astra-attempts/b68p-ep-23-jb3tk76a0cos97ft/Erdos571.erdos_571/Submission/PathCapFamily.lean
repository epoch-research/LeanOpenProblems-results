import Submission.PathCapPath
import Submission.PathCapPeel

/-! # Endpoint multiplicity, connected frames and the two fresh-choice interfaces -/
namespace E571.PathCap
open Finset SimpleGraph
noncomputable section
variable {n j A M : ℕ} {H : Host n}

/-- Fixed ordered ends, one *specified* internal position and its label. -/
def OnePin (F : Finset (Path H j)) (A : ℕ) : Prop :=
  ∀ p ∈ F, ∀ i, 0 < i → i < j → ∀ x : Fin n, #(fiber (fiber F Path.ends p.ends) (·.pt i) x) ≤ A

/-- The large fibre is measured in this family, not in some larger population. -/
def Heavy (F : Finset (Path H j)) (M : ℕ) : Prop := ∀ p ∈ F, M < #(fiber F Path.ends p.ends)

open scoped Classical in
/-- Take *all* admissible copies at every selected endpoint pair. -/
def heavyPart (adm : Finset (Path H j)) (M : ℕ) := adm.filter (fun p => M < #(fiber adm Path.ends p.ends))

lemma heavy_heavyPart (adm : Finset (Path H j)) (M : ℕ) : Heavy (heavyPart adm M) M := by
  classical
  intro p hp; obtain ⟨_,h⟩ := mem_filter.mp hp
  suffices e : fiber (heavyPart adm M) Path.ends p.ends = fiber adm Path.ends p.ends by rwa [e]
  ext q; simp only [mem_fiber,heavyPart,mem_filter]; exact ⟨fun hh => ⟨hh.1.1,hh.2⟩,
    fun hh => ⟨⟨hh.1,hh.2 ▸ h⟩,hh.2⟩⟩

lemma OnePin.mono {S F : Finset (Path H j)} (hf : OnePin F A) (sub : S ⊆ F) : OnePin S A := by
  intro p hp i hi hi' x; apply le_trans _ (hf p (sub hp) i hi hi' x)
  apply card_le_card; intro q h; simp only [mem_fiber] at h ⊢; exact ⟨⟨sub h.1.1,h.1.2⟩,h.2⟩

/-- Forget `a` left end positions and `b` right end positions. -/
def frame (a b : ℕ) (h : a+b ≤ j) : Path H j → Path H (j-a-b) := Path.window a (j-a-b) (by omega)

lemma frame_eq_iff {p q : Path H j} {a b : ℕ} (h : a+b ≤ j) : frame a b h p = frame a b h q ↔
    ∀ i, a ≤ i → i ≤ j-b → p.pt i = q.pt i := by
  unfold frame; rw [Path.window_eq_iff,show a+(j-a-b) = j-b by omega]

/-- Strict lower bounds on all four types of surviving fibres. For the
connected frames these are `r` for a single leaf and `2*r*D` for both. -/
structure Rich (S : Finset (Path H j)) (w r D : ℕ) : Prop where
  root : ∀ p ∈ S, w < #(fiber S Path.ends p.ends)
  leaves : ∀ p ∈ S, ∀ a b : ℕ, a ≤ 1 → b ≤ 1 → 0 < a+b → ∀ h : a+b ≤ j,
    (a+b)*r*D^(a+b-1) < #(fiber S (frame a b h) (frame a b h p))

/-- Simultaneously achievable properties in the very same surviving family.
Only *new* vertices need be fresh. In particular a frame may meet `X`. -/
structure Clean (S : Finset (Path H j)) (U : ℕ) : Prop where
  interior : ∀ p ∈ S, ∀ X : Finset (Fin n), #X ≤ U → ∃ q ∈ S, q.ends = p.ends ∧
    ∀ i, 0 < i → i < j → q.pt i ∉ X
  refill : ∀ p ∈ S, ∀ a b : ℕ, a ≤ 1 → b ≤ 1 → ∀ h : a+b ≤ j, ∀ X : Finset (Fin n), #X ≤ U →
    ∃ q ∈ S, frame a b h q = frame a b h p ∧ (a = 1 → q.pt 0 ∉ X) ∧ (b = 1 → q.pt j ∉ X)

end
end E571.PathCap
