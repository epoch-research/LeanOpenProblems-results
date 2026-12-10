import Submission.E713.PRVPrefixes
import Submission.E713.PRVOverlap

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A closed almost-total Steiner table on thin prism-free hosts satisfies
triple-word reversal on almost all four-tuples. -/
open Filter
namespace Erdos713Partial.Prism
attribute [local irreducible] PRV.product

/-- Test a 63-letter product on the two rails of the split prism, then cancel
a common 61-letter prefix by matching nearby translations. -/
theorem reverses_of_covered (hs : Hosts) (h : Covered hs) (ht : Thin hs) : Reverses h := by
  obtain ⟨ε,hn,he,σ,hσ⟩ := PRV.prefix_matches h (PRV.long_law h ht)
  have hne : ∀ᶠ i in atTop, Nonempty (PRV.Word 61 (PRV.V hs i)) := by
    filter_upwards [hs.grows.eventually_gt_atTop 0] with i hi
    exact ⟨fun _ ↦ ⟨0,hi⟩⟩
  exact PRV.reverse_of_matches h hne
    (fun i (w : PRV.Word 61 (PRV.V hs i)) ↦ PRV.product (h.t i) w) hn he σ hσ

end Erdos713Partial.Prism
