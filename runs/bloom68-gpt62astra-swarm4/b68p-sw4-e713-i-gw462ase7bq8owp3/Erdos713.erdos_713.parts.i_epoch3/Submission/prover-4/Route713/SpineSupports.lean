import Submission.Route713.Basic
import Submission.Route713.Spine

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Plug the concrete injective lens deployment into the generic W interface. -/

namespace Route713

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Each active center has two packed options with distinct *partner labels*.
Only their containment in `ref x` matters, not how the options are selected
outside the active centers, and not the intersection of their sheets. -/
theorem supports_actualLens {U : Finset V} {ref : V → Finset V} {f g : V → V}
    (hdist : ∀ x ∈ U, f x ≠ g x)
    (hsp : ∀ x ∈ U, (∃ p : Spine G x (f x) 9, p.sheet ⊆ ref x) ∧
      (∃ q : Spine G x (g x) 9, q.sheet ⊆ ref x)) :
    Supports G U ref (ActualLens G) := by
  intro h w x y hhw hx hhy hwy hxy
  obtain ⟨hxU, hhx, hwx, hh, hw⟩ := (mem_commonClean G).mp hx
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := hsp x hxU
  exact lens_of_pair_subset p q (hdist x hxU) hp hq hhw hhx hwx hhy hwy hxy hh hw

/-- Immediately after pair selection, the reference set is just the union of
those two option sets. The sets may be padded, and no physical data are needed
for nonoptions or for centers outside `U`. -/
theorem supports_actualLens_of_options {U : Finset V} {O : V → Finset V} {B : V → V → Finset V}
    {f g : V → V} (hsel : ∀ x ∈ U, f x ∈ O x ∧ g x ∈ O x ∧ f x ≠ g x)
    (hsp : ∀ x ∈ U, ∀ o ∈ O x, ∃ p : Spine G x o 9, p.sheet ⊆ B x o) :
    Supports G U (fun x => B x (f x) ∪ B x (g x)) (ActualLens G) := by
  refine supports_actualLens G (f := f) (g := g) (fun x hx => (hsel x hx).2.2) ?_
  intro x hx
  obtain ⟨hf, hg, -⟩ := hsel x hx
  obtain ⟨p, hp⟩ := hsp x hx _ hf
  obtain ⟨q, hq⟩ := hsp x hx _ hg
  exact ⟨⟨p, hp.trans subset_union_left⟩, ⟨q, hq.trans subset_union_right⟩⟩

end Route713
