import Submission.Proof.PacketPlaneEndgame
import Submission.Proof.PacketPlaneSplit

/-! # Classification of a plane decoration or a matched pair of plane ends
The witnesses in the translate exit are positions of the given packet,
not one of the two theoretical roots chosen after the fact. -/
namespace Audit104.PacketPlane.Array
noncomputable section
open IntermediateField ChordDivisor RectangleIncidence
open scoped ComplexConjugate
variable {k : Subfield ℂ} [IsAlgClosed k] {P Q Z : IntermediateField k ℂ} (D : Array P Q Z)
variable [IsAlgClosed P] [IsAlgClosed Q]

/-- For a plane decoration even the constant-site exit of the all-split
argument is impossible: that site would put the decoration on a fixed circle. -/
theorem plane_decoration (stab : ∀ z∈k, conj z∈k) (ii : Complex.I∈k)
    (ap : ∀ j, (D.a j).Nonconstant) (bp : ∀ j, (D.b j).Nonconstant)
    (cp : D.c.Plane) : ∃ j, D.h j-D.c.pt∈k := by
  by_cases hit : ∃ i, (D.a i).Plane ∧ (D.b i).Plane
  · obtain ⟨i,a,b⟩ := hit; exact D.plane_plane stab ii a b
  have tc := D.c.trans (D.c.nonconstant_of_plane stab cp)
  have all := D.all_split_of_no_planes stab ii ap bp cp tc (fun i h ↦ hit ⟨i,h⟩)
  obtain ⟨j,h⟩ := D.fixed_of_split stab ii ap bp cp tc all
  let F := curveField k D.c.pt
  have pin : Holds F.toSubfield (D.h j) := ⟨F.algebraMap_mem (⟨_,h⟩ : k),F.algebraMap_mem (⟨_,stab _ h⟩ : k)⟩
  have H := dual_closed pin (clock k D.c.pt).2 (D.proper.cu j)
  exact (cp (unary_val.mp (D.c.dual ▸ H.2))).elim

/-- Unrestricted constant-pin exit; otherwise an explicit constant vector
translates the decoration to an actual site. `h` need only be injective:
no injectivity of either tuple is assumed. -/
theorem classify (stab : ∀ z∈k, conj z∈k) (ii : Complex.I∈k)
    (branch : D.c.Plane ∨ ∃ j, (D.a j).Plane ∧ (D.b j).Plane) :
    (∃ j, (D.a j).pt∈k ∨ (D.b j).pt∈k) ∨ ∃ j, ∃ w : k, D.h j=D.c.pt+w := by
  by_cases fixed : ∃ j, (D.a j).pt∈k ∨ (D.b j).pt∈k
  · exact .inl fixed
  have result : ∃ j, D.h j-D.c.pt∈k := by
    rcases branch with cp|⟨j,a,b⟩
    · exact D.plane_decoration stab ii (fun j h ↦ fixed ⟨j,.inl h⟩) (fun j h ↦ fixed ⟨j,.inr h⟩) cp
    · exact D.plane_plane stab ii a b
  obtain ⟨j,h⟩ := result; exact .inr ⟨j,⟨_,h⟩,by change D.h j=D.c.pt+(D.h j-D.c.pt); abel⟩

end
end Audit104.PacketPlane.Array
