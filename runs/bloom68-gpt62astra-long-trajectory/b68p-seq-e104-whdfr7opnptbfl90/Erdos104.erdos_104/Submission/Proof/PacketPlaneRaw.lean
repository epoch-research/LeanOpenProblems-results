import Submission.Proof.PacketPlaneClassification
import Submission.Proof.PacketPlaneMarginals

/-! # Starting with the original (not necessarily closed) marginal fields
Closing the two fields of a tested pair inside the given ambient field
preserves their independence. Only marginal fields are enlarged, never the
original three pair-independence hypotheses. -/
namespace Audit104.PacketPlane
noncomputable section
open IntermediateField RectangleIncidence ChordDivisor Set
open scoped ComplexConjugate
section Closures
variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {P Q : IntermediateField k Ω}

abbrev saturated (P : IntermediateField k Ω) := acl k (P : Set Ω)

private theorem saturated_basis {ι : Type*} {v : ι → P} (hv : IsTranscendenceBasis k v) : saturated P = marginal k (P.val ∘ v) := by
  apply le_antisymm (acl_le ?_) (acl_le (range_subset_iff.mpr fun i ↦ subset_acl _ (v i).2))
  intro x hx
  have H := (map_mem_acl_iff P.val (range v) (⟨x,hx⟩ : P)).mpr (mem_acl.mpr (hv.isAlgebraic_field.isAlgebraic _))
  rwa [← range_comp] at H

theorem PairFree.saturated [IsAlgClosed k] [CharZero k] (ind : PairFree P Q) : PairFree (saturated P) (saturated Q) := by
  obtain ⟨ι,l,hl⟩ := exists_isTranscendenceBasis' k P
  obtain ⟨γ,r,hr⟩ := exists_isTranscendenceBasis' k Q
  rw [saturated_basis hl,saturated_basis hr]
  exact marginal_free (hl.1.sumElim_comp (PairFree.indep P Q ind hr.1))

end Closures
variable {k : Subfield ℂ} {P Q Z : IntermediateField k ℂ}

def Pin.enlarge (a : Pin P) : Pin (saturated P) := ⟨⟨a.pt,subset_acl _ a.p.2⟩,⟨a.q,subset_acl _ a.q.2⟩,a.dual⟩

theorem Pin.enlarge_plane (a : Pin P) : a.enlarge.Plane ↔ a.Plane := not_congr
  ((unary_val (s := a.enlarge.p) (r := a.enlarge.q)).symm.trans (unary_val (s := a.p) (r := a.q)))

variable [IsAlgClosed k]

theorem imag_mem : Complex.I∈k := by
  have h : IsAlgebraic k Complex.I := IsAlgebraic.of_pow (n := 2) (by decide) (by rw [Complex.I_sq]; simpa using isAlgebraic_algebraMap (A := ℂ) (-1:k))
  obtain ⟨z,e⟩ := mem_bot.mp (eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k ℂ) ▸ mem_algebraicClosure_iff.mpr h)
  exact (show (z:ℂ)=Complex.I from e) ▸ z.2

namespace Array
variable (D : Array P Q Z)

def enlarge : Array (saturated P) (saturated Q) (saturated Z) where
  a := fun i ↦ (D.a i).enlarge
  b := fun i ↦ (D.b i).enlarge
  c := D.c.enlarge
  h := D.h
  proper := D.proper
  xy := PairFree.saturated D.xy
  xc := PairFree.saturated D.xc
  yc := PairFree.saturated D.yc

/-- Direct formulation on the measured fields, without closedness assumptions
on `P`, `Q` or `Z`, or a separate `I∈k` premise. -/
theorem raw_classify (stab : ∀ z∈k, conj z∈k)
    (branch : D.c.Plane ∨ ∃ j, (D.a j).Plane ∧ (D.b j).Plane) :
    (∃ j, (D.a j).pt∈k ∨ (D.b j).pt∈k) ∨ ∃ j, ∃ w : k, D.h j=D.c.pt+w := by
  have : IsAlgClosed (saturated P) := (algebraicClosure.isAlgClosure (adjoin k (P : Set ℂ)) ℂ).isAlgClosed
  have : IsAlgClosed (saturated Q) := (algebraicClosure.isAlgClosure (adjoin k (Q : Set ℂ)) ℂ).isAlgClosed
  apply D.enlarge.classify stab imag_mem
  rcases branch with h|⟨j,l,r⟩; exact .inl (D.c.enlarge_plane.mpr h)
  exact .inr ⟨j,(D.a j).enlarge_plane.mpr l,(D.b j).enlarge_plane.mpr r⟩

theorem raw_plane_plane (stab : ∀ z∈k, conj z∈k) {j} (a : (D.a j).Plane) (b : (D.b j).Plane) :
    ∃ i, D.h i-D.c.pt∈k := by
  have : IsAlgClosed (saturated P) := (algebraicClosure.isAlgClosure (adjoin k (P : Set ℂ)) ℂ).isAlgClosed
  have : IsAlgClosed (saturated Q) := (algebraicClosure.isAlgClosure (adjoin k (Q : Set ℂ)) ℂ).isAlgClosed
  exact D.enlarge.plane_plane stab imag_mem ((D.a j).enlarge_plane.mpr a) ((D.b j).enlarge_plane.mpr b)

end Array
end
end Audit104.PacketPlane
