import Submission.Proof.PacketPlanePhysical
import Submission.Proof.PacketPlaneCurve

/-! # Arrays of physical positions and their actual chord classes -/
namespace Audit104.PacketPlane
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
noncomputable section
open ChordDivisor IntermediateField RectangleIncidence Finset Set
open scoped ComplexConjugate Classical
variable {k : Subfield ℂ} {P Q Z : IntermediateField k ℂ}

/-- Symbolic interface: independent *pairs* of whole marginal fields. The
sites are extra entries of the packet, never on the input side of a pair test. -/
structure Array {k : Subfield ℂ} (P Q Z : IntermediateField k ℂ) where
  a : Fin 7 → Pin P
  b : Fin 7 → Pin Q
  c : Pin Z
  h : Fin 7 → ℂ
  proper : Proper (fun i ↦ (a i).pt) (fun i ↦ (b i).pt) c.pt h
  xy : PairFree P Q
  xc : PairFree P Z
  yc : PairFree Q Z

namespace Array
variable (D : Array P Q Z)

def swap : Array Q P Z where
  a := D.b
  b := D.a
  c := D.c
  h := D.h
  proper := ⟨D.proper.sites,fun i ↦ (D.proper.ab i).symm,D.proper.bc,D.proper.ac,D.proper.bu,D.proper.au,D.proper.cu⟩
  xy := IntermediateField.LinearDisjoint.symm D.xy
  xc := D.yc
  yc := D.xc

abbrev K (_D : Array P Q Z) := (P⊔Q).toSubfield
abbrev rt (i : Fin 7) := root (D.a i).pt (D.b i).pt (D.h i)
abbrev f (i : Fin 7) := chord (D.a i).p (D.a i).q (D.b i).p (D.b i).q

theorem pins (i) : Holds D.K (D.a i).pt ∧ Holds D.K (D.b i).pt :=
  ⟨⟨(le_sup_left : P ≤ P⊔Q) (D.a i).p.2,(le_sup_left : P ≤ P⊔Q) (D.a i).holds.2⟩,
   ⟨(le_sup_right : Q ≤ P⊔Q) (D.b i).p.2,(le_sup_right : Q ≤ P⊔Q) (D.b i).holds.2⟩⟩

theorem budget (ii : Complex.I∈k) : (Holds D.K D.c.pt ∧ ∀ i, Holds D.K (D.h i)) ∨
    (5 ≤ (univ.filter (fun i ↦ D.h i ∉ D.K)).card ∧ ∀ i j, D.h i∉D.K → D.h j∉D.K → D.rt i/D.rt j∈D.K) := seven_budget D.K ((P⊔Q).algebraMap_mem (⟨_,ii⟩ : k)) D.proper D.pins

theorem value_sq (i) : D.rt i ^2 = (D.f i:ℂ) := by
  change _ = disc _ ((D.a i).q:ℂ) _ ((D.b i).q:ℂ)
  rw [(D.a i).dual,(D.b i).dual]; exact root_sq (D.proper.ab i) (D.proper.au i) (D.proper.bu i)

theorem split_iff (ii : Complex.I∈k) (i) : IsSquare (D.f i) ↔ D.h i∈D.K := by
  have H := square_iff_selected ((P⊔Q).algebraMap_mem (⟨_,ii⟩ : k) : Complex.I ∈ D.K) (D.pins i).1 (D.pins i).2
    (D.proper.ab i) (D.proper.au i) (D.proper.bu i)
  have e : D.f i = disc (⟨_,(D.pins i).1.1⟩ : D.K) ⟨_,(D.pins i).1.2⟩ ⟨_,(D.pins i).2.1⟩ ⟨_,(D.pins i).2.2⟩ := by
    apply Subtype.ext; change disc _ ((D.a i).q:ℂ) _ ((D.b i).q:ℂ) = _
    rw [(D.a i).dual,(D.b i).dual]; rfl
  exact e ▸ H

theorem ratio_square {i j} (ratio : D.rt i / D.rt j∈D.K) : IsSquare (D.f i/D.f j) := by
  refine ⟨⟨_,ratio⟩,Subtype.ext ?_⟩
  change (D.f i:ℂ)/(D.f j:ℂ) = _
  rw [← D.value_sq,← D.value_sq,← div_pow,sq]; rfl

theorem curve_pair_free (cp : D.c.Plane) (tc : Transcendental k D.c.p) {i j : Fin 7} (ne : i≠j)
    (A : ¬(D.a i).Plane) (B : ¬(D.a j).Plane) : Transcendental k⟮(D.a i).p⟯ (D.a j).p := by
  by_contra n
  have sub := acl_le (k := k) (t := {(D.a i).pt}) (singleton_subset_iff.mpr (unary_val.mpr (mem_acl.mpr (not_not.mp n))))
  apply two_position D.a D.b D.c D.proper D.yc cp tc ne (D.a i).pt
  · exact ⟨(clock k (D.a i).pt).2,(D.a i).dual ▸ unary_val.mpr (not_not.mp A)⟩
  · exact ⟨sub (clock k (D.a j).pt).2,(D.a j).dual ▸ sub (unary_val.mpr (not_not.mp B))⟩

variable [IsAlgClosed k] [IsAlgClosed P] [IsAlgClosed Q]

/-- If a site splits over the full marginals, neither of its nonconstant
ends can be plane. -/
theorem curves_of_split (ii : Complex.I∈k) {i} (a : (D.a i).Nonconstant) (b : (D.b i).Nonconstant)
    (split : D.h i ∈ D.K) : ¬(D.a i).Plane ∧ ¬(D.b i).Plane := by
  have n := fun h ↦ plane_nonsquare D.xy ((D.a i).trans a) ((D.b i).trans b) h ((D.split_iff ii i).mpr split)
  exact ⟨fun h ↦ n (Or.inl h),fun h ↦ n (Or.inr h)⟩

omit [IsAlgClosed P] [IsAlgClosed Q] in
/-- For two curve ends, even though other marginal positions may have higher
dimension, the actual split class gives a shared unit graph over `k`. -/
theorem shared_of_split (stab : ∀ z∈k, conj z∈k) (ii : Complex.I∈k) {i} (a : (D.a i).Nonconstant) (b : (D.b i).Nonconstant)
    (A : ¬(D.a i).Plane) (B : ¬(D.b i).Plane) (split : D.h i ∈ D.K) : SharedUnit (D.a i).p (D.a i).q (D.b i).p (D.b i).q := by
  obtain ⟨V,hV⟩ := spare_empty ((D.a i).trans a)
  obtain ⟨W,hW⟩ := spare_empty ((D.b i).trans b)
  obtain ⟨S,_,_⟩ := slice hV hW D.xy
  apply S.shared_of_square (fun he ↦ (D.a i).trans_dual stab a ((isAlgebraic_algHom_iff P.val P.val.injective).mp he))
    (fun he ↦ (D.b i).trans_dual stab b ((isAlgebraic_algHom_iff Q.val Q.val.injective).mp he)) (not_not.mp A) (not_not.mp B)
  exact S.map_sq ((D.split_iff ii i).mpr split)

end Array
end
end Audit104.PacketPlane
