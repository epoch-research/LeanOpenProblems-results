import Submission.Proof.PacketCurveFingerprint

/-! # The selected roots cannot use the sibling of the predicted copy
In particular a repeated *plane* pin is impossible, even if repeated pins
were allowed in the packet. Only the selected centers must be distinct. -/
namespace Audit104.PacketCurve
noncomputable section
open ChordDivisor PacketPlane IntermediateField RectangleIncidence Set
open scoped ComplexConjugate
variable {k : Subfield ℂ} [IsAlgClosed k] {P Q Z : IntermediateField k ℂ}

private theorem chord_twins {a c u v : ℂ} (ne : a≠c) (au : ‖a-u‖=1) (cu : ‖c-u‖=1)
    (av : ‖a-v‖=1) (cv : ‖c-v‖=1) : v=u ∨ u+v=a+c := by
  have h := PairRoots.mem_choices.mp (PairRoots.mem_choices_of_unit ne au cu)
  have g := PairRoots.mem_choices.mp (PairRoots.mem_choices_of_unit ne av cv)
  rcases h with rfl|rfl <;> rcases g with rfl|rfl
  · exact .inl rfl
  · exact .inr (PairRoots.center_add_swap ..)
  · exact .inr ((add_comm ..).trans (PairRoots.center_add_swap ..))
  · exact .inl rfl

variable (D : PacketPlane.Array P Q Z)

/-- For a plane position, two centers of its chord with `c` cannot *both*
lie on the single spoke clock. This uses the rank on the original lifts. -/
private theorem single_sheet (stab : ∀ z∈k, conj z∈k) (nc : D.c.Nonconstant) (curve : ¬D.c.Plane)
    {i j} (ai : (D.a i).Plane) (aj : (D.a j).Plane) {v : ℂ} (unit : ‖(D.a i).pt-v‖=1) (cu : ‖D.c.pt-v‖=1)
    (vm : v∈acl k (insert (D.h j) (iso D.c.pt))) : v=D.h i := by
  let F := acl k (insert (D.h j) (iso D.c.pt))
  have hi : D.h i∈F := spoke_span D stab nc curve aj (mem_iUnion.mpr ⟨i,mem_insert ..⟩)
  apply (chord_twins (D.proper.ac i) (D.proper.au i) (D.proper.cu i) unit cu).resolve_right
  intro e; apply pin_outside_span D stab ai j hi
  have h := F.add_mem hi vm; rw [e] at h; exact (add_sub_cancel_right (D.a i).pt D.c.pt) ▸ F.sub_mem h (subset_acl _ (.inr (mem_insert ..)))

theorem no_plane_repeat (stab : ∀ z∈k, conj z∈k) (nc : D.c.Nonconstant) (curve : ¬D.c.Plane)
    {i j} (ai : (D.a i).Plane) (aj : (D.a j).Plane) (eq : (D.a j).pt=(D.a i).pt) : j=i :=
  D.proper.sites (single_sheet D stab nc curve ai aj (eq ▸ D.proper.au j) (D.proper.cu j) (subset_acl _ (mem_insert ..)))

/-- When the endpoint copy is the reflection in the decorating line, the
*selected* site and the opposite endpoint are reflected as well. -/
theorem mirror_companions [IsAlgClosed Q] (stab : ∀ z∈k, conj z∈k) (nc : D.c.Nonconstant) (curve : ¬D.c.Plane)
    {i j} (ai : (D.a i).Plane) (aj : (D.a j).Plane) (A : Axis k D.c.pt) (eq : (D.a j).pt=A.mirror (D.a i).pt) :
    D.h j=A.mirror (D.h i) ∧ (D.b j).pt=A.mirror (D.b i).pt := by
  let F := acl k (insert (D.h j) (iso D.c.pt))
  have hm := A.unit_slope stab nc
  have back {x v : ℂ} (e : x=A.mirror v) : A.mirror x=v := e ▸ A.involution hm v
  have flipmem (H : IntermediateField k ℂ) {v : ℂ} (bar : conj v∈H) : A.mirror v∈H :=
    H.div_mem (H.sub_mem bar (H.algebraMap_mem A.n)) (H.algebraMap_mem A.m)
  have Hj : Holds F.toSubfield (D.h j) := dual_closed (u := D.c.pt) ⟨subset_acl _ (.inr (mem_insert ..)),subset_acl _ (.inr (.inr rfl))⟩
    (subset_acl _ (mem_insert ..)) ((norm_sub_rev ..).trans (D.proper.cu j))
  have hi := single_sheet D stab nc curve ai aj (v := A.mirror (D.h j))
    ((back eq) ▸ (A.isometry hm (D.a j).pt (D.h j)).trans (D.proper.au j))
    (by simpa only [A.fixed] using (A.isometry hm D.c.pt (D.h j)).trans (D.proper.cu j)) (flipmem F Hj.2)
  refine ⟨(A.involution hm (D.h j)).symm.trans (congrArg A.mirror hi),?_⟩
  suffices e : A.mirror (D.b j).pt=(D.b i).pt from (A.involution hm (D.b j).pt).symm.trans (congrArg A.mirror e)
  by_contra ne
  have bm := flipmem Q (D.b j).holds.2
  have bu : ‖A.mirror (D.b j).pt-D.h i‖=1 := hi ▸ (A.isometry hm (D.b j).pt (D.h j)).trans (D.proper.bu j)
  have bM := dual_closed (D.b i).holds (z := D.h i)
    (closed_chord Q.toSubfield (D.b i).holds
      ⟨bm,by change conj ((conj (D.b j).pt-(A.n:ℂ))/(A.m:ℂ)) ∈ Q
             rw [map_div₀,map_sub,RCLike.conj_conj]; exact Q.div_mem (Q.sub_mem (D.b j).p.2 (Q.algebraMap_mem (⟨_,stab _ A.n.2⟩:k))) (Q.algebraMap_mem (⟨_,stab _ A.m.2⟩:k))⟩ (fun e ↦ ne e.symm) (D.proper.bu i) bu).1 ((norm_sub_rev ..).trans (D.proper.bu i))
  let K := Q⟮(D.a i).pt⟯
  have inc {z : ℂ} (hz : z∈Q) : z∈K := K.algebraMap_mem (⟨_,hz⟩:Q)
  have dual := (dual_closed (K := K.toSubfield) ⟨inc bM.1,inc bM.2⟩ (mem_adjoin_simple_self Q _) (D.proper.au i)).2
  have ind := PairFree.indep Q P D.xy.symm (plane_indep stab _ ai)
  have e : P.val ∘ ![(D.a i).p,(D.a i).q] = ![(D.a i).pt,((D.a i).q:ℂ)] := funext fun l ↦ by fin_cases l <;> rfl
  have qmem : ((D.a i).q:ℂ)∈K := by rw [(D.a i).dual]; exact dual
  exact second_free (e ▸ ind) (isAlgebraic_algebraMap (⟨_,qmem⟩ : K))

end
end Audit104.PacketCurve
