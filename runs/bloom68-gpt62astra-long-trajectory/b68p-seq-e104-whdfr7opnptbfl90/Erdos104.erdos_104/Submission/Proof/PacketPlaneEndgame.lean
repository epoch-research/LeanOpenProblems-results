import Submission.Proof.PacketPlaneArray
import Submission.Proof.PacketPlaneIsometry
import Submission.Proof.PacketPlaneSites

/-! # Five nonsplit positions and two physical branches
Pull each *selected* site back by its common endpoint isometry. At least
three pullbacks are the same center of the distinguished physical chord.
No sign or orientation for the other selected sites is prescribed. -/
namespace Audit104.PacketPlane
noncomputable section
open IntermediateField ChordDivisor Finset
open scoped ComplexConjugate Classical

private theorem pull_site (rev : Bool) (m n a b h : ℂ) (hm : ‖m‖=1)
    (au : ‖m*orient rev a+n-h‖=1) (bu : ‖m*orient rev b+n-h‖=1) :
    ∃ z, ‖a-z‖=1 ∧ ‖b-z‖=1 ∧ h=m*orient rev z+n := by
  have mn : m≠0 := fun e ↦ by simp [e] at hm
  let t := (h-n)/m
  have eq : h=m*t+n := by dsimp [t]; field_simp; ring
  have unit {x : ℂ} (u : ‖m*orient rev x+n-h‖=1) : ‖orient rev x-t‖=1 := by
    rwa [eq,show m*orient rev x+n-(m*t+n)=m*(orient rev x-t) by ring, norm_mul,hm,one_mul] at u
  have oa := unit au; have ob := unit bu
  cases rev with
  | false => exact ⟨t,oa,ob,eq⟩
  | true =>
    refine ⟨conj t,?_,?_,?_⟩
    · simpa only [orient,if_true,map_sub,RCLike.conj_conj,Complex.norm_conj] using ((Complex.norm_conj _).trans oa)
    · simpa only [orient,if_true,map_sub,RCLike.conj_conj,Complex.norm_conj] using ((Complex.norm_conj _).trans ob)
    · simpa only [orient,if_true,RCLike.conj_conj] using eq

theorem Pin.nonconstant_of_plane {k : Subfield ℂ} {P : IntermediateField k ℂ} (a : Pin P)
    (stab : ∀ z∈k, conj z∈k) (ap : a.Plane) : a.Nonconstant := by
  intro ha; apply ap ∘ unary_val.mp; rw [a.dual]; exact (curveField k a.pt).algebraMap_mem (⟨_,stab _ ha⟩ : k)

namespace Array
variable {k : Subfield ℂ} [IsAlgClosed k] {P Q Z : IntermediateField k ℂ} (D : Array P Q Z)
variable [IsAlgClosed P] [IsAlgClosed Q]

omit [IsAlgClosed k] in
theorem moving_of_nonsplit (stab : ∀ z∈k, conj z∈k) {i : Fin 7} (ns : D.h i∉D.K) :
    (D.a i).Nonconstant ∧ (D.b i).Nonconstant := by
  have inside (F : IntermediateField k ℂ) {z : ℂ} (hz : z∈k) : Holds F.toSubfield z :=
    ⟨F.algebraMap_mem (⟨_,hz⟩ : k),F.algebraMap_mem (⟨_,stab _ hz⟩ : k)⟩
  exact ⟨fun h ↦ ns ((le_sup_right : Q ≤ P⊔Q) (closed_chord Q.toSubfield (inside Q h) (D.b i).holds
    (D.proper.ab i) (D.proper.au i) (D.proper.bu i)).1),fun h ↦ ns ((le_sup_left : P ≤ P⊔Q)
    (closed_chord P.toSubfield (D.a i).holds (inside P h) (D.proper.ab i) (D.proper.au i) (D.proper.bu i)).1)⟩

/-- A plane–plane position forces an actual constant spoke displacement,
without a rank hypothesis on the decoration. -/
theorem plane_plane (stab : ∀ z∈k, conj z∈k) (ii : Complex.I∈k)
    {i : Fin 7} (ap : (D.a i).Plane) (bp : (D.b i).Plane) : ∃ j, D.h j-D.c.pt∈k := by
  have na := (D.a i).nonconstant_of_plane stab ap; have nb := (D.b i).nonconstant_of_plane stab bp
  have ni : D.h i∉D.K := fun h ↦ plane_nonsquare D.xy ((D.a i).trans na) ((D.b i).trans nb)
    (Or.inl ap) ((D.split_iff ii i).mpr h)
  rcases D.budget ii with all|⟨five,rat⟩; exact (ni (all.2 i).1).elim
  let H := univ.filter (fun j ↦ D.h j∉D.K)
  have ns (j : H) : D.h j∉D.K := (mem_filter.mp j.2).2
  choose rev m n hm left right using fun j : H ↦ common_isometry D.xy stab (D.a i) (D.b i) (D.a j) (D.b j) ap bp
    na nb (D.moving_of_nonsplit stab (ns j)).1 (D.moving_of_nonsplit stab (ns j)).2 (D.proper.ab i) (D.proper.ab j) (D.ratio_square (rat i j ni (ns j)))
  choose z az bz form using fun j : H ↦ pull_site (rev j) (m j) (n j) (D.a i).pt (D.b i).pt (D.h j) (hm j)
    (left j ▸ D.proper.au j) (right j ▸ D.proper.bu j)
  let u := PairRoots.center (D.a i).pt (D.b i).pt; let v := PairRoots.center (D.b i).pt (D.a i).pt
  have choice (j : H) : z j=u ∨ z j=v := PairRoots.mem_choices.mp (PairRoots.mem_choices_of_unit (D.proper.ab i) (az j) (bz j))
  let S := (univ : Finset H).filter fun j ↦ z j=u
  let T := (univ : Finset H).filter fun j ↦ ¬z j=u
  have card := card_filter_add_card_filter_not (s := (univ : Finset H)) (fun j ↦ z j=u)
  change S.card+T.card=_ at card; rw [card_univ,Fintype.card_coe] at card; change 5 ≤ H.card at five
  have common : ∃ (s : Finset H) (o : ℂ), 3 ≤ s.card ∧ ∀ j∈s, z j=o := by
    by_cases big : 3 ≤ S.card
    · exact ⟨S,u,big,fun _ h ↦ (mem_filter.mp h).2⟩
    · exact ⟨T,v,by omega,fun j h ↦ (choice j).resolve_left (mem_filter.mp h).2⟩
  obtain ⟨s,o,hs,all⟩ := common
  let f := s.orderEmbOfCardLe hs
  have same (j) : z (f j)=o := all _ (s.orderEmbOfCardLe_mem hs j)
  have generic := center_plane D.xy stab ap bp na nb (same 0 ▸ az (f 0)) (same 0 ▸ bz (f 0))
  refine ⟨f 0,three_copies stab generic (fun j ↦ orient (rev (f j)) o) (fun j ↦ ?_) (m ∘ f) (n ∘ f)
    (fun j ↦ D.h (f j)) (fun j ↦ (same j) ▸ form (f j))
    (D.proper.sites.comp (Subtype.val_injective.comp f.injective)) (fun j ↦ (norm_sub_rev ..).trans (D.proper.cu (f j)))⟩
  cases rev (f j) <;> simp [orient]

end Array
end
end Audit104.PacketPlane
