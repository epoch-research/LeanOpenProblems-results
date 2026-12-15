import Submission.ULattice
import Submission.UDim
/-! # Transfer of quadric labels -/
noncomputable section
namespace Erdos1083
open Filter Module
variable {J I E : Type} [Fintype I]

lemma Label.basis {K : Type} [Field K] {B : LinearMap.BilinForm K (I → K)} {A : Plane I K}
    {s r : ℕ} (h : Label B A s) (hd : finrank K A = r) :
    ∃ u : Fin r → I → K, Submodule.span K (Set.range u) = A ∧ ∀ i, B (u i) (u i) = 0 := by
  obtain ⟨t,ht,e,hi⟩ := exists_linearIndependent K {x | x ∈ A ∧ B x x = 0}
  let := hi.finite
  let := Fintype.ofFinite t
  have hsp : Submodule.span K (Set.range (Subtype.val : t → I → K)) = A := by
    rw [Subtype.range_coe, e,h.span]
  have hr : Fintype.card t = r := by rw [← finrank_span_eq_card hi, hsp,hd]
  let f := (Fintype.equivFinOfCardEq hr).symm
  exact ⟨Subtype.val ∘ f,by rw [f.surjective.range_comp,hsp],fun i => (ht (f i).2).2⟩

lemma ul_label {V : Ultrafilter J} {B : LinearMap.BilinForm ℝ (I → ℝ)} {A : J → Plane I ℝ} {s : ℕ}
    (h : ∀ᶠ j in (V : Filter J), Label B (A j) s) : Label (sform V B) (ulPlane V A) s := by
  let r := finrank (Star V) (ulPlane V A)
  have hr := (ul_dim V A r).mp rfl
  constructor
  · rcases Ultrafilter.eventually_or.mp (h.mono fun j hj => hj.cases) with hn | hq
    · exact .inl ⟨(ul_iso ..).mpr (hn.mono fun _ ht => ht.1),
        (ul_dim ..).mpr (hn.mono fun _ ht => ht.2)⟩
    refine .inr ⟨?_,(ul_dim ..).mpr (hq.mono fun _ ht => ht.2)⟩
    rw [rad, ← ul_ann, ← ul_inf]
    have he := (ul_dim V (fun j => A j ⊓ ann B (A j)) _).mp rfl
    obtain ⟨j,⟨hj,_⟩,hj',e⟩ := (hq.and (hr.and he)).exists
    rw [← e]
    exact hj.trans_eq hj'
  · obtain ⟨u,hu⟩ := ((h.and hr).mono fun _ hj => hj.1.basis hj.2).choice
    have e := (ul_eq ..).mpr (hu.mono fun _ hj => hj.1)
    rw [ul_span] at e
    refine le_antisymm (Submodule.span_le.mpr fun _ hz => hz.1)
      (e.ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨i,rfl⟩
    refine ⟨e.le (Submodule.subset_span ⟨i,rfl⟩),?_⟩
    rw [sform_apply,star_zero]
    exact hu.mono fun _ hj => hj.2 i

lemma ul_rad (V : Ultrafilter J) (B : LinearMap.BilinForm ℝ (I → ℝ)) (A : J → Plane I ℝ) :
    ulPlane V (fun j => rad B (A j)) = rad (sform V B) (ulPlane V A) := by
  rw [rad,← ul_ann,← ul_inf]; rfl

end Erdos1083
