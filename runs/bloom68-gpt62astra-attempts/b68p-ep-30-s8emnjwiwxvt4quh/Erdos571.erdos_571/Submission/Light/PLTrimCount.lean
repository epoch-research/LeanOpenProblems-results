import Submission.Light.PLTrimOdd
import Submission.Light.PLImageCount

/-! # Distinct off-leaf restrictions at one genuinely movable end -/
namespace PP.PL.Shape
open Finset
noncomputable section
open Classical
local instance trimCountFunDecEq {α β : Type} : DecidableEq (α→β) := fun _ _ => propDecidable _
variable {T : Page} {P : Pin T} (B : Shape P) {K : ℕ} {w : Host K} {S : Finset (Restr B.foot w)}

lemma erase_model {r} (hr : r∈B.I.rays) : B.dom.erase (B.shortPos r hr).val = B.I.model (fun p => if p=r then B.N r-1 else B.N p) := by
  let l (p : Ray) := if p=r then B.N r-1 else B.N p
  have small p (_ : p∈B.I.rays) : l p≤ B.N p := by by_cases e : p=r; subst p; simp [l]; simp [l,e]
  have hn := B.lengths hr
  have miss : (B.shortPos r hr).val∉B.I.model l := by
    intro h; have e := (B.I.mem_model_iff (fun p hp => (small p hp).trans (B.nLe p)) hr (by omega : 0< B.N r) (B.nLe r)).mp h
    simp [l] at e; omega
  ext x; refine ⟨?_,fun (hh : x∈B.I.model l) => mem_erase.mpr ⟨fun e => miss (e ▸ hh),B.I.model_mono small hh⟩⟩
  intro hx; obtain ⟨hne,hd⟩ := mem_erase.mp hx
  rcases B.I.inModel.mp hd with ha|⟨p,hp,i,hi,he,rfl⟩
  · exact B.I.model_base ha
  · apply B.I.model_ray B.pos hp; split_ifs with e
    · subst p; have hh : i≠B.N r := fun e => hne (congrArg _ e); omega
    · exact he

lemma offCount (H : Backed B.foot w S) {x} (hx : x∈B.odd.movable) : (S.image (off x)).card≤ w.n*(K*w.d)^(B.foot.f-1) := by
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  let r := B.rayOf a
  have hr : r∈B.I.rays := (B.ray_spec a).1
  let x := B.shortPos r hr
  let U := B.dom.erase x.val
  have conn : Linked U (Touch T) := by rw [show U=B.I.model _ from B.erase_model hr]; apply B.I.model_linked B.hk; intro p hp; split_ifs <;> have := B.nLe p <;> have := B.nLe r <;> omega
  have sub : U⊆B.foot.dom := erase_subset ..
  have ne : U.Nonempty := by
    have hv : Pos.direct B.I.a∈B.I.base.vertices := (has_direct ..).mpr (mem_Ico.mpr ⟨le_rfl,B.I.pos⟩)
    have ss := B.lengths hr; exact ⟨_,mem_erase.mpr ⟨fun (h : Pos.direct B.I.a=x.val) => B.I.offBase hr (by omega : 0< B.N r) (B.nLe r) (show x.val∈B.I.base.vertices by rwa [← h]),B.I.model_base hv⟩⟩
  have hbound := H.keyCount sub ne conn (off x) (by
    intro p _ q _ same; funext y; exact same y.val.val (mem_erase.mpr ⟨fun h => y.prop (Subtype.ext h),y.val.prop⟩))
  change (S.image (off x)).card≤ w.n*(K*w.d)^(B.dom.card-1-1)
  have sz : U.card=B.dom.card-1 := card_erase_of_mem (show x.val∈B.dom from x.prop)
  rwa [sz] at hbound

end
end PP.PL.Shape
