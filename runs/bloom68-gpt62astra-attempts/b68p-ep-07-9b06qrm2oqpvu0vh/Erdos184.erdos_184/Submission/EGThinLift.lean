import Submission.EGThinBlocks
import Submission.EGThinMatch
import Submission.EGPort

/-! # Lifting a port circuit on matched edges to an actual packing certificate -/
namespace EG.Thin
open Finset Function
variable {V : Type*} [DecidableEq V]

/-- A mixed cycle removes a matching `X` of base edges and a set `Y` of real
spokes. At every vertex of the base shore the spent spoke degree is at most
the spent base degree. The last clause identifies all charged base edges. -/
theorem lift_matching {P : Finset (V×V)} {F J : Edges V} {S B : Finset V}
    (hP : Matching P F) (hF : On F S) (hd : Disjoint S B) {sgn : V × V → Bool}
    (c : EG.PortCycle P B (fun p e ↦ nbr J B (endpoint p e)) sgn) (hne : c.paths ≠ []) :
    ∃ X ⊆ F, ∃ Y ⊆ J, Pack (X∪Y) 1 ∧ (∀ v ∈ S, (nbr Y B v).card ≤ (nbr X S v).card) ∧
      ∀ p ∈ c.paths, s(p.1,p.2) ∈ X := by
  classical
  let n := c.paths.length
  let p := fun i : Fin n ↦ c.paths.get i
  let h := fun i : Fin n ↦ c.hubs[i.val]'(c.length_eq ▸ i.isLt)
  let x := fun i ↦ endpoint (p i) (sgn (p i))
  let y := fun i ↦ endpoint (p i) (!(sgn (p i)))
  let a := finRotate n
  have hpi (i : Fin n) := c.paths_mem (p i) (List.get_mem ..)
  have hsx (i : Fin n) : x i ∈ S := marks_sub hP hF (end_mem (hpi i) _)
  have hsy (i : Fin n) : y i ∈ S := marks_sub hP hF (end_mem (hpi i) _)
  have hhm (i : Fin n) : h i ∈ B := c.hubs_mem _ (List.getElem_mem ..)
  have heq (i : Fin n) : s(x i,y i) = s((p i).1,(p i).2) := by
    by_cases hh : sgn (p i) <;> simp [x,y,hh,endpoint,Sym2.eq_swap]
  have hj (i : Fin n) : s(y i,h i) ∈ J ∧ s(x (a i),h i) ∈ J := by
    have hj := c.join_at i.val i.isLt
    simpa only [a, x, y, h, p, List.get_eq_getElem, rot_val, mem_nbr] using And.intro (mem_nbr.mp hj.1).2 (mem_nbr.mp hj.2).2
  let f := fun i : Fin n ↦ ![x i,y i,h i]
  have eq (i j : Fin n) (e d : Bool) (hh : endpoint (p i) e = endpoint (p j) d) : i=j ∧ e=d := by
    obtain ⟨hp,he⟩ := hP.2 _ (hpi i) _ (hpi j) e d hh
    exact ⟨c.paths_nodup.get_inj_iff.mp hp,he⟩
  have xinj {i j : Fin n} (he : x i = x j) : i=j := (eq _ _ _ _ he).1
  have yinj {i j : Fin n} (he : y i = y j) : i=j := (eq _ _ _ _ he).1
  have hinj {i j : Fin n} (he : h i = h j) : i=j := Fin.ext (c.hubs_nodup.getElem_inj_iff.mp he)
  have ne (i j : Fin n) : x i ≠ y j := by
    intro he; obtain ⟨rfl,hh⟩ := eq _ _ _ _ he; cases ho : sgn (p i) <;> simp [ho] at hh
  have xh (i j : Fin n) : x i ≠ h j := fun he ↦ disjoint_left.mp hd (hsx i) (he ▸ hhm j)
  have yh (i j : Fin n) : y i ≠ h j := fun he ↦ disjoint_left.mp hd (hsy i) (he ▸ hhm j)
  have inj (i j : Fin n) (r s : Fin 3) : f i r = f j s → i=j ∧ r=s := by
    fin_cases r <;> fin_cases s <;> simp [f] <;> grind
  let X := univ.image fun i ↦ s(x i,y i)
  let Y := (univ.image fun i ↦ s(y i,h i)) ∪ (univ.image fun i ↦ s(h i,x (a i)))
  have hp : Pack (X∪Y) 1 := by simpa [X,Y,f,a] using triple_pack (List.length_pos_iff.mpr hne) f inj
  have hxsub : X ⊆ F := by intro e he; obtain ⟨i,_,rfl⟩ := mem_image.mp he; rw [heq]; exact hP.1 _ (hpi i)
  have hysub : Y ⊆ J := by
    intro e he; rcases mem_union.mp he with he|he <;> obtain ⟨i,_,rfl⟩ := mem_image.mp he
    · exact (hj i).1
    · rw [Sym2.eq_swap]; exact (hj i).2
  refine ⟨X,hxsub,Y,hysub,hp,?_,?_⟩
  · intro v hv
    have classif (w : V) (hw : w ∈ nbr Y B v) :
        (∃ i, v=y i ∧ w=h i) ∨ (∃ i, v=x (a i) ∧ w=h i) := by
      have hvs : ∀ i, v ≠ h i := fun i he ↦ disjoint_left.mp hd hv (he ▸ hhm i)
      rcases mem_union.mp (mem_nbr.mp hw).2 with z|z <;> obtain ⟨i,_,he⟩ := mem_image.mp z <;>
        rcases Sym2.eq_iff.mp he with he|he <;> grind
    have alone : (nbr Y B v).card ≤ 1 := card_le_one.mpr (by
      intro u hu w hw; rcases classif _ hu with ⟨i,hvi,hui⟩|⟨i,hvi,hui⟩ <;>
        rcases classif _ hw with ⟨j,hvj,hwj⟩|⟨j,hvj,hwj⟩
      · exact hui.trans ((congrArg h (yinj (hvi.symm.trans hvj))).trans hwj.symm)
      · exact (ne _ _ (hvj.symm.trans hvi)).elim
      · exact (ne _ _ (hvi.symm.trans hvj)).elim
      · exact hui.trans ((congrArg h (a.injective (xinj (hvi.symm.trans hvj)))).trans hwj.symm))
    by_cases hh : (nbr Y B v).Nonempty
    · obtain ⟨w,hw⟩ := hh
      apply alone.trans (card_pos.mpr ?_)
      rcases classif _ hw with ⟨i,rfl,_⟩|⟨i,rfl,_⟩
      · exact ⟨x i,mem_nbr.mpr ⟨hsx i,Sym2.eq_swap ▸ mem_image_of_mem _ (mem_univ i)⟩⟩
      · exact ⟨y (a i),mem_nbr.mpr ⟨hsy _,mem_image_of_mem _ (mem_univ (a i))⟩⟩
    · simp [not_nonempty_iff_eq_empty.mp hh]
  · intro q hq; obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hq
    have hf := heq ⟨i,hi⟩; change s(x ⟨i,hi⟩,y ⟨i,hi⟩) = s(c.paths[i].1,c.paths[i].2) at hf
    rw [he] at hf; rw [←hf]; exact mem_image_of_mem _ (mem_univ (⟨i,hi⟩ : Fin n))

end EG.Thin
