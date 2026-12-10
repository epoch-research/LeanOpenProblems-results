import Submission.ReturnsPorts184

/-! Separation of a ribbon's main word from its return ports and internal
colors. Exceptional words have only active anchors and exceptional centers;
a position in a nonempty route always belongs to a regular ribbon. -/
namespace EG184.Returning
noncomputable section
set_option linter.style.openClassical false
open scoped Classical
open Finset
universe u
variable {V : Type u} {t : ℕ} {J : Scene V t} {B : Smooth J} {P : Painted J B}
  {F : Fans J B P} {D : Ready F} {R : Sketch D}

private theorem exceptional_word {p : Ribbon V} (h : RibbonOK F p) (he : p.flag = none) {x : V}
    (hx : x ∈ p.word) : x ∈ active J B.Z P.col ∨ x ∈ B.Z := by
  rcases List.mem_cons.mp hx with rfl | hx
  · exact Or.inl (h.activeAnc _ List.mem_cons_self)
  obtain ⟨a,ha,hx⟩ := List.mem_flatMap.mp hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact Or.inr ((h.exc he).1 _ ha)
  · exact Or.inl (h.activeAnc _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,ha,rfl⟩)))

theorem palette_clear {i : Idx D} {x : V} (hx : x ∈ palette P (rib D i).side \ B.Z) : x ∉ (rib D i).word := by
  have h := D.good _ (D.rs.get_mem i)
  obtain ⟨hy,hz⟩ := mem_sdiff.mp hx
  intro hw
  cases he : (rib D i).flag with
  | none => exact (exceptional_word h he hw).elim (mem_sdiff.mp (palette_passive _ hy)).2 hz
  | some g =>
    have side : (rib D i).side = g := by unfold Ribbon.side; rw [he]; rfl
    exact (h.reg g he _ hw).2.2 ((mem_filter.mp hy).2.trans (congrArg Ycol side))

theorem band_clear (j : Pos R) {x : V} (hx : LinkBand P (rib D j.1).side x) : x ∉ (rib D j.1).word := by
  have ok := D.good _ (D.rs.get_mem j.1)
  cases he : (rib D j.1).flag with
  | none =>
    have hz : (R.routes j.1).length = 0 := congrArg List.length (R.localOnly _ he)
    have := j.2.isLt; omega
  | some g =>
    have side : (rib D j.1).side = g := by unfold Ribbon.side; rw [he]; rfl
    intro hw
    obtain ⟨hz,hm,_⟩ := ok.reg g he _ hw
    exact hx.elim (fun h => hm (h.trans (congrArg Mcol side))) hz

theorem depart_clear (L : Links R) (j : Pos R) : depart L j ∉ (rib D j.1).word := by
  apply band_clear j; have f := link_facts L j
  unfold depart; split <;> first | exact f.band₃ | exact f.band₁

theorem arrive_clear (L : Links R) (j : Pos R) : arrive L j ∉ (rib D j.1).word := by
  apply band_clear j; have f := link_facts L j
  unfold arrive; split <;> first | exact f.band₁ | exact f.band₃

theorem src_clear (L : Links R) (T : EndpointAssignment D) (j : Gap R) : srcAt L T j ∉ (rib D j.1).word := by
  rcases j with ⟨i,k⟩
  induction k using Fin.cases with
  | zero => exact palette_clear (i := i) (tip_palette T (i,false))
  | succ k => rw [src_succ L T ⟨i,k⟩]; exact arrive_clear L ⟨i,k⟩

theorem dst_clear (L : Links R) (T : EndpointAssignment D) (j : Gap R) : dstAt L T j ∉ (rib D j.1).word := by
  rcases j with ⟨i,k⟩
  induction k using Fin.lastCases with
  | last => rw [dst_last]; exact palette_clear (i := i) (tip_palette T (i,true))
  | cast k => rw [dst_cast L T ⟨i,k⟩]; exact depart_clear L ⟨i,k⟩

end
end EG184.Returning
