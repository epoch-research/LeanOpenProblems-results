import Submission.QuadCubeCoords

/-! Shifting selections column by column, and deriving the old quad formed by
adjoining an ordinary block minimum to the defect. -/
namespace Erdos1020.Blocks.Cube
open Finset Shift Function

/-- A componentwise smaller injective listing gives an old edge. To implement the
moves one at a time, first install the smallest target that is not yet in place:
it cannot coincide with any vertex still in the listing. -/
private lemma lower_image {k m : ℕ} {F : Family m} (hs : IsShifted F) (x y : Fin k → Fin m)
    (hx : Injective x) (hy : Injective y) (hle : ∀ i, x i ≤ y i) (he : univ.image y ∈ F) :
    univ.image x ∈ F := by
  let bad := univ.filter (fun j => x j ≠ y j)
  by_cases hb : bad.Nonempty
  · obtain ⟨i,hi,hmin⟩ := exists_min_image bad x hb
    have hlt := lt_of_le_of_ne (hle i) (mem_filter.mp hi).2
    have fresh (j) : y j ≠ x i := by
      intro hj
      have ne : x j ≠ y j := by
        intro h; obtain rfl := hx (h.trans hj); exact hlt.ne h
      exact (lt_of_lt_of_eq (lt_of_le_of_ne (hle j) ne) hj).not_ge
        (hmin j (mem_filter.mpr ⟨mem_univ _,ne⟩))
    let z := update y i (x i)
    have hz : Injective z := by
      intro j l eq
      by_cases hj : j = i <;> by_cases hl : l = i
      · exact hj.trans hl.symm
      · subst j; exact False.elim (fresh l (by simpa [z,update_of_ne hl] using eq.symm))
      · subst l; exact False.elim (fresh j (by simpa [z,update_of_ne hj] using eq))
      · exact hy (by simpa [z,update_of_ne hj,update_of_ne hl] using eq)
    have im : univ.image z = insert (x i) ((univ.image y).erase (y i)) := by
      ext p; simp only [mem_insert,mem_erase,mem_image,mem_univ,true_and]
      constructor
      · rintro ⟨j,rfl⟩; obtain rfl | hn := eq_or_ne j i
        · exact Or.inl (update_self ..)
        · right; simpa only [z,update_of_ne hn] using And.intro (hy.ne hn) (⟨j,rfl⟩ : ∃ t, y t = y j)
      · rintro (rfl | ⟨hn,j,rfl⟩)
        · exact ⟨i,update_self ..⟩
        · exact ⟨j,update_of_ne (fun e => hn (congrArg y e)) ..⟩
    have hzbad : univ.filter (fun j => x j ≠ z j) = bad.erase i := by
      ext j; by_cases hn : j = i
      · subst j; simp [z]
      · simp [bad,z,hn]
    apply lower_image hs x z hx hz
    · intro j; obtain rfl | hn := eq_or_ne j i
      · simp [z]
      · simpa [z,update_of_ne hn] using hle j
    · rw [im]; apply hs he hlt (mem_image_of_mem y (mem_univ i))
      simpa using not_exists.mpr fresh
  · have eq : x = y := funext (fun j => by by_contra hn; exact hb ⟨j,mem_filter.mpr ⟨mem_univ _,hn⟩⟩)
    rwa [eq]
termination_by (univ.filter (fun j => x j ≠ y j)).card
decreasing_by rw [hzbad]; exact card_erase_lt_of_mem hi

namespace Frame
variable {m : ℕ} {L C B : Family m} {W : Finset (Fin m)} (d : Frame B)

lemma sel_lower {k : ℕ} {F : Family m} (hs : IsShifted F) (f : Fin k ↪ Fin 4)
    {a b : Fin k → Fin 4} (h : a ≤ b) (he : d.sel f b ∈ F) : d.sel f a ∈ F :=
  lower_image hs _ _ (fun _ _ eq => f.injective (d.pt_eq.mp eq).1)
    (fun _ _ eq => f.injective (d.pt_eq.mp eq).1) (fun j => d.pt_mono _ (h j)) he

lemma pt_not_defect (hp : Packets 4 4 L C B W) (i u : Fin 4) : d.pt i u ∉ W :=
  disjoint_left.mp (hp.avoid _ (d.block_mem i)).symm (d.pt_mem i u)

/-- `W` completed by the minimum of any one ordinary block is old. -/
lemma old_min (hl : Layers 4 4 L C) (hp : Packets 4 4 L C B W) (i : Fin 4) :
    insert (d.pt i 0) W ∈ C := by
  let p := d.pt i 0
  have hpW : p ∉ W := d.pt_not_defect hp _ _
  let E := insert p W
  have hE : E.card = 4 := by simp [E,card_insert_of_notMem hpW,hp.defectSize]
  change E ∈ C
  by_cases hw : ∃ w ∈ W, p < w
  · obtain ⟨w,hw,lt⟩ := hw
    let a := insert p (W.erase w)
    have early : Earlier a W := by
      refine ⟨?_,p,mem_insert_self ..,hpW,?_⟩
      · rw [show a.card = (W.erase w).card + 1 from card_insert_of_notMem (fun h => hpW (mem_of_mem_erase h)),
          card_erase_add_one hw]
      · intro y hy hn; obtain rfl | hne := eq_or_ne y w
        · exact lt
        · exact False.elim (hn (mem_insert_of_mem (mem_erase.mpr ⟨hne,hy⟩)))
    exact hl.extend a (hp.early _ early) E (insert_subset_insert _ (erase_subset ..)) hE
  · let f := E.orderEmbOfFin hE
    have le (j : Fin 4) : f j ≤ d.pt i j := by
      apply le_trans _ (d.pt_mono i (Fin.zero_le j))
      have hj : f j ∈ E := E.orderEmbOfFin_mem hE j
      obtain h | h := mem_insert.mp hj
      · exact h.le
      · exact le_of_not_gt fun lt => hw ⟨_,h,lt⟩
    have im : univ.image (d.pt i) = d.block i := by
      ext u; simp only [mem_image,mem_univ,true_and]
      exact ⟨fun ⟨j,eq⟩ => eq ▸ d.pt_mem i j,fun h => d.exists_level h⟩
    have old := lower_image hl.shiftC f (d.pt i) f.injective (fun _ _ h => (d.pt_eq.mp h).2) le
      (im ▸ hp.old (d.block_mem i))
    simpa [f] using old

end Frame
end Erdos1020.Blocks.Cube
