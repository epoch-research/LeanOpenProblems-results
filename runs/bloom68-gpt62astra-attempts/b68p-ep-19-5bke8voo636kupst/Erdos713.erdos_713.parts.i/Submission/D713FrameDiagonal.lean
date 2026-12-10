import Submission.D713FrameCore

/-! In the ordinary graph the seven independent point names cannot coincide
with any of the eight incident line names. Thus Split-freeness forces the two
diagonal joins to agree. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Frame
open Finset SimpleGraph Function
noncomputable section
variable {V : Type*} {G : SimpleGraph V} {q : Quad V}

private theorem copy_of_flags {p : Fin 7 → V} {l : Fin 8 → V} (hp : Injective p) (hl : Injective l)
    (ind : ∀ i k, ¬G.Adj (p i) (p k)) (inc : ∀ i j, i ∈ side j → G.Adj (p i) (l j)) : Split ⊑ G := by
  have sep (i j) : p i ≠ l j := by
    obtain ⟨k,hk⟩ := (show ∀ j, ∃ k, k ∈ side j by decide) j
    exact fun e ↦ ind k i (e ▸ inc k j hk)
  refine ⟨⟨⟨Sum.elim p l,?_⟩,Sum.elim_injective.mpr ⟨hp,hl,sep⟩⟩⟩
  rintro (i|i) (j|j) h
  · simp [Split,fromRel] at h
  · exact inc _ _ (split_flag.mp h)
  · exact (inc _ _ (split_flag.mp h.symm)).symm
  · simp [Split,fromRel] at h

theorem Core.collinear (C : Core G q) (sf : SquareFree G) (free : Split.Free G) :
    ∃ b, ∀ z, G.Adj (C.x z) b := by
  let b := J G (C.x 0) (C.x 1)
  let d := J G (C.x 1) (C.x 2)
  have hb : Join G (C.x 0) (C.x 1) b := flags (C.xx (by decide : (0:Fin 3) ≠ 1))
  have hd : Join G (C.x 1) (C.x 2) d := flags (C.xx (by decide : (1:Fin 3) ≠ 2))
  by_cases e : b = d
  · exact ⟨b,fun z ↦ by fin_cases z; exact hb.1; exact hb.2; exact e ▸ hd.2⟩
  exfalso; apply free
  let p := Fin.append q C.x
  let lines := Fin.append C.l ![b,d]
  apply copy_of_flags (p := p) (l := lines)
  · apply Fin.append_injective_iff.mpr
    exact ⟨fun i j he ↦ by_contra fun ne ↦ (C.qq ne).1 he,fun i j he ↦ by_contra fun ne ↦ (C.xx ne).1 he,fun i z ↦ (C.qx i z).1⟩
  · apply Fin.append_injective_iff.mpr; refine ⟨C.inj,?_,?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> simp [e,Ne.symm e]
    · intro j t; fin_cases t
      · exact C.not_side sf (by decide) hb j
      · exact C.not_side sf (by decide) hd j
  · intro i k
    refine Fin.addCases (m := 4) (n := 3) (fun a ↦ ?_) (fun z ↦ ?_) i <;>
      refine Fin.addCases (m := 4) (n := 3) (fun c ↦ ?_) (fun w ↦ ?_) k <;> simp only [p,Fin.append_left,Fin.append_right]
    · by_cases h : a = c; simp [h]; exact (C.qq h).2.1
    · exact (C.qx a w).2.1
    · exact (C.qx c z).symm.2.1
    · by_cases h : z = w; simp [h]; exact (C.xx h).2.1
  · intro i j
    refine Fin.addCases (m := 6) (n := 2) (fun s ↦ ?_) (fun t ↦ ?_) j <;>
      refine Fin.addCases (m := 4) (n := 3) (fun a ↦ ?_) (fun z ↦ ?_) i <;> simp only [p,lines,Fin.append_left,Fin.append_right]
    · exact fun h ↦ C.arm ((show ∀ a s, Fin.castAdd 3 a ∈ side (Fin.castAdd 2 s) → EndPt s a by decide) a s h)
    · exact fun h ↦ C.meet ((show ∀ (z : Fin 3) (s : Fin 6), Fin.natAdd 4 z ∈ side (Fin.castAdd 2 s) → Wing z s by decide) z s h)
    · exact fun h ↦ False.elim ((show ∀ (a : Fin 4) (t : Fin 2), Fin.castAdd 3 a ∉ side (Fin.natAdd 6 t) by decide) a t h)
    · fin_cases t <;> fin_cases z <;> intro h <;> first | exact hb.1 | exact hb.2 | exact hd.1 | exact hd.2 | exact False.elim ((by decide : ¬ _) h)

end
end D713.Frame
