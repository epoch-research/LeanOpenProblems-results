import Submission.ChipCloud
import Submission.ChipStates
import Submission.ChipTelescope
import Submission.MidColor
import Submission.ChipLabels

/-! Realization of a chip-orientation graph of the two middle subset layers in the plane. -/
namespace E97Final
open ChipStates E97Mid EuclideanGeometry
open ChipLabels (cap H X)
noncomputable section

private abbrev left (e : E) : L := e.1
private abbrev right (e : E) : R := dst e
private abbrev lv (e : E) : L ⊕ R := .inl (left e)
private abbrev rv (e : E) : L ⊕ R := .inr (right e)
private def S₀ : Finset E := Finset.univ.filter (fun e : E => vote e=true)
private def v₀ : L ⊕ R := .inr (Classical.ofNonempty)
private def bas := baseline left right S₀ v₀
private abbrev P := State left right bas

private theorem in_l (l : L) : (incoming left right S₀ (.inl l)).card = 3 := by
  have h : incoming left right S₀ (.inl l) = Finset.univ.filter (fun e : E => e.1 = l ∧ vote e = false) := by
    ext e; cases he : vote e <;> simp [incoming,head,S₀,he]
  exact (congrArg Finset.card h).trans (left_count l)

private theorem in_r (r : R) : (incoming left right S₀ (.inr r)).card = 4 := by
  have h : incoming left right S₀ (.inr r) = Finset.univ.filter (fun e : E => dst e = r ∧ vote e = true) := by
    ext e; cases he : vote e <;> simp [incoming,head,S₀,he]
  exact (congrArg Finset.card h).trans (right_count r)

private theorem hb : ∀ v, 3 ≤ bas v := by
  apply baseline_ge_three
  · unfold v₀; rw [in_r]
  · rintro (l | r) <;> first | rw [in_l] | rw [in_r]; omega

private instance : Nonempty P := ⟨initial left right S₀ v₀ (by unfold v₀; rw [in_r]; decide)⟩

private def t (e : E) : ℝ := (10:ℝ)^(idx e).val
private theorem dx (e : E) : X (lv e) - X (rv e) = t e := ChipLabels.edgeX (idx_mem e) (dst_val e)

theorem unit_ex : ∃ A : Finset ℝ², A.Nonempty ∧ ConvexIndep A ∧
    ∀ p ∈ A, (A.filter (fun q ↦ dist p q = 1)).card ≥ 4 := by
  classical
  letI : Fintype P := Fintype.ofFinite P
  apply E97Cloud.make (ι:=P) (E:=E) State.votes (cap ∘ State.active) (H ∘ State.active)
    (X ∘ State.active) (H ∘ lv) (H ∘ rv) t
  · intro e; exact ChipLabels.edgeSq (idx_mem e) (dst_val e)
  · intro e; unfold t; positivity
  · intro i j
    simpa only [dx,Function.comp_apply] using (ChipTelescope.diff lv rv bas X i.votes j.votes i.active j.active i.property j.property)
  · intro i j; exact ChipLabels.margin i.active j.active
  · intro i
    obtain ⟨W, hcard, hinj, hw⟩ := witnesses left right bas ends_inj hb i
    refine ⟨W, hcard, fun u hu v hv he => hinj hu hv (ChipLabels.H_injective he), ?_⟩
    intro j hj
    obtain ⟨e, hp, he⟩ := hw j hj
    rcases hp with ⟨hp,hq⟩ | ⟨hp,hq⟩
    · refine ⟨?_,e,Or.inl ⟨congrArg H hp, congrArg H hq⟩,he⟩
      simp [Function.comp_apply,hp,hq,cap]
    · refine ⟨?_,e,Or.inr ⟨congrArg H hp, congrArg H hq⟩,he⟩
      simp [Function.comp_apply,hp,hq,cap]
end
end E97Final
