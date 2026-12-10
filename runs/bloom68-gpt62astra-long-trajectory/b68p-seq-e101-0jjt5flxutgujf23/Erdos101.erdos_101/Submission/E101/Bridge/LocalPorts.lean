import Submission.E101.Process.MarkedPorts

/-! # Transverse kernels for the entire drawing

In a valid sample the speed gap separates *every* live flag of two ordered
roles. The event that a fixed rational tuple contains all live speeds is
invariant. Thus we can give the actual, unthinned banks transverse mark
spaces, not merely extract a positive-density mask with this property. -/
namespace E101.Bridge.Local
open Process MeasureTheory Set Filter
open scoped Classical ENNReal
noncomputable section

private theorem cover_speeds {x : Code} {gap : ℝ} (v : Valid gap x) (hg : 0 < gap) (p₀ : Cell)
    (hl : x.live p₀ = true) : ∃ P : SpeedPorts, ∀ p k, x.live p = true → x.vel (p,k) ∈ P.window k := by
  let S (k : Role) := (fun p => x.vel (p,k)) '' {p | x.live p = true}
  have ne (k) : (S k).Nonempty := ⟨_,p₀,hl,rfl⟩
  have cap (k) : S k ⊆ Icc (-1:ℝ) 1 := by rintro _ ⟨p,_,rfl⟩; exact ((x.1 p).2.2 k).property
  have lb (k) : BddBelow (S k) := ⟨-1,fun a ha => (cap k ha).1⟩
  have ub (k) : BddAbove (S k) := ⟨1,fun a ha => (cap k ha).2⟩
  have sep (i j : Role) (h : i < j) : sSup (S i) + gap ≤ sInf (S j) := by
    apply le_csInf (ne j); rintro _ ⟨q,hq,rfl⟩; apply le_sub_iff_add_le.mp
    apply csSup_le (ne i); rintro _ ⟨p,hp,rfl⟩
    linarith only [v.cross_vel (i := (p,i)) (j := (q,j)) hp hq h]
  choose l hl₁ hl₂ using fun k => exists_rat_btwn (show sInf (S k) - gap/3 < sInf (S k) by linarith)
  choose r hr₁ hr₂ using fun k => exists_rat_btwn (show sSup (S k) < sSup (S k) + gap/3 by linarith)
  let lo (k : Role) := max (-1:ℚ) (l k)
  let hi (k : Role) := min (1:ℚ) (r k)
  have low k {a} (ha : a ∈ S k) : (lo k : ℝ) ≤ a := by
    dsimp [lo]; push_cast; exact max_le (cap k ha).1 ((hl₂ k).le.trans (csInf_le (lb k) ha))
  have high k {a} (ha : a ∈ S k) : a ≤ (hi k : ℝ) := by
    dsimp [hi]; push_cast; exact le_min (cap k ha).2 ((le_csSup (ub k) ha).trans (hr₁ k).le)
  refine ⟨⟨lo,hi,fun k => ?_,fun k => (low k (ne k).choose_spec).trans (high k (ne k).choose_spec),
    fun k => ?_,fun i j hij => ?_⟩,fun p k hp => ⟨low k ⟨p,hp,rfl⟩,high k ⟨p,hp,rfl⟩⟩⟩
  · dsimp [lo]; push_cast; exact le_max_left ..
  · dsimp [hi]; push_cast; exact min_le_left ..
  · dsimp [lo,hi]; push_cast
    exact (min_le_right _ _).trans_lt ((show (r i : ℝ) < l j by linarith [sep i j hij,hr₂ i,hl₁ j]).trans_le (le_max_right _ _))

variable {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {gap : ℝ} {X : Ω → Code}

/-- No row or whole wire is discarded in localizing the four speed carriers. -/
theorem full_speedPorts (D : IsDrawing μ gap X) (hg : 0 < gap) :
    ∃ P : SpeedPorts, ∀ᵐ z ∂μ, ∀ p k, (X z).live p = true → (X z).vel (p,k) ∈ P.window k := by
  let E (P : SpeedPorts) := {z | ∀ p k, (X z).live p = true → (X z).vel (p,k) ∈ P.window k}
  have me (P) : MeasurableSet (E P) := (Measurable.forall fun p => Measurable.forall fun k =>
    ((measurableSet_liveEvent D.measurable p).mem.imp
      (measurableSet_Icc.mem.comp ((Code.measurable_vel (p,k)).comp D.measurable)))).setOf
  have cov : liveEvent X 0 ≤ᵐ[μ] ⋃ P, E P := by
    filter_upwards [D.valid] with z v h
    obtain ⟨P,hP⟩ := cover_speeds v hg 0 h; exact mem_iUnion.mpr ⟨P,hP⟩
  have someP : ∃ P, μ (E P) ≠ 0 := by
    by_contra! none; exact D.liveEvent_pos.not_ge (cov.measure_le.trans_eq (measure_iUnion_null none))
  obtain ⟨P,hP⟩ := someP
  have inv (g : Cell) : (g +ᵥ ·) ⁻¹' E P =ᵐ[μ] E P := by
    filter_upwards [D.equivariant g] with z hz
    change (∀ p k, (X (g +ᵥ z)).live p = true → (X (g +ᵥ z)).vel (p,k) ∈ P.window k) = _
    rw [hz]; apply propext; constructor
    · intro h p k; simpa only [Code.shift_live,Code.shift_vel,Code.moveFlag,add_neg_cancel_left] using h (-g+p) k
    · intro h p k; exact h (g+p) k
  exact ⟨P,ae_iff.mpr ((D.erg.trivial _ (me P) (inv _) (inv _)).resolve_left hP)⟩

end
end E101.Bridge.Local
