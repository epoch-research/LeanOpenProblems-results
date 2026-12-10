import Submission.Sel.SeamMarks

/-! Necessity as well as sufficiency of the three actual remote pure-arc tests. -/
namespace HNSel.Seam
open Sharp Set Filter Metric ComplexConjugate
open scoped Topology
noncomputable section

lemma arc_of_phase_eq (s : Pure) (b : Bool) {x y : ℝ} (h : phase x=phase y) :
    x ∈ arc s b ↔ y ∈ arc s b := by
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have hi := congrArg Complex.im hn
  simp [Complex.mul_im,Complex.add_im] at hi
  have per : Function.Periodic (fun x : ℝ => x ∈ arc s b) (2*Real.pi) := by
    intro z; apply propext
    simpa only [← add_assoc,show ∀ t : ℝ, t+Real.pi+Real.pi=t+2*Real.pi by intro; ring,Bool.not_not] using
      ((arc_pi s (!b) (z+Real.pi)).trans (arc_pi s b z))
  apply Iff.of_eq
  have he : x=y+n*(2*Real.pi) := by linear_combination hi
  simpa only [he,zsmul_eq_mul] using (per.zsmul n y)

/-- Transverse unit phases have only the indicated two possible unit summands. -/
lemma unique_pair {a b p n : ℝ} (ht : det (phase a) (phase b) ≠ 0)
    (hs : phase p+phase n=phase a+phase b) :
    (phase a=phase p ∧ phase b=phase n) ∨ (phase a=phase n ∧ phase b=phase p) := by
  let z := phase a+phase b
  have ne : phase a ≠ phase b := by intro h; apply ht; rw [h]; unfold det; ring
  have hz : z ≠ 0 := by
    intro h
    have he : phase a = -phase b := eq_neg_of_add_eq_zero_left h
    apply ht; rw [he]; simp [det]; ring
  obtain ⟨i,hi⟩ := PosBoundary.one_sheet (q := z) (u := phase a) hz (ph_norm _) (by simp [z])
  obtain ⟨j,hj⟩ := PosBoundary.one_sheet (q := z) (u := phase b) hz (ph_norm _) (by simp [z])
  obtain ⟨k,hk⟩ := PosBoundary.one_sheet (q := z) (u := phase p) hz (ph_norm _) (by simp [z,← hs])
  have hij : i≠j := fun he => ne (hi.trans (he ▸ hj.symm))
  have hk' : k=i ∨ k=j := by cases k <;> cases i <;> cases j <;> simp_all
  rcases hk' with rfl|rfl
  · have h := hi.trans hk.symm; exact Or.inl ⟨h,by linear_combination -hs-h⟩
  · have h := hj.trans hk.symm; exact Or.inr ⟨by linear_combination -hs-h,h⟩

lemma regular_mask_iff {s : Pure} {d : Bool} {a b : ℝ} (hb : b∈arc s d) (ht : det (phase a) (phase b) ≠ 0) :
    phase a+phase b ∈ s.mask ↔ a ∈ arc s (!d) := by
  constructor
  · rintro ⟨p,hp,n,hn,hs⟩
    rcases unique_pair ht hs with ⟨ha,hb'⟩|⟨ha,hb'⟩
    · have hap := (arc_of_phase_eq s true ha).mpr hp
      have hbn := (arc_of_phase_eq s false hb').mpr hn
      cases d; exact hap; exact (disjoint_left.mp s.disjoint_sets hb hbn).elim
    · have han := (arc_of_phase_eq s false ha).mpr hn
      have hbp := (arc_of_phase_eq s true hb').mpr hp
      cases d; exact (disjoint_left.mp s.disjoint_sets hbp hb).elim; exact han
  · intro ha; rw [add_comm]; exact mask_of_arc hb ha

/-- On one common patch each concrete membership in the mask is equivalent to
its reduced marked sign. Together with `remote_tests`, this also gives the
same equivalence for membership in the interior of the mask. -/
theorem remote_iff {s : Pure} {x : ℝ} {d₁ d₂ : Bool}
    (h₁ : x+sharpKappa ∈ arc s d₁) (h₂ : x+2*sharpKappa ∈ arc s d₂) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (x,0), ∀ i,
      phase p.1+phase (p.1+p.2)*arm i ∈ s.mask ↔ p.1+markShift i p.2 ∈ arc s (testBit d₁ d₂ i) := by
  apply eventually_all.mpr; intro i
  have ht : Tendsto (fun p : ℝ × ℝ => p.1+rest i p.2) (𝓝 (x,0)) (𝓝 (x+rAng i)) := by
    rw [← rest_zero i]; exact (continuous_fst.tendsto (x,(0:ℝ))).add ((rest_cont i).tendsto.comp (continuous_snd.tendsto (x,(0:ℝ))))
  filter_upwards [ht.eventually ((arc_open s _).mem_nhds (residual_arc h₁ h₂ i)),
    (continuous_snd.tendsto (x,(0:ℝ))).eventually (mark_sum i)] with p hr ⟨h,hd⟩
  
  have hdet : det (phase (p.1+(markShift i p.2+mAng i))) (phase (p.1+rest i p.2)) ≠ 0 := by
    rwa [det_ph,add_sub_add_left_eq_sub,← det_ph]
  have hh := regular_mask_iff hr hdet
  rw [ph_add p.1,ph_add p.1,← mul_add,h,remotePath,mul_add,mul_one,← mul_assoc,← ph_add] at hh
  rw [hh,← add_assoc]
  fin_cases i
  · exact arc_step ..
  · exact arc_step ..
  · change _ + -sixth ∈ _ ↔ _; rw [← sub_eq_add_neg]; exact sub_step ..

end
end HNSel.Seam
