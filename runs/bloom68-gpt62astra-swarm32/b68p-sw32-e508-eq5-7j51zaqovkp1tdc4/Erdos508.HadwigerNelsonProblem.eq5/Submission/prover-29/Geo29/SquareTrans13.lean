import Submission.Geo29.Square13

open Set Filter Topology

namespace Square13

theorem exists_wheel_transverse {U : Set ℝ} (uo : IsOpen U) (un : U.Nonempty) (a : ℝ) :
    ∃ b ∈ U, wheel a ≠ wheel b ∧ wheel a ≠ -wheel b := by
  let V := {t : ℝ | 3*t/Real.pi ∈ U}
  have hn : V.Nonempty := by
    obtain ⟨b,hb⟩ := un
    refine ⟨b*Real.pi/3,?_⟩
    change 3*(b*Real.pi/3)/Real.pi ∈ U
    simpa [show 3*(b*Real.pi/3)/Real.pi=b by field_simp] using hb
  have vo : IsOpen V := uo.preimage (by fun_prop)
  have ha : wheel a ≠ 0 := norm_ne_zero_iff.mp (by rw [wheel_norm];norm_num)
  obtain ⟨t,ht,hn⟩ := exists_transverse vo hn ha
  have ha' : wheel (3*t/Real.pi) = ray t := by
    rw [wheel, show 3*t/Real.pi*Real.pi/3 = t by field_simp]
  refine ⟨3*t/Real.pi,ht,?_,?_⟩
  · rw [ha']; intro hh; apply hn; simp [hh]; ring
  · rw [ha']; intro hh; apply hn; simp [hh]; ring

/-- Parallel directions in a sum constraint are recovered by closedness; only
the transverse arc-tip rule is required geometrically. -/
theorem sums_of_transverse {A B : Set ℝ} (ob : IsOpen B) {K : Set ℂ} (kc : IsClosed K) {p : ℂ}
    (hh : ∀ a∈A, ∀ b∈B, wheel a ≠ wheel b → wheel a ≠ -wheel b → p+wheel a+wheel b∈K) :
    ∀ a∈A, ∀ b∈B, p+wheel a+wheel b∈K := by
  intro a ha b hb; by_contra hbad
  let U := B ∩ {c : ℝ | p+wheel a+wheel c∉K}
  have hu : IsOpen U := ob.inter (kc.isOpen_compl.preimage (continuous_const.add continuous_wheel))
  obtain ⟨c,⟨hc,hn⟩,h1,h2⟩ := exists_wheel_transverse hu ⟨b,hb,hbad⟩ a
  exact hn (hh a ha c hc h1 h2)

end Square13
#print axioms Square13.sums_of_transverse
