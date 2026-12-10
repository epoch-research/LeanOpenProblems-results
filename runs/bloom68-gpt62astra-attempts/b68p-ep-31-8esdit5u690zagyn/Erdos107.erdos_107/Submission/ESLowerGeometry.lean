import Submission.ESLowerBase

/-! Relating the determinant invariants to `NonTrilinear` and `ConvexIndep`. -/

open EuclideanGeometry

namespace ES107Lower

theorem turn_zero_of_collinear {a b c : ℝ²} (h : Collinear ℝ {a,b,c}) :
    turn a b c = 0 := by
  have ha : a ∈ ({a,b,c} : Set ℝ²) := by simp
  obtain ⟨v,hv⟩ := (collinear_iff_of_mem ha).mp h
  obtain ⟨r,hr⟩ := hv b (by simp)
  obtain ⟨s,hs⟩ := hv c (by simp)
  change b = r • v + a at hr
  change c = s • v + a at hs
  rw [hr,hs]
  simp only [turn, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem Profile.nonTrilinear {P : Finset ℝ²} {u v m : ℕ} (h : Profile P u v m) :
    NonTrilinear (P : Set ℝ²) := by
  intro a ha b hb c hc hab hbc hac hcol
  have hz := turn_zero_of_collinear hcol
  have hz' : turn b c a = 0 := (turn_cycle a b c).trans hz
  have hz'' : turn c a b = 0 := (turn_cycle b c a).trans hz'
  have nab : a 0 ≠ b 0 := fun he => hab (h.distinctX ha hb he)
  have nbc : b 0 ≠ c 0 := fun he => hbc (h.distinctX hb hc he)
  have nac : a 0 ≠ c 0 := fun he => hac (h.distinctX ha hc he)
  rcases lt_or_gt_of_ne nab with ab | ba
  · rcases lt_or_gt_of_ne nbc with bc | cb
    · exact h.general ha hb hc ab bc hz
    · rcases lt_or_gt_of_ne nac with ac | ca
      · exact h.general ha hc hb ac cb (by rw [turn_swap a b c, hz, neg_zero])
      · exact h.general hc ha hb ca ab hz''
  · rcases lt_or_gt_of_ne nac with ac | ca
    · exact h.general hb ha hc ba ac (by rw [turn_rev c a b, hz'', neg_zero])
    · rcases lt_or_gt_of_ne nbc with bc | cb
      · exact h.general hb hc ha bc ca hz'
      · exact h.general hc hb ha cb ba (by rw [turn_rev a b c, hz, neg_zero])

/-- Barycentric coordinates obtained from the three oriented subareas. -/
private theorem mem_triangle {a b c p : ℝ²} (hd : 0 < turn a b c)
    (h1 : 0 ≤ turn b c p) (h2 : 0 ≤ turn c a p) (h3 : 0 ≤ turn a b p) :
    p ∈ convexHull ℝ {a,b,c} := by
  let w : Fin 3 → ℝ := ![turn b c p / turn a b c, turn c a p / turn a b c,
    turn a b p / turn a b c]
  let z : Fin 3 → ℝ² := ![a,b,c]
  apply mem_convexHull_of_exists_fintype w z
  · intro i; fin_cases i <;> apply div_nonneg _ hd.le <;> assumption
  · simp [w, Fin.sum_univ_succ]
    field_simp [hd.ne']; unfold turn; ring
  · intro i; fin_cases i <;> simp [z]
  · apply PiLp.ext
    intro i
    simp [w,z,Fin.sum_univ_succ, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    field_simp [hd.ne']
    fin_cases i <;> unfold turn <;> simp <;> ring

/-- Convex independence implies the four-point implication tracked by the tree. -/
theorem admissible_of_convexIndep {S : Finset ℝ²} (hs : ConvexIndep (S : Set ℝ²)) :
    Admissible S := by
  intro a b c d ha hb hc hd habd hacd hbcd
  by_contra! hn
  have htri : b ∈ convexHull ℝ {a,c,d} := mem_triangle hacd
    (by rw [turn_cycle b c d]; exact hbcd.le)
    (by rw [← turn_cycle d a b]; exact habd.le)
    (by rw [turn_swap a b c]; linarith)
  have hab : a ≠ b := by rintro rfl; simp [turn] at habd
  have hcb : c ≠ b := by rintro rfl; simp [turn] at hbcd
  have hdb : d ≠ b := by rintro rfl; simp [turn, mul_comm] at habd
  apply hs b hb (convexHull_mono _ htri)
  simp [Set.insert_subset_iff, ha, hc, hd, hab, hcb, hdb]

end ES107Lower
