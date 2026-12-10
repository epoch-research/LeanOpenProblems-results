import Submission.E66CohortCalendar

/-! The numerical width birth is not just an earlier conservative bookkeeping
round: on the actual calendar it is the minimum round of a realized link.
The two endpoint snapshots and their concrete positive site cuts witness this. -/
set_option autoImplicit false
noncomputable section
namespace E66Cohort.Factory
open E66Layout Filter
variable {q : Requests} (F : Factory q)

private theorem sorted_has (n : ℕ) : ∃ e ∈ (uniform (F.schedule.w n) (F.schedule.d n) (Equiv.refl _)).links,
    e.bits = F.width n := by
  let i : Fin (F.schedule.d n) := ⟨0,F.schedule.d_pos _⟩
  exact ⟨_,mem_uniform_links.mpr ⟨i,rfl⟩,rfl⟩

theorem seen_iff_exists_link (n b : ℕ) : F.Seen n b ↔ ∃ t, F.schedule.roundOf t = n ∧
    ∃ e ∈ (F.schedule.layout t).links, e.bits = b := by
  constructor
  · rintro (rfl|rfl)
    · refine ⟨F.schedule.first n,?_,?_⟩
      · simpa only [Nat.add_zero] using (F.schedule.roundOf_flat (F.schedule.count_pos n))
      · rw [F.schedule.layout_first]; exact F.sorted_has _
    · have ht := F.schedule.count_pos n
      refine ⟨F.schedule.first (n+1)-1,?_,?_⟩
      · apply (F.schedule.roundOf_eq_iff ..).mpr
        rw [E66Calendar.Shape.first_succ]; omega
      · rw [F.schedule.layout_last]; exact F.sorted_has _
  · rintro ⟨t,rfl,e,he,rfl⟩; exact F.seen_link he

/-- A physical site in the earliest round, plus actual minimality among *all*
integer sites, not just a bound on the lifetime of any one edge. -/
theorem actual_birth (z : Policy) {n b : ℕ} (hb : F.Seen n b) :
    let P := F.physical z
    (∃ a, F.schedule.roundOf (P.era a) = F.birth b ∧ ∃ e ∈ (P.layout (P.era a)).links, e.bits = b) ∧
      ∀ a e, e ∈ (P.layout (P.era a)).links → e.bits = b →
        F.birth b ≤ F.schedule.roundOf (P.era a) ∧ F.schedule.roundOf (P.era a) ≤ F.birth b+2 := by
  dsimp only
  obtain ⟨t,hn,e,he,hw⟩ := (F.seen_iff_exists_link ..).1 (F.birth_spec hb).1
  constructor
  · use F.time.cut t
    change F.schedule.roundOf (F.time.era (F.time.cut t)) = _ ∧ ∃ e ∈ (F.schedule.layout (F.time.era (F.time.cut t))).links, _
    rw [F.time_geometry.era_cut]; exact ⟨hn,_,he,hw⟩
  · rintro a e he rfl
    exact ⟨(F.birth_spec (F.seen_link he)).2,F.span (F.seen_link he)⟩

/-- Calendar quantitative inputs: even the next tag count is polynomial in the
physical round; hence so are the snapshot counts on this exact clock. -/
theorem tag_count_le : ∀ᶠ n : ℕ in atTop, 2^(F.tag (n+1)) ≤ n := by
  filter_upwards [F.budget] with n h
  have hx := h (F.tag (n+1)) ((F.tag.mono (show n+1 ≤ n+4 by omega)).trans (Nat.le_add_right ..))
  exact (Nat.le_add_left _ _).trans hx

theorem shape_poly : E66Time.PolyBound (E66Time.pieces F.level) := by
  apply E66Time.PolyBound.of_eventually (c := 1) (k := 1)
  filter_upwards [F.tag_count_le] with n h
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) ((F.shape.le_round (F.tag n)).trans (F.tag.mono n.le_succ))).trans (h.trans (by simp))

theorem count_poly : E66Time.PolyBound F.time.N :=
  ((E66Time.PolyBound.const 4).mul F.shape_poly).mono F.schedule.count_le

end E66Cohort.Factory
