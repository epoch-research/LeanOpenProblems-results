import Submission.Trace

/-! Reversing a stroke and changing its last input while retaining full rank. -/
namespace EP713.Stroke
open Finset
open scoped Classical
variable {V : Type} {F : Canvas V} {s : Stroke V}

lemma rev_colors (s : Stroke V) : s.rev.colors = s.colors := by
  ext v
  constructor
  · intro hv
    obtain ⟨a, -, rfl⟩ := mem_image.mp hv
    exact s.label_mem (2 - a.1, a.2)
  · intro hv
    obtain ⟨⟨i, b⟩, -, rfl⟩ := mem_image.mp hv
    simpa only [rev, sub_sub_cancel] using s.rev.label_mem (2 - i, b)

lemma Good.rev (h : s.Good F) : s.rev.Good F := by
  have hp : s.rev.pts = s.pts := by
    ext v
    constructor
    · intro hv
      obtain ⟨i, -, rfl⟩ := mem_image.mp hv
      exact s.p_mem (Nat.sub_le 12 i)
    · intro hv
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
      have hi' : i ≤ 12 := Nat.lt_succ_iff.mp (mem_range.mp hi)
      rw [← Nat.sub_sub_self hi']
      exact s.rev.p_mem (Nat.sub_le 12 i)
  refine ⟨?_, by rw [hp, h.rank]⟩
  intro i hi
  -- At step i the reflected hue agrees definitionally with the old hue at 11 - i.
  interval_cases i
  · exact h.trace 11 (by decide)
  · exact h.trace 10 (by decide)
  · exact h.trace 9 (by decide)
  · exact h.trace 8 (by decide)
  · exact h.trace 7 (by decide)
  · exact h.trace 6 (by decide)
  · exact h.trace 5 (by decide)
  · exact h.trace 4 (by decide)
  · exact h.trace 3 (by decide)
  · exact h.trace 2 (by decide)
  · exact h.trace 1 (by decide)
  · exact h.trace 0 (by decide)

lemma Good.change (h : s.Good F) :
    ∃ t : Stroke V, t.Good F ∧ t.label = s.label ∧ t.p 0 = s.p 0 ∧ t.p 12 ≠ s.p 12 := by
  let c := s.label (hue 4)
  have old : F.a (s.p 12) c (s.p 11) := h.trace 11 (by decide)
  obtain ⟨z, hz, alt⟩ := F.other old
  let t : Stroke V := ⟨fun i => if i = 12 then z else s.p i, s.label⟩
  have hp (i : ℕ) (hi : i < 12) : t.p i = s.p i := if_neg hi.ne
  have ht : t.Trace F := by
    intro i hi
    by_cases e : i = 11
    · subst i
      exact alt
    · rw [hp i hi, hp (i + 1) (by omega)]
      exact h.trace i hi
  refine ⟨t, ⟨ht, le_antisymm ht.pts_le ?_⟩, rfl, rfl, hz⟩
  -- Read both occurrences of c from their unchanged midpoints.
  have m : Move F (s.p 5) c (s.p 4) := .inr (h.trace 4 (by decide))
  have n : Move F (s.p 11) c (s.p 12) := .inr old
  have n' : Move F (s.p 11) c z := .inr alt
  have hf : F.d {s.p 5, s.p 4, s.p 11, s.p 12} = 4 := by
    rw [← mul_one (4 : ℝ)]
    apply h.flat.four F.D <;> decide
  have hr := hf.ge.trans ((m.rect n).le F.D)
  -- The new four positions recover c, and hence also the old endpoint.
  have hm (i : ℕ) (hi : i < 12) : s.p i ∈ t.pts := by
    rw [← hp i hi]
    exact t.p_mem hi.le
  have hc : Knows F.d t.pts {c} := by
    apply (m.decode n' hr).up F.D
    simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨hm 5 (by decide), hm 4 (by decide), hm 11 (by decide), t.p_mem le_rfl⟩
  have hk : Knows F.d t.pts s.pts := by
    apply Knows.each F.D
    intro v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    have hi' : i ≤ 12 := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rcases hi'.lt_or_eq with e | rfl
    · exact Knows.mem (hm i e)
    · exact n.go (Knows.mem (hm 11 (by decide))) hc
  exact h.rank.ge.trans (hk.le F.D)

end EP713.Stroke
