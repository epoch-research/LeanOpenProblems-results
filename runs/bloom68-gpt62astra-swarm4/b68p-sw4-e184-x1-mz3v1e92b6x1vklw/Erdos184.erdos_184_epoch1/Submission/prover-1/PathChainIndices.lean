import Submission.PathSeed

/-!
# Cutting a shrinking permutation at its bad edges

`d.Reaches e f` follows zero or more good steps, so it includes both the
initial edge and the first bad edge, but never steps past a bad edge.
For finite `E`, these intervals starting just after the breaks partition `E`.
-/

namespace EG.PathSeed

open SimpleGraph Function

universe u v
variable {V : Type u} {G : SimpleGraph V} {E : Type v} (d : PathSeed G E)

/-- The breaks in the threading. -/
abbrev Bad := {e : E // d.bad e}

/-- Width of the rank interval spanned by an edge. -/
def width (e : E) : ℕ :=
  max (d.rank (d.src e)) (d.rank (d.dst e)) - min (d.rank (d.src e)) (d.rank (d.dst e))

theorem width_next_lt {e : E} (h : ¬ d.bad e) : d.width (d.next e) < d.width e := by
  have hs := d.shrink e h
  simp only [width, d.follows]
  omega

/-- Reachability along the threading without ever stepping *out* of a bad edge. -/
abbrev Reaches : E → E → Prop :=
  Relation.ReflTransGen (fun e f => ¬ d.bad e ∧ d.next e = f)

theorem reaches_iff_head {e f : E} :
    d.Reaches e f ↔ e = f ∨ (¬ d.bad e ∧ d.Reaches (d.next e) f) := by
  constructor
  · intro h
    rcases h.cases_head with h | ⟨g, ⟨hg, rfl⟩, hgf⟩
    · exact Or.inl h
    · exact Or.inr ⟨hg, hgf⟩
  · rintro (rfl | ⟨hg, hgf⟩)
    · exact .refl
    · exact hgf.head ⟨hg, rfl⟩

open scoped Classical in
/-- The first bad edge at or after `e`. The strict shrink makes this total
without any finiteness assumption. -/
noncomputable def firstBad (e : E) : d.Bad :=
  if h : d.bad e then ⟨e, h⟩ else firstBad (d.next e)
termination_by d.width e
decreasing_by exact d.width_next_lt h

theorem firstBad_of_bad {e : E} (h : d.bad e) : d.firstBad e = ⟨e, h⟩ := by
  rw [firstBad, dif_pos h]

theorem firstBad_of_good {e : E} (h : ¬ d.bad e) : d.firstBad e = d.firstBad (d.next e) := by
  rw [firstBad, dif_neg h]

theorem reaches_firstBad (e : E) : d.Reaches e (d.firstBad e) := by
  by_cases h : d.bad e
  · rw [d.firstBad_of_bad h]
  · rw [d.firstBad_of_good h]
    exact (reaches_firstBad (d.next e)).head ⟨h, rfl⟩
termination_by d.width e
decreasing_by exact d.width_next_lt h

theorem firstBad_eq_of_reaches {e f : E} (h : d.Reaches e f) : d.firstBad e = d.firstBad f := by
  induction h with
  | refl => rfl
  | tail _ h ih =>
    obtain ⟨hg, rfl⟩ := h
    exact ih.trans (d.firstBad_of_good hg)

section Finite

/-- Running the threading backwards, a good predecessor has larger width.
Subtracting from the maximum width gives a decreasing natural measure. -/
theorem exists_break_before [Fintype E] (e : E) : ∃ i : d.Bad, d.Reaches (d.next i) e := by
  by_cases h : d.bad (d.next.symm e)
  · refine ⟨⟨d.next.symm e, h⟩, ?_⟩
    simpa only [Equiv.apply_symm_apply] using (Relation.ReflTransGen.refl : d.Reaches e e)
  · obtain ⟨i, hi⟩ := exists_break_before (d.next.symm e)
    exact ⟨i, hi.tail ⟨h, d.next.apply_symm_apply e⟩⟩
termination_by Finset.univ.sup d.width - d.width e
decreasing_by
  have hlt := d.width_next_lt h
  rw [Equiv.apply_symm_apply] at hlt
  have hle : d.width (d.next.symm e) ≤ Finset.univ.sup d.width :=
    Finset.le_sup (Finset.mem_univ _)
  omega

variable [Fintype E]

/-- The next-break map is onto by backwards reachability, and hence is a
permutation of the finite set of breaks. -/
noncomputable def breakPerm : d.Bad ≃ d.Bad := by
  let f (i : d.Bad) := d.firstBad (d.next i)
  have hf : Surjective f := by
    intro j
    obtain ⟨i, hi⟩ := d.exists_break_before (j : E)
    exact ⟨i, (d.firstBad_eq_of_reaches hi).trans (d.firstBad_of_bad j.property)⟩
  exact Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hf, hf⟩

@[simp] theorem breakPerm_apply (i : d.Bad) : d.breakPerm i = d.firstBad (d.next i) := rfl

/-- An edge belongs to the chain starting just after `i` precisely when its
first bad edge is the end of that chain. -/
theorem reaches_next_break_iff (i : d.Bad) (e : E) :
    d.Reaches (d.next i) e ↔ d.breakPerm i = d.firstBad e := by
  refine ⟨d.firstBad_eq_of_reaches, fun h => ?_⟩
  obtain ⟨j, hj⟩ := d.exists_break_before e
  have hij : i = j := d.breakPerm.injective (h.trans (d.firstBad_eq_of_reaches hj).symm)
  exact hij ▸ hj

end Finite
end EG.PathSeed
