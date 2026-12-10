import Submission.Upper.MarkDefs

/-! A maximal unmarked interval and its two marked boundary neighbors. -/

namespace Erdos571.Hub.Mark.Transition
open Finset
variable {h : ℕ} {M C : Finset (Hubs h)} {B : Interval h}

structure Gap (M : Finset (Hubs h)) (B : Interval h) : Prop where
  apart : Disjoint M B.inside
  onLeft : ∀ p : B.left, (B.leftEdge p).castSucc ∈ M
  onRight : ∀ p : B.right, (B.rightEdge p).succ ∈ M

theorem exists_gap (M : Finset (Hubs h)) (hne : M ≠ univ) : ∃ B, Gap M B := by
  classical
  have hn : Mᶜ.Nonempty := (compl_ne_univ_iff_nonempty _).mp (by simpa using hne)
  let l := Mᶜ.min' hn
  have hl : l ∉ M := mem_compl.mp (Mᶜ.min'_mem hn)
  let R := univ.filter fun r : Hubs h ↦ l ≤ r ∧ Disjoint M (Icc l r)
  have hR : R.Nonempty := ⟨l,mem_filter.mpr ⟨mem_univ _, le_rfl, by simpa using hl⟩⟩
  let r := R.max' hR
  have hr : l ≤ r ∧ Disjoint M (Icc l r) := (mem_filter.mp (R.max'_mem hR)).2
  let B : Interval h := ⟨l,r,hr.1⟩
  refine ⟨B,hr.2,?_,?_⟩
  · intro p; by_contra hm
    have hle := Mᶜ.min'_le _ (mem_compl.mpr hm)
    exact (not_lt_of_ge hle) (B.leftEdge_lt p)
  · intro p; by_contra hm
    let s := (B.rightEdge p).succ
    have hrs : r < s := B.rightEdge_lt p
    have hmem : s ∈ R := by
      refine mem_filter.mpr ⟨mem_univ _,hr.1.trans hrs.le,disjoint_left.mpr ?_⟩
      intro i hi his
      obtain ⟨hi₁,hi₂⟩ := mem_Icc.mp his
      have hne : i ≠ s := fun he ↦ hm (show s ∈ M from he ▸ hi)
      have hlt : i < s := lt_of_le_of_ne hi₂ hne
      have hir : i ≤ r := Nat.le_of_lt_succ (show i.val < r.val+1 from hlt)
      exact disjoint_left.mp hr.2 hi (mem_Icc.mpr ⟨hi₁,hir⟩)
    exact (not_lt_of_ge (R.le_max' s hmem)) hrs

theorem Gap.unmarked (g : Gap M B) {i} (hi : i ∈ B.inside) : i ∉ M :=
  fun hm ↦ disjoint_left.mp g.apart hm hi

theorem Gap.outside (g : Gap M B) {i} (hi : i ∈ M) : i < B.l ∨ B.r < i := by
  have hn := disjoint_left.mp g.apart hi
  simpa only [Interval.mem_inside,not_and_or,not_le] using hn

/-- A previously cold backbone with even one endpoint in the gap is internal:
otherwise its neighbor across the active cut would already be marked. -/
theorem Gap.internal_of_cold (g : Gap M B) (e : Fin h) (h₀ : e.castSucc ∉ M) (h₁ : e.succ ∉ M)
    (hi : e.castSucc ∈ B.inside ∨ e.succ ∈ B.inside) : e.castSucc ∈ B.internal := by
  apply B.mem_internal.mpr
  rcases hi with hi|hi <;> obtain ⟨hl,hr⟩ := B.mem_inside.mp hi
  · refine ⟨hl,lt_of_le_of_ne hr ?_⟩; intro he
    have p : B.right := by change B.r.val < h; rw [← he]; exact e.isLt
    have eq : B.rightEdge p = e := Fin.ext (congrArg Fin.val he).symm
    exact h₁ (eq ▸ g.onRight p)
  · refine ⟨?_,(Fin.castSucc_lt_succ (i := e)).trans_le hr⟩
    by_contra! hlt
    have eq : e.succ = B.l := by
      apply Fin.ext; change e.val+1 = B.l.val
      have hle : B.l.val ≤ e.val+1 := hl
      have hlt' : e.val < B.l.val := hlt
      omega
    have p : B.left := by change 0 < B.l.val; rw [← eq]; exact Nat.zero_lt_succ _
    have he : B.leftEdge p = e := Fin.succ_injective _ ((B.succ_leftEdge p).trans eq.symm)
    exact h₀ (he ▸ g.onLeft p)

end Erdos571.Hub.Mark.Transition
