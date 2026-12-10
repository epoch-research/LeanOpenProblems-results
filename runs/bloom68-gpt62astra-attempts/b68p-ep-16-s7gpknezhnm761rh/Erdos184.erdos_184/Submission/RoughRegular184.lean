import Submission.RoughBand184

/-! The three regular bands. Index `none` is the induced active graph, not
an exceptional ribbon: its ribbons use flag `some false`. The other two
indices partition the nonactive, nonexceptional neighbors by color. -/
namespace EG184.RoughBuild
set_option linter.style.openClassical false
open scoped Classical
universe u
variable {V : Type u} {t : ℕ} {J : Scene V t} {B : Smooth J} {P : Painted J B}

noncomputable abbrev activeSet (P : Painted J B) := active J B.Z P.col

theorem active_info {v : V} (hv : v ∈ activeSet P) :
    v ∈ J.core ∧ v ∉ B.Z ∧ P.col v = 0 := by
  obtain ⟨h,hc⟩ := Finset.mem_filter.mp hv
  exact ⟨(Finset.mem_sdiff.mp h).1,(Finset.mem_sdiff.mp h).2,hc⟩

private theorem active_safe (g : Bool) {v : V} (hv : v ∈ activeSet P) :
    v ∉ B.Z ∧ P.col v ≠ Mcol g ∧ P.col v ≠ Ycol g := by
  obtain ⟨_,hz,hc⟩ := active_info hv
  refine ⟨hz,?_⟩; rw [hc]; cases g <;> decide

/-- Colors 1 and 2 use the true side; colors 0, 3, and 4 use the false side. -/
def colorSide (i : Fin 5) : Bool := decide (i = 1 ∨ i = 2)

private theorem side_safe : ∀ i : Fin 5, i ≠ Mcol (colorSide i) ∧ i ≠ Ycol (colorSide i) := by
  decide

noncomputable def regIndex (P : Painted J B) (v : V) : Option Bool :=
  if v ∈ activeSet P then none else some (colorSide (P.col v))

noncomputable def regSide (P : Painted J B) (i : Option Bool) :=
  (J.U \ B.Z).filter fun v => regIndex P v = i

theorem mem_regSide {v : V} {i : Option Bool} : v ∈ regSide P i ↔
    v ∈ J.U ∧ v ∉ B.Z ∧ regIndex P v = i := by simp [regSide, and_assoc]

private theorem regSide_none : regSide P none = activeSet P := by
  ext v; rw [mem_regSide]
  constructor
  · intro h; by_contra hv
    simp [regIndex,hv] at h
  · intro hv
    exact ⟨J.core_sub (active_info hv).1,(active_info hv).2.1,by simp [regIndex,hv]⟩

private theorem regularOK (P : Painted J B) (i : Option Bool) :
    BandOK P (some (i.getD false)) (activeSet P) (regSide P i) := by
  have shape : activeSet P = regSide P i ∨ Disjoint (activeSet P) (regSide P i) := by
    cases i with
    | none => exact Or.inl regSide_none.symm
    | some g =>
      refine Or.inr (Finset.disjoint_left.mpr ?_)
      intro v hv h
      have he := (mem_regSide.mp h).2.2
      simp [regIndex,hv] at he
  refine ⟨shape,Finset.Subset.rfl,?_,by simp,by simp⟩
  intro g he v hv
  cases Option.some.inj he
  rcases Finset.mem_union.mp hv with hv | hv
  · exact active_safe _ hv
  · cases i with
    | none => rw [regSide_none] at hv; exact active_safe _ hv
    | some b =>
      obtain ⟨_,hz,hi⟩ := mem_regSide.mp hv
      by_cases ha : v ∈ activeSet P
      · exact active_safe _ ha
      · have hc : colorSide (P.col v) = b := by simpa [regIndex,ha] using hi
        exact ⟨hz,hc ▸ side_safe (P.col v)⟩

noncomputable def regGroup (F : Fans J B P) (i : Option Bool) :=
  bandEdges (mainEdges F) (activeSet P) (regSide P i)

noncomputable def regEdges (F : Fans J B P) := Finset.univ.biUnion (regGroup F)

/-- Once an edge is oriented out of an active vertex, its other endpoint
determines the regular class, even in the internal active–active band. -/
theorem reg_neighbor {F : Fans J B P} {i : Option Bool} {x y : V}
    (he : s(x,y) ∈ regGroup F i) (hx : x ∈ activeSet P) : y ∈ regSide P i :=
  Cross.nextRight (regularOK P i).shape (mem_band.mp he).2 hx

private theorem reg_disj (F : Fans J B P) :
    ((Finset.univ : Finset (Option Bool)) : Set (Option Bool)).PairwiseDisjoint (regGroup F) := by
  intro i _ j _ hij
  apply Finset.disjoint_left.mpr
  intro e hei hej
  obtain ⟨x,hx,y,hy,rfl⟩ := (Finset.mem_filter.mp hei).2
  exact hij ((mem_regSide.mp hy).2.2.symm.trans (mem_regSide.mp (reg_neighbor hej hx)).2.2)

theorem regular_covered (F : Fans J B P) : Covered F (regEdges F) (6*J.U.card) := by
  classical
  have each (i : Option Bool) : Covered F (regGroup F i) (2*J.U.card) := by
    apply (cover_band F (regularOK P i)).weaken
    exact Nat.mul_le_mul_left _ (Finset.card_le_card (Finset.union_subset
      (fun _ hv => J.core_sub (active_info hv).1) (fun _ hv => (mem_regSide.mp hv).1)))
  have h := covered_biUnion Finset.univ (regGroup F) (fun _ => 2*J.U.card) (reg_disj F)
    (fun i _ => each i)
  apply h.weaken
  rw [Finset.sum_const_nat (m := 2*J.U.card) (fun _ _ => rfl)]
  rw [show (Finset.univ : Finset (Option Bool)).card = 3 by decide]; omega

end EG184.RoughBuild
