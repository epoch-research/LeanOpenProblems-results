import Submission.HN.HNM.Arc

/-! # Essential supports of singleton blockers

On a small region with no singleton blocker of type `i`, one can delete the old
`i` class and add the available names there without incurring a needle defect.
-/

open MeasureTheory MeasureTheory.Measure Set Filter Topology
namespace HNM
noncomputable section
variable {S : CircleLaw} {k : ℕ}

theorem measurableSet_available (P : Pack S k) (F : Fin k → Set ℂ) (hc : ∀ i, IsClosed (F i))
    (i : Fin k) : MeasurableSet (available P F i) := by
  let B : Set (ℂ × ℂ) := {z | z.1 + z.2 ∈ P.A i}
  have hB : MeasurableSet B := (measurable_fst.add measurable_snd) (P.meas i)
  have ha : (available P F i) = F i ∩ {x | S.σ (Prod.mk x ⁻¹' B) = 0} := by
    ext x
    simp only [available, mem_ofPred_eq, mem_inter_iff, ae_iff, not_not]
    rfl
  rw [ha]
  exact (hc i).measurableSet.inter ((measurable_measure_prodMk_left hB) (measurableSet_singleton 0))

theorem measurableSet_single (P : Pack S k) (F : Fin k → Set ℂ) (hc : ∀ i, IsClosed (F i))
    (i : Fin k) : MeasurableSet (single P F i) := by
  simp only [single, ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (measurableSet_available P F hc j).compl

/-- Oriented needle compatibility. -/
def Compat (S : CircleLaw) (A B : Set ℂ) : Prop :=
  ∀ᵐ u ∂S.σ, ∀ᵐ x ∂(volume : Measure ℂ), ¬(x ∈ A ∧ x+u ∈ B)

theorem Compat.swap {A B : Set ℂ} (h : Compat S A B) : Compat S B A := by
  have e : ∀ᵐ u ∂S.σ, ∀ᵐ x ∂(volume : Measure ℂ), ¬(x ∈ A ∧ x+(-u) ∈ B) :=
    S.neg.quasiMeasurePreserving.ae h
  filter_upwards [e] with u hu
  filter_upwards [(measurePreserving_add_right (volume : Measure ℂ) u).quasiMeasurePreserving.ae hu] with x hx
  simpa [and_comm] using hx

theorem available_compat (P : Pack S k) (F : Fin k → Set ℂ) (hc : ∀ i, IsClosed (F i))
    (i : Fin k) : Compat S (available P F i) (P.A i) := by
  apply (ae_ae_comm (p := fun x u : ℂ => ¬(x ∈ available P F i ∧ x+u∈P.A i))
    ((measurable_fst (measurableSet_available P F hc i)).inter
      ((measurable_fst.add measurable_snd) (P.meas i))).compl).1
  apply Eventually.of_forall
  intro x
  by_cases h : x ∈ available P F i
  · filter_upwards [h.2] with u hu
    exact fun hh => hu hh.2
  · exact Eventually.of_forall (fun _ hu => h hu.1)

theorem repaint_disjoint {P : Pack S k} {F : Fin k → Set ℂ} (hc : ∀ i, IsClosed (F i))
    (hs : Supported P F) (hm : Minimal (S := S) F) (i : Fin k) {W : Set ℂ}
    (hW : IsOpen W) (hshort : ∀ x ∈ W, ∀ u : ℂ, ‖u‖ = 1 → x+u ∉ W)
    (hn : ∀ᵐ x ∂(volume : Measure ℂ), x ∈ W → x ∉ single P F i) : Disjoint W (F i) := by
  classical
  let A (j : Fin k) := if j = i then P.A j \ W else P.A j ∪ (W ∩ available P F j)
  let Q : Pack S k := {
    A := A
    meas := by
      intro j
      dsimp [A]
      split_ifs
      · exact (P.meas j).diff hW.measurableSet
      · exact (P.meas j).union (hW.measurableSet.inter (measurableSet_available P F hc j))
    cover := by
      filter_upwards [P.cover, hn] with x hx hn'
      obtain ⟨j, hj⟩ := hx
      by_cases hj' : j=i
      · subst j
        by_cases hxW : x ∈ W
        · have he : ∃ j, j ≠ i ∧ x ∈ available P F j := by
            by_contra! hno
            exact hn' hxW hno
          obtain ⟨l, hl, hxl⟩ := he
          exact ⟨l, by simpa [A, hl] using Or.inr (a := x∈P.A l) (And.intro hxW hxl)⟩
        · exact ⟨i, by simp [A, hj, hxW]⟩
      · exact ⟨j, by simp [A, hj', hj]⟩
    clear := by
      intro j
      by_cases e : j=i
      · filter_upwards [P.clear j] with u hu
        filter_upwards [hu] with x hx
        simpa only [A, if_pos e, Set.mem_sdiff] using fun h : (x∈P.A j ∧ x∉W) ∧ (x+u∈P.A j ∧ x+u∉W) => hx ⟨h.1.1,h.2.1⟩
      · have ha := available_compat P F hc j
        filter_upwards [P.clear j, ha, ha.swap, S.unit_ae] with u hu ha' hb' hnorm
        filter_upwards [hu, ha', hb'] with x hx hxA hxB
        simp only [A, if_neg e, mem_inter_iff, mem_union]
        rintro ⟨ha₁,ha₂⟩
        rcases ha₁ with h1|⟨w1,h1⟩ <;> rcases ha₂ with h2|⟨w2,h2⟩
        · exact hx ⟨h1,h2⟩
        · exact hxB ⟨h1,h2⟩
        · exact hxA ⟨h1,h2⟩
        · exact hshort x w1 u hnorm w2 }
  refine hm Q ?_ i W hW ?_
  · intro j
    filter_upwards [hs j] with x hx
    change x ∈ A j → _
    by_cases e : j=i
    · simpa only [A, if_pos e, Set.mem_sdiff] using fun h : x∈P.A j ∧ x∉W => hx h.1
    · simpa only [A, if_neg e, mem_inter_iff, mem_union] using fun h : x∈P.A j ∨ x∈W ∧ x∈available P F j => h.elim hx (fun v => v.2.1)
  · exact Eventually.of_forall (fun x hx => (show x∈P.A i \ W by simpa only [Q,A,if_pos rfl] using hx).2)

/-- Every point of a minimal `i`-support is in the essential support of `single ... i`. -/
theorem disjoint_of_single_ae {P : Pack S k} {F : Fin k → Set ℂ} (hc : ∀ i, IsClosed (F i))
    (hs : Supported P F) (hm : Minimal (S := S) F) (i : Fin k) {V : Set ℂ} (hV : IsOpen V)
    (hn : ∀ᵐ x ∂(volume : Measure ℂ), x ∈ V → x ∉ single P F i) : Disjoint V (F i) := by
  apply Set.disjoint_left.2
  intro x hx
  let W := V ∩ Metric.ball x (1/2)
  have hsht : ∀ y ∈ W, ∀ u : ℂ, ‖u‖ = 1 → y+u ∉ W := by
    intro y hy u hu h
    have h₁ : dist y x < 1/2 := hy.2
    have h₂ : dist (y+u) x < 1/2 := h.2
    have e := dist_triangle_right y (y+u) x
    rw [show dist y (y+u)=‖u‖ by simp, hu] at e
    linarith
  apply (Set.disjoint_left.1 (repaint_disjoint hc hs hm i (hW := hV.inter Metric.isOpen_ball) hsht
    (hn.mono fun y hy hxy => hy hxy.1)))
  exact ⟨hx,Metric.mem_ball_self (by norm_num)⟩

end
end HNM
