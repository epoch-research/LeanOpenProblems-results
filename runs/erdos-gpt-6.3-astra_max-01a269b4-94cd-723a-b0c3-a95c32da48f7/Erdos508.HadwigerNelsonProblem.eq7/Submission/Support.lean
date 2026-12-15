import Submission.Reach
import Submission.Random

/-!
# Closed supports for an arbitrary coloring

First transfer a coloring to the law of a random unit edge, and take the
supports of its Borel color classes. A point in several supports need not
itself inherit all the corresponding exclusions. We obtain a closed cover by
removing, for each color, all points at unit distance from an interior
point of that support. The cover property uses openness of a second sweep.
-/

namespace Erdos508.Average
open Filter MeasureTheory Set Topology

namespace Direction

def supp (A : Set ℂ) := (volume.restrict A).support

lemma supp_ae {A : Set ℂ} (m : MeasurableSet A) : ∀ᵐ x, x ∈ A → x ∈ supp A :=
  (ae_restrict_iff' m).mp Measure.support_mem_ae

lemma exchange {A H : Set ℂ} (m : MeasurableSet A) (k : MeasurableSet H) (o : IsOpen (back H))
    (h : ∀ᵐ x, x ∈ H → x ∉ hit A) : ∀ᵐ x, x ∈ H → x ∉ hit (interior (supp A)) := by
  have e : ∀ᵐ y ∂volume.restrict A, y ∉ back H :=
    (ae_restrict_iff' m).mpr ((switch k m).mp h)
  have z : volume.restrict A (back H) = 0 := by simpa only [not_not,Set.ofPred_mem_eq] using ae_iff.mp e
  apply (switch k isOpen_interior.measurableSet).mpr
  apply ae_of_all
  intro y hy he
  exact ((Measure.mem_support_iff_forall y).mp (interior_subset hy) _ (o.mem_nhds he)).ne' z

variable {I : Type} [Finite I] [DecidableEq I]

def sweep (A : I → Set ℂ) (s : Finset I) (i : I) :=
  if i ∈ s then interior (supp (A i)) else A i

lemma transfer (A : I → Set ℂ) (m : ∀ i, MeasurableSet (A i))
    (e : ∀ᵐ x, ∃ i, x ∈ supp (A i) ∧ x ∉ hit (A i)) (s : Finset I) :
    ∀ᵐ x, ∃ i, x ∈ supp (A i) ∧ x ∉ hit (sweep A s i) := by
  induction s using Finset.induction_on with
  | empty => simpa [sweep] using e
  | @insert i s hi ih =>
    let J := {j // j ≠ i}
    let O (j : J) := (supp (A j.val))ᶜ
    let B (j : J) := sweep A s j.val
    let H := ⋂ j, O j ∪ hit (B j)
    have ho (j : J) : IsOpen (O j) := Measure.isClosed_support.isOpen_compl
    have hb (j : J) : MeasurableSet (B j) := by
      unfold B sweep
      split
      · exact isOpen_interior.measurableSet
      · exact m _
    have mh : MeasurableSet H := MeasurableSet.iInter fun j =>
      (ho j).measurableSet.union (measurable_hit (hb j))
    have exclude (x : ℂ) (hx : x ∈ H) (j : I) (hj : x ∈ supp (A j))
        (hn : x ∉ hit (sweep A s j)) : j = i := by
      by_contra ne
      exact hn ((mem_iInter.mp hx ⟨j,ne⟩).resolve_left (not_not.mpr hj))
    have a : ∀ᵐ x, x ∈ H → x ∉ hit (A i) := by
      filter_upwards [ih] with x h hx
      obtain ⟨j,hj,hn⟩ := h
      obtain rfl := exclude x hx j hj hn
      simpa [sweep,hi] using hn
    have b := exchange (m i) mh (open_back O B ho hb) a
    filter_upwards [b,ih] with x hx h
    by_cases k : x ∈ H
    · obtain ⟨j,hj,hn⟩ := h
      obtain rfl := exclude x k j hj hn
      exact ⟨_,hj,by simpa [sweep] using hx k⟩
    · rw [show H = _ from rfl,mem_iInter] at k
      obtain ⟨j,hj⟩ := not_forall.mp k
      have n : j.val ≠ i := j.property
      refine ⟨j.val,not_not.mp (fun r => hj (Or.inl r)),?_⟩
      have z : x ∉ hit (sweep A s j.val) := fun r => hj (Or.inr r)
      simpa [sweep,n] using z

lemma coverage (A : I → Set ℂ) (m : ∀ i, MeasurableSet (A i))
    (e : ∀ᵐ x, ∃ i, x ∈ supp (A i) ∧ x ∉ hit (A i)) :
    ∀ x, ∃ i, x ∈ supp (A i) ∧ x ∉ hit (interior (supp (A i))) := by
  let _ := Fintype.ofFinite I
  let U := ⋂ i, (supp (A i))ᶜ ∪ hit (interior (supp (A i)))
  have ho : IsOpen U := isOpen_iInter_of_finite fun _ =>
    Measure.isClosed_support.isOpen_compl.union (open_hit isOpen_interior)
  have v : ∀ᵐ x, x ∉ U := by
    filter_upwards [transfer A m e Finset.univ] with x h hx
    obtain ⟨i,hi,hn⟩ := h
    apply hn
    simpa [sweep] using (mem_iInter.mp hx i).resolve_left (not_not.mpr hi)
  have z : volume U = 0 := by simpa only [not_not,Set.ofPred_mem_eq] using ae_iff.mp v
  intro x
  by_contra! ne
  have hx : x ∈ U := mem_iInter.mpr fun i => or_iff_not_imp_left.mpr fun h => ne i (not_not.mp h)
  exact (ho.measure_pos volume ⟨x,hx⟩).ne' z

end Direction
open Direction

theorem closed_cover (f : ℂ → Label) (hf : ∀ x y, dist x y = 1 → f x ≠ f y) :
    ∃ Q : Label → Set ℂ, (∀ i, IsClosed (Q i)) ∧ (∀ x, ∃ i, x ∈ Q i) ∧
      ∀ i x y, x ∈ Q i → y ∈ interior (Q i) → dist x y ≠ 1 := by
  obtain ⟨g,mg,k⟩ := borel_coloring ((volume : Measure ℂ).prod (volume : Measure ℝ))
    Prod.fst (fun p => p.1 + u p.2) measurable_fst
    (measurable_fst.add (cont.measurable.comp measurable_snd))
    (fun p => by simp [dist_eq_norm_sub,Direction.norm]) f hf
  let A (i) := {x | g x = i}
  have m (i) : MeasurableSet (A i) := measurableSet_eq_fun mg measurable_const
  have e : ∀ᵐ x, ∃ i, x ∈ supp (A i) ∧ x ∉ hit (A i) := by
    have s : ∀ᵐ x, ∀ i, x ∈ A i → x ∈ supp (A i) := ae_all_iff.mpr fun i => supp_ae (m i)
    filter_upwards [s,Measure.ae_ae_of_ae_prod k] with x hx ht
    refine ⟨g x,hx _ rfl,not_frequently.mpr ?_⟩
    exact ht.mono fun _ h => Ne.symm h
  let Q i := supp (A i) \ hit (interior (supp (A i)))
  refine ⟨Q,fun i => Measure.isClosed_support.sdiff (open_hit isOpen_interior),coverage A m e,?_⟩
  intro i x y hx hy d
  exact hx.2 (Direction.unit isOpen_interior (interior_mono (show Q i ⊆ supp (A i) from
    fun _ h => h.1) hy) d)

/-- Every unit-distance coloring yields a regular closed cover with unit
contacts between points of the same set restricted to the boundary. -/
theorem regular_cover (f : ℂ → Label) (hf : ∀ x y, dist x y = 1 → f x ≠ f y) :
    ∃ Q : Label → Set ℂ, (∀ i, IsClosed (Q i)) ∧ (∀ i, Q i = closure (interior (Q i))) ∧
      (∀ x, ∃ i, x ∈ Q i) ∧ ∀ i x y, x ∈ Q i → y ∈ interior (Q i) → dist x y ≠ 1 := by
  obtain ⟨S,h,c,p⟩ := closed_cover f hf
  let Q i := closure (interior (S i))
  have sub (i) : Q i ⊆ S i := (closure_mono interior_subset).trans (h i).closure_subset
  refine ⟨Q,fun _ => isClosed_closure,?_,?_,?_⟩
  · intro i
    apply Subset.antisymm
    · exact closure_mono (interior_maximal subset_closure isOpen_interior)
    · exact (closure_mono interior_subset).trans isClosed_closure.closure_subset
  · have d := (dense_iUnion_interior_of_closed h (iUnion_eq_univ_iff.mpr c)).closure_eq
    rw [closure_iUnion_of_finite] at d
    exact iUnion_eq_univ_iff.mp d
  · exact fun i x y hx hy => p i x y (sub i hx) (interior_mono (sub i) hy)

end Erdos508.Average
